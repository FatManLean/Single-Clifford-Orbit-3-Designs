"""Exact test sums and Jacobian numerators at an integer center, by the Chinese remainder theorem over primes q < 2^50
(kernel exactV.c, AVX-512 IFMA; without IFMA the scalar programs exactS3.c and exactJ.c over primes q < 2^62).  For X in Z[i]^p and each class s:
  sums[k] = sum_{u in F_p^2} F(u) F(su) F(tu) = p * sum_{T_v} prod X_{A_j} conj X_{B_j}          (t = -1-s)
  bx[k][c] = dV/dX at pos[c] (holomorphic derivative) = sum_{a,b} M(a,b) w^{ab/2 + b y} conj X_{y+a},
  M(u) = F(su)F(tu) + F(u/s)F(tu/s) + F(u/t)F(su/t),  F(a,b) = w^{ab/2} sum_x conj X_{x+a} X_x w^{bx}.
Each modulus q = 1 + N m, N = lcm(4p, L), L = 2^k >= 2p - 1, is prime (Miller-Rabin, deterministic below 3.3e24);
the roots of unity of orders p, 4 and L are checked.  Both square roots of -1 are used, giving real and imaginary
parts.  The sums are lifted from enough moduli that their product exceeds twice the bound |sums| <= p^4 mx^6, and the
bx from the first moduli of that list whose product exceeds twice |bx| <= 3 p^3 mx^5 (mx = max |Re| + |Im|), so each
signed CRT lift is the integer itself.  On the moduli that only the sums need, the derivative pass is not run."""
import subprocess, os, math
from math import prod
from concurrent.futures import ThreadPoolExecutor
HERE = os.path.dirname(os.path.abspath(__file__))
BIN = os.path.join(HERE, 'exactV')
def has_ifma():
    try: return 'avx512ifma' in open('/proc/cpuinfo').read()
    except OSError: return False
def build(name='exactV', native=True):
    path = os.path.join(HERE, name); src = path + '.c'
    if not os.path.exists(path) or os.path.getmtime(path) < os.path.getmtime(src):      # rebuild after the source changes
        subprocess.run(['gcc', '-O3'] + (['-march=native'] if native else []) + ['-o', path, src], check=True)
    return path
def isprime(n):
    if n < 2: return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for d in small:
        if n % d == 0: return n == d
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in small:
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True
def factor(n):
    f, d = set(), 2
    while d * d <= n:
        while n % d == 0: f.add(d); n //= d
        d += 1 if d == 2 else 2
    if n > 1: f.add(n)
    return f
def moduli(p, count, top=2**50):
    L = 1
    while L < 2*p - 1: L *= 2
    N = 4 * p * L // math.gcd(4 * p, L)
    out, m = [], (top - 1) // N
    while len(out) < count:
        q = 1 + N * m; m -= 1
        if not isprime(q): continue
        fs = factor((q - 1) // N) | factor(N)
        g = next(g for g in range(2, 10**6) if all(pow(g, (q - 1) // r, q) != 1 for r in fs))   # generator of F_q^*
        w, I, rl = pow(g, (q - 1) // p, q), pow(g, (q - 1) // 4, q), pow(g, (q - 1) // L, q)
        assert q < top and w != 1 and pow(w, p, q) == 1 and I * I % q == q - 1 and pow(rl, L // 2, q) == q - 1
        out.append((q, w, I, rl, L))
    return out
def run_mod(p, q, w, I, rl, L, S, pos, X, portable=False):
    head = f'{p} {q} {w} {I} {rl} {L} {len(S)}\n' + ' '.join(map(str, S)) + '\n'
    pts = '\n'.join(f'{re} {im}' for re, im in X) + '\n'; posl = f'{len(pos)}\n' + ' '.join(map(str, pos)) + '\n'
    if not portable:
        out = subprocess.run([BIN], input=head + posl + pts, capture_output=True, text=True, check=True).stdout.split()
    elif not pos:
        out = subprocess.run([os.path.join(HERE, 'exactS3')], input=head + pts, capture_output=True, text=True, check=True).stdout.split()
    else:   # scalar programs over the same kind of modulus: test sums (exactS3.c), then derivatives (exactJ.c)
        out = (subprocess.run([os.path.join(HERE, 'exactS3')], input=head + pts, capture_output=True, text=True, check=True).stdout.split()
               + subprocess.run([os.path.join(HERE, 'exactJ')], input=head + posl + pts, capture_output=True, text=True, check=True).stdout.split())
    assert len(out) == len(S) * (1 + len(pos))
    return [int(o) for o in out]
def exact_all(p, S, X, pos, workers=None, portable=None):
    """portable=None: AVX-512 IFMA kernel if the processor has it, else the scalar programs with moduli below 2^62."""
    if portable is None: portable = not has_ifma()
    if portable: build('exactS3', native=False); build('exactJ', native=False); top = 2**62
    else: build(); top = 2**50
    mx = max(abs(a) + abs(b) for a, b in X)
    need_s = 2 * p**4 * mx**6 + 1; need_b = 2 * 3 * p**3 * mx**5 + 1
    count = 1
    while prod(q for q, *_ in moduli(p, count, top)) <= max(need_s, need_b): count += 1
    mods = moduli(p, count, top); M = prod(q for q, *_ in mods); assert M > need_s and M > need_b
    cb = 1
    while prod(q for q, *_ in mods[:cb]) <= need_b: cb += 1
    Mb = prod(q for q, *_ in mods[:cb]); assert Mb > need_b
    jobs = [(q, w, I2, rl, L, pos if m < cb else []) for m, (q, w, I, rl, L) in enumerate(mods) for I2 in (I, q - I)]
    with ThreadPoolExecutor(workers or os.cpu_count() or 2) as ex:
        outs = list(ex.map(lambda j: run_mod(p, *j[:5], S, j[5], X, portable), jobs))
    inv2 = [pow(2, -1, q) for q, *_ in mods]; inv2I = [pow(2 * I, -1, q) for q, w, I, rl, L in mods]
    def coefs(ms):
        Mk = prod(q for q, *_ in mods[:ms]); return Mk, [(Mk // q) * pow(Mk // q, -1, q) for q, *_ in mods[:ms]]
    cache = {count: coefs(count), cb: coefs(cb)}
    def lift(k, ms):
        Mk, coef = cache[ms]; parts = []
        for which in range(2):
            x = 0
            for m in range(ms):
                q = mods[m][0]; a, b = outs[2*m][k], outs[2*m + 1][k]
                x += ((a + b) * inv2[m] if which == 0 else (a - b) * inv2I[m]) % q * coef[m]
            x %= Mk; parts.append(x - Mk if x > Mk // 2 else x)
        return tuple(parts)
    n = len(S); sums = [lift(k, count) for k in range(n)]; flat = [lift(k, cb) for k in range(n, n * (1 + len(pos)))]
    return sums, [flat[r*len(pos):(r+1)*len(pos)] for r in range(n)], mods
