"""Exact S_s(X) = sum_u F F F for Gaussian-integer X, by CRT over primes q = 1 (mod 4p)."""
import subprocess, os
from math import prod
HERE = os.path.dirname(os.path.abspath(__file__))
def isprime(n):
    if n < 2: return False
    for d in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % d == 0: return n == d
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True
def moduli(p, count, top=2**31):
    out, m = [], (top - 1) // (4 * p)
    while len(out) < count:
        q = 1 + 4 * p * m; m -= 1
        if not isprime(q): continue
        g = next(g for g in range(2, q) if all(pow(g, (q - 1) // r, q) != 1 for r in factor(q - 1)))
        out.append((q, pow(g, (q - 1) // p, q), pow(g, (q - 1) // 4, q)))
    return out
def factor(n):
    f, d = set(), 2
    while d * d <= n:
        while n % d == 0: f.add(d); n //= d
        d += 1
    if n > 1: f.add(n)
    return f
def run_mod(p, q, w, I, S, X):
    inp = f'{p} {q} {w} {I} {len(S)}\n' + ' '.join(map(str, S)) + '\n' + '\n'.join(f'{re} {im}' for re, im in X) + '\n'
    out = subprocess.run([os.path.join(HERE, 'exactS')], input=inp, capture_output=True, text=True, check=True).stdout.split()
    return [int(o) for o in out]
def exact_S(p, S, X, bits):
    """Return [(Re S_s, Im S_s)] exactly; bits bounds log2 |S_s| from above."""
    count = (bits + 2) // 30 + 2; mods = moduli(p, count)
    from concurrent.futures import ThreadPoolExecutor
    jobs = [(q, w, I) for q, w, I in mods for I in (I, q - I)]
    with ThreadPoolExecutor(os.cpu_count() or 2) as ex:
        outs = list(ex.map(lambda j: run_mod(p, j[0], j[1], j[2], S, X), jobs))
    rows = []
    for k, (q, w, I) in enumerate(mods):
        s1, s2 = outs[2*k], outs[2*k + 1]
        i2 = pow(2 * I, -1, q); h = pow(2, -1, q)
        rows.append([((a + b) * h % q, (a - b) * i2 % q) for a, b in zip(s1, s2)])
    M = prod(q for q, _, _ in mods); res = []
    for k in range(len(S)):
        parts = []
        for j in range(2):
            x = 0
            for (q, _, _), r in zip(mods, rows):
                Mi = M // q; x += r[k][j] * Mi * pow(Mi, -1, q)
            x %= M; parts.append(x - M if x > M // 2 else x)
        res.append(tuple(parts))
    return res, mods
