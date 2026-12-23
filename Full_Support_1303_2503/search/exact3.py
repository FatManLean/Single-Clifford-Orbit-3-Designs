"""Exact S_s(X) via 62-bit primes and Bluestein NTTs (exactS3). Same interface as exact.exact_S."""
import subprocess, os
from math import prod
from concurrent.futures import ThreadPoolExecutor
from exact import isprime
HERE = os.path.dirname(os.path.abspath(__file__))
if not os.path.exists(os.path.join(HERE, 'exactS3')):
    subprocess.run(['gcc', '-O3', '-o', os.path.join(HERE, 'exactS3'), os.path.join(HERE, 'exactS3.c')], check=True)
def factor(n):
    f, d = set(), 2
    while d * d <= n:
        while n % d == 0: f.add(d); n //= d
        d += 1 if d == 2 else 2
    if n > 1: f.add(n)
    return f
def moduli(p, count, top=2**62):
    L = 1
    while L < 2*p - 1: L *= 2
    N = 4 * p * L // 4 if L % 4 == 0 else 4 * p * L      # lcm(4p, L) for odd p
    out, m = [], (top - 1) // N
    while len(out) < count:
        q = 1 + N * m; m -= 1
        if not isprime(q): continue
        fs = factor(m + 1) | {2, p}
        g = next(g for g in range(2, 1000) if all(pow(g, (q - 1) // r, q) != 1 for r in fs))
        out.append((q, pow(g, (q - 1) // p, q), pow(g, (q - 1) // 4, q), pow(g, (q - 1) // L, q), L))
    return out
def run_mod(p, q, w, I, rl, L, S, X):
    inp = f'{p} {q} {w} {I} {rl} {L} {len(S)}\n' + ' '.join(map(str, S)) + '\n' + '\n'.join(f'{re} {im}' for re, im in X) + '\n'
    out = subprocess.run([os.path.join(HERE, 'exactS3')], input=inp, capture_output=True, text=True, check=True).stdout.split()
    return [int(o) for o in out]
def exact_S(p, S, X, bits):
    count = (bits + 2) // 60 + 2; mods = moduli(p, count)
    jobs = [(q, w, I2, rl, L) for q, w, I, rl, L in mods for I2 in (I, q - I)]
    with ThreadPoolExecutor(os.cpu_count() or 2) as ex:
        outs = list(ex.map(lambda j: run_mod(p, *j, S, X), jobs))
    rows = []
    for k, (q, w, I, rl, L) in enumerate(mods):
        s1, s2 = outs[2*k], outs[2*k + 1]; i2 = pow(2 * I, -1, q); h = pow(2, -1, q)
        rows.append([((a + b) * h % q, (a - b) * i2 % q) for a, b in zip(s1, s2)])
    M = prod(q for q, *_ in mods); res = []
    for k in range(len(S)):
        parts = []
        for j in range(2):
            x = 0
            for (q, *_), r in zip(mods, rows):
                Mi = M // q; x += r[k][j] * Mi * pow(Mi, -1, q)
            x %= M; parts.append(x - M if x > M // 2 else x)
        res.append(tuple(parts))
    return res, mods
