"""Tests of the accelerated kernel symmetric.c that do not rely on the shared transforms.
1. p = 7, 13, 19, 31, 37: every row and every position, three moduli, against direct enumeration of T_v and the product
   rule (../direct_check.py), at random even integer centers.
2. p = 61 to 1303: every row at up to 60 positions, one modulus, against the stock kernel ../exactV.c.
3. An asymmetric center must be rejected.
usage: python3 -B kernel_test.py   (under a minute; needs AVX-512 IFMA)"""
import os, subprocess, sys, tempfile
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.dirname(HERE))
from direct_check import direct
from exactV import moduli, run_mod, build
from representatives import reps
def kernel(exe, p, S, pos, X, m):
    q, w, I, r, L = m
    f = [p, q, w, I, r, L, len(S), *S, len(pos), *pos, *[k for v in X for k in v]]
    a = subprocess.run([exe], input=(' '.join(map(str, f)) + '\n').encode(), capture_output=True)
    return a.returncode, np.frombuffer(a.stdout, dtype=np.uint64)
def even(rng, p, b):
    X = [(int(u), int(v)) for u, v in rng.integers(-2**b, 2**b, (p, 2))]
    for t in range(1, p//2 + 1): X[p - t] = X[t]
    return X
if __name__ == '__main__':
    good = True; rng = np.random.default_rng(5)
    with tempfile.TemporaryDirectory() as d:
        exe = os.path.join(d, 'symmetric')
        subprocess.run(['gcc', '-O3', '-march=native', os.path.join(HERE, 'symmetric.c'), '-o', exe], check=True)
        for p in (7, 13, 19, 31, 37):
            S = reps(p); n = len(S); X = even(rng, p, 30); pos = list(range(p)); D = [direct(p, s, X, pos) for s in S]; ok = all(V[1] == 0 for V, _ in D)
            for m in moduli(p, 3):
                q, w, I = m[:3]; rc, z = kernel(exe, p, S, pos, X, m); ok &= rc == 0 and len(z) == n*(1 + 2*p); P, Q = z[n:].reshape(2, n, p)
                for k, (V, G) in enumerate(D):
                    ok &= int(z[k]) == V[0] % q and all(int(P[k][y]) == (G[y][0] + I*G[y][1]) % q and int(Q[k][y]) == (G[y][0] - I*G[y][1]) % q for y in pos)
            good &= ok; print(f'p={p}: {n} rows, all positions, 3 moduli against the definition: {"identical" if ok else "DIFFER"}', flush=True)
        build()
        for p in (61, 103, 211, 523, 1033, 1303):
            S = reps(p); n = len(S); X = even(rng, p, 45); pos = sorted(rng.choice(p, min(p, 60), replace=False).tolist()); m = moduli(p, 1)[0]; q, w, I, r, L = m
            a = run_mod(p, q, w, I, r, L, S, pos, X); b = run_mod(p, q, w, q - I, r, L, S, pos, X)
            ok = np.array_equal(kernel(exe, p, S, pos, X, m)[1], np.array(a + b[n:], dtype=np.uint64)); good &= ok
            print(f'p={p}: {n} rows, {len(pos)} positions against exactV.c: {"identical" if ok else "DIFFER"}', flush=True)
        X[1] = (X[1][0] + 1, X[1][1]); rc, _ = kernel(exe, p, S, pos, X, m); good &= rc != 0
        print('asymmetric center rejected' if rc else 'ERROR: asymmetric center accepted')
    print('All kernel comparisons identical' if good else 'MISMATCH'); sys.exit(0 if good else 1)
