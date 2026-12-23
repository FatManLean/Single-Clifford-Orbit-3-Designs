"""Independent check of the kernel from the definition, without Weyl coordinates, transforms or the adjoint formula.
T_v = {(A, B) in F_p^3 x F_p^3 : B - A = a v, v.(A + B) = 0}, v = (1, s, -1-s).  For a random integer vector X compute
p * sum_{T_v} X_A1 X_A2 X_A3 conj(X_B1 X_B2 X_B3) and its holomorphic derivatives by the product rule, in exact
Gaussian-integer arithmetic, and compare with exactV for every class.  usage: python3 -B direct_check.py [primes]"""
import sys, os, numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from exactV import exact_all
from representatives import reps
def gm(u, v): return (u[0]*v[0] - u[1]*v[1], u[0]*v[1] + u[1]*v[0])
def direct(p, s, X, pos):
    v = (1, s % p, (-1 - s) % p); Xc = [(a, -b) for a, b in X]; V = (0, 0); D = {y: (0, 0) for y in pos}; count = 0
    for a in range(p):
        for A1 in range(p):
            for A2 in range(p):
                A3 = (-(2*(v[0]*A1 + v[1]*A2) + a*(v[0]**2 + v[1]**2 + v[2]**2))) * pow(2*v[2], -1, p) % p
                A = (A1, A2, A3); B = tuple((A[j] + a*v[j]) % p for j in range(3)); count += 1
                assert (sum(v[j]*(A[j] + B[j]) for j in range(3))) % p == 0
                cb = gm(gm(Xc[B[0]], Xc[B[1]]), Xc[B[2]]); m = gm(gm(gm(X[A[0]], X[A[1]]), X[A[2]]), cb)
                V = (V[0] + m[0], V[1] + m[1])
                for j in range(3):
                    if A[j] in D:
                        o = [X[A[k]] for k in range(3) if k != j]; t = gm(gm(o[0], o[1]), cb)
                        D[A[j]] = (D[A[j]][0] + t[0], D[A[j]][1] + t[1])
    assert count == p**3
    return (p*V[0], p*V[1]), [(p*D[y][0], p*D[y][1]) for y in pos]
if __name__ == '__main__':
    ok = True
    for p in (list(map(int, sys.argv[1:])) or [7, 13, 19, 31, 37]):
        S = reps(p); rng = np.random.default_rng(100 + p)
        X = [(int(a), int(b)) for a, b in rng.integers(-2**20, 2**20, (p, 2))]
        pos = sorted(rng.choice(p, len(S), replace=False).tolist())
        sums, bx, _ = exact_all(p, S, X, pos); good = True
        for k, s in enumerate(S):
            Vd, Dd = direct(p, s, X, pos); good &= (Vd == sums[k]) and (Dd == bx[k])
        ok &= good; print(f'p={p}: {len(S)} classes, |T_v| = p^3; values and derivatives {"identical" if good else "DIFFER"}', flush=True)
    print('All direct comparisons identical' if ok else 'MISMATCH'); sys.exit(0 if ok else 1)
