"""Shared helpers: labels, characters, the kernel g and the Gram model, for p = 1 (mod 3)."""
import os, sys, numpy as np
REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))   # the Full_Support_1303_2503 folder
sys.path.insert(0, os.path.join(REPO, 'toward_every_prime')); sys.path.insert(0, REPO); sys.path.insert(0, os.path.join(REPO, 'search'))
from representatives import reps
def logs(p):
    g = next(g for g in range(2, p) if all(pow(g, (p-1)//r, p) != 1 for r in range(2, p) if (p-1) % r == 0 and all(r % z for z in range(2, int(r**.5)+1))))
    E = np.empty(p-1, np.int64); e = 1
    for i in range(p-1): E[i] = e; e = e*g % p
    L = np.zeros(p, np.int64); L[E] = np.arange(p-1); return g, E, L
def chi2(a, p): a %= p; return 0 if a == 0 else (1 if pow(int(a), (p-1)//2, p) == 1 else -1)
def labels(p):
    """Per class: s, U, V, T = U^3/V^2 (None if isotropic), repeated flag."""
    out = []
    for s in reps(p):
        t = (-1-s) % p; U = (1 + s*s + t*t)*pow(2, -1, p) % p; V = s*t % p
        T = None if U == 0 else U**3*pow(V*V, -1, p) % p
        out.append(dict(s=s, U=U, V=V, T=T, rep=len({1, s, t}) < 3))
    return out
def gfun(p):
    x = np.arange(p); N = np.bincount((x*(x-1)**2) % p, minlength=p).astype(float); return N - 1
