"""Do higher-degree monomial phases e(-j^k/p) with gcd(k, p-1) = 1 also collapse?  For each (p, k): number of distinct
line-test values at the pure phase, and with a complex point change eps at 0 (imaginary and generic)."""
import sys, numpy as np
from common import *
from fastnewton3 import setup, evaluate
def ph(p, k): x = np.arange(p); return np.exp(-2j*np.pi*np.array([pow(int(t), k, p) for t in x])/p)
for p in map(int, sys.argv[1:]):
    S = reps(p); ctx = setup(p); n = len(S)
    for k in (5, 7, 11, 13, 17):
        if np.gcd(k, p - 1) != 1 or k >= p - 1: continue
        row = []
        for eps in (0, 0.3j, 0.3 + 0.2j):
            z = ph(p, k).astype(complex); z[0] += eps; z /= np.linalg.norm(z)
            Fv, _ = evaluate(z, p, S, ctx, jac=False)
            u = np.unique(np.round(Fv*p*p, 6))
            row.append(f'eps={eps}: {len(u)} values, min {Fv.min()*p*p:+.3f} max {Fv.max()*p*p:+.3f} (x1/p^2)')
        print(f'p={p} n={n} k={k}: ' + ' | '.join(row), flush=True)
