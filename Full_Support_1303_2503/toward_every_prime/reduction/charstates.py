"""Residual size sqrt(p)*||F|| for scaling-eigenstates z = chi(x) (+ eps at 0), versus the quartic phase (~1.63)."""
import sys, numpy as np
from common import *
from fastnewton3 import setup, evaluate
from scipy.optimize import minimize_scalar, minimize
for p in map(int, sys.argv[1:]):
    S = reps(p); ctx = setup(p); g0, E, L = logs(p); x = np.arange(p); lg = np.where(x > 0, L[x], 0)
    def F(z): z = z/np.linalg.norm(z); return evaluate(z, p, S, ctx, jac=False)[0]
    w = np.exp(-2j*np.pi*(x**4 % p)/p); fq = np.linalg.norm(F(w))*np.sqrt(p)
    out = []
    for j in [1, 2, 3, (p-1)//6, (p-1)//3, (p-1)//2, 5, 7, 11]:
        if j <= 0 or j >= p-1: continue
        chi = np.exp(2j*np.pi*j*lg/(p-1)); chi[0] = 0
        def obj(e): z = chi.copy(); z[0] = e[0] + 1j*e[1]; return np.linalg.norm(F(z))
        r0 = obj([0, 0]); best = minimize(obj, [0.5, 0.0], method='Nelder-Mead', options=dict(xatol=1e-4, fatol=1e-10, maxiter=200))
        out.append(f'j={j}: {r0*np.sqrt(p):.2f} -> {best.fun*np.sqrt(p):.2f}')
    print(p, f'quartic {fq:.2f} |', '; '.join(out), flush=True)
