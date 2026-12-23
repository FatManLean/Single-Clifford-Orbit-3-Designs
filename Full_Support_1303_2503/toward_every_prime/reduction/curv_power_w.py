"""Weighted version: the isotropic row is multiplied by beta (argv[3], default 0.5); otherwise as curv_power.py.
Worst-case curvature by power iteration using only Jacobian evaluations: for unit horizontal z, H_v z is the
directional derivative of row v of the Jacobian, so each step costs two Jacobian evaluations.  Also the isotropic row alone."""
import sys, time, numpy as np
from common import *
from fastnewton3 import setup, evaluate
p = int(sys.argv[1]); starts = int(sys.argv[2]) if len(sys.argv) > 2 else 4
S = reps(p); ctx = setup(p); n = len(S); j = np.arange(p); lab = labels(p)
iso = [i for i, d in enumerate(lab) if d['U'] == 0]
beta = float(sys.argv[3]) if len(sys.argv) > 3 else 0.5; Wt = np.ones(n); Wt[iso[0]] = beta
w = np.exp(-2j*np.pi*(j**4 % p)/p)/np.sqrt(p)
a = np.r_[w.real, w.imag]; b = np.r_[-w.imag, w.real]; Q, _ = np.linalg.qr(np.c_[a, b]); P = np.eye(2*p) - Q @ Q.T
def Hz(z, h=1e-5):
    dz = h*(z[:p] + 1j*z[p:])
    return Wt[:, None]*(evaluate(w + dz, p, S, ctx, jac=True)[1] - evaluate(w - dz, p, S, ctx, jac=True)[1])/(2*h)   # rows: weighted H_v z
rng = np.random.default_rng(0); best = 0; best_iso = 0; t0 = time.time()
for st in range(starts):
    z = P @ rng.normal(size=2*p); z /= np.linalg.norm(z)
    for it in range(60):
        M = Hz(z); q = M @ z; g = P @ (M.T @ q); z2 = g/np.linalg.norm(g)
        if np.linalg.norm(z2 - z) < 1e-6: z = z2; break
        z = z2
    best = max(best, np.linalg.norm(Hz(z) @ z))
    y = P @ rng.normal(size=2*p); y /= np.linalg.norm(y)
    for it in range(60):
        hv = (P @ Hz(y)[iso[0]]); y2 = hv/np.linalg.norm(hv)
        if np.linalg.norm(y2 - np.sign(y2 @ y)*y) < 1e-6: y = y2; break
        y = y2
    best_iso = max(best_iso, abs(Hz(y)[iso[0]] @ y))
    print(f'p={p} start {st}: kappa_sup >= {best:.2f}, iso row spectral >= {best_iso:.2f}  ({time.time()-t0:.0f}s)', flush=True)
