"""Compare candidate Newton starting points: quartic phase vs quintic phase (+ i*tau at 0, best tau) at the same prime.
Reports residual sqrt(p)*||F||, sigma_min and sigma_max of the horizontal Jacobian, and the Kantorovich-type ratio
||J^+ F|| * sqrt(p).  Floating point."""
import sys, numpy as np
from common import *
from fastnewton3 import setup, evaluate
from scipy.optimize import minimize_scalar
def horiz(x, p):
    X = np.c_[np.r_[x.real, x.imag], np.r_[-x.imag, x.real]]
    Q, _ = np.linalg.qr(np.c_[X, np.eye(2*p)]); return Q[:, 2:2*p]
for p in map(int, sys.argv[1:]):
    S = reps(p); ctx = setup(p); j = np.arange(p)
    def stats(z, name):
        z = z/np.linalg.norm(z); F, G = evaluate(z, p, S, ctx, jac=True); Jh = G @ horiz(z, p)
        sv = np.linalg.svd(Jh, compute_uv=False); eta = np.linalg.norm(np.linalg.pinv(Jh) @ F)
        print(f'  p={p} {name:28s} sqrt(p)|F| {np.sqrt(p)*np.linalg.norm(F):7.3f}  sigma_min {sv[-1]:6.3f}  sigma_max {sv[0]:6.3f}  sqrt(p)*eta {np.sqrt(p)*eta:6.3f}', flush=True)
    stats(np.exp(-2j*np.pi*(j**4 % p)/p), 'quartic')
    if p % 5 != 1:
        base = np.exp(-2j*np.pi*np.array([pow(int(t), 5, p) for t in j])/p)
        def res(tau): z = base.astype(complex).copy(); z[0] += 1j*tau; z /= np.linalg.norm(z); return np.linalg.norm(evaluate(z, p, S, ctx, jac=False)[0])
        r = minimize_scalar(res, bounds=(-3, 3), method='bounded'); z = base.astype(complex).copy(); z[0] += 1j*r.x
        stats(base.astype(complex), 'quintic')
        stats(z, f'quintic + i*{r.x:.3f} at 0')
