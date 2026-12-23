"""Largest |eigenvalue| of the isotropic row's Hessian on the horizontal space at the quartic phase, by power iteration
with Hessian-vector products from central differences of that row's gradient (fastnewton3.evaluate on one row,
O(p^2 log p) per call).  The isotropic row dominates the worst-case curvature at p <= 409 (curv_power.py)."""
import sys, json, time, numpy as np
from common import *
from fastnewton3 import setup, evaluate
for p in map(int, sys.argv[1:]):
    t0 = time.time(); ctx = setup(p); j = np.arange(p)
    s_iso = next(s for s in range(2, p) if (s*s + s + 1) % p == 0)
    w = np.exp(-2j*np.pi*(j**4 % p)/p)/np.sqrt(p)
    a = np.r_[w.real, w.imag]; b = np.r_[-w.imag, w.real]; Q, _ = np.linalg.qr(np.c_[a, b])
    P = lambda v: v - Q @ (Q.T @ v)
    def Hz(z, h=1e-5):
        dz = h*(z[:p] + 1j*z[p:])
        return (evaluate(w + dz, p, [s_iso], ctx)[1][0] - evaluate(w - dz, p, [s_iso], ctx)[1][0])/(2*h)
    rng = np.random.default_rng(0); best = 0
    for start in range(2):
        y = P(rng.normal(size=2*p)); y /= np.linalg.norm(y); lam = 0
        for it in range(80):
            hv = P(Hz(y)); lam_new = y @ hv; y2 = hv/np.linalg.norm(hv)
            if abs(abs(lam_new) - abs(lam)) < 1e-4*abs(lam_new): lam = lam_new; break
            y, lam = y2, lam_new
        best = max(best, abs(lam))
    print(json.dumps(dict(p=p, mod24=p % 24, iso_hessian_top=round(best, 3), iterations=it + 1, seconds=round(time.time() - t0, 1))), flush=True)
