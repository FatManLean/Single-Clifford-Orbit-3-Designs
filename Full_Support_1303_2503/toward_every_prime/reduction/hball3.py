"""Worst-case affine-invariant curvature over the Kantorovich ball: kappa_aff(x) = sup_z |G(w)^{-1/2} W D^2F(x)[z,z]|
with G(w) = WJJ^TW fixed at the centre, at the centre and at random points x = w + 2 eta u (u horizontal unit).
Usage: hball3.py deg p dumpfile [points]."""
import sys, json, numpy as np
from common import *
from fastnewton3 import setup, evaluate
sys.path.insert(0, '.')
from kaff import sup_quad
deg, p, path = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]; pts = int(sys.argv[4]) if len(sys.argv) > 4 else 3
S = reps(p); ctx = setup(p); n = len(S); j = np.arange(p)
w = np.exp(-2j*np.pi*np.array([pow(int(t), deg, p) for t in j])/p)/np.sqrt(p)
a = np.r_[w.real, w.imag]; b = np.r_[-w.imag, w.real]; Q, _ = np.linalg.qr(np.c_[a, b, np.eye(2*p)]); B = Q[:, 2:2*p]
d0 = np.load(path); iso = int(d0['iso']); wv = np.ones(n); wv[iso] = 0.5
Jw = wv[:, None]*d0['Jh']; G = Jw @ Jw.T; eta = np.linalg.norm(Jw.T @ np.linalg.solve(G, wv*d0['F'])); Gi = np.linalg.inv(G)
def hess_at(x):
    h = 1e-5; H = np.zeros((n, 2*p, 2*p))
    for k in range(2*p):
        e = np.zeros(2*p); e[k] = h; dz = e[:p] + 1j*e[p:]
        H[:, :, k] = (evaluate(x + dz, p, S, ctx, jac=True)[1] - evaluate(x - dz, p, S, ctx, jac=True)[1])/(2*h)
    return np.einsum('ia,vab,bj->vij', B.T, (H + H.transpose(0, 2, 1))/2, B, optimize=True)
ka = lambda Hh: round(eta*sup_quad(wv[:, None, None]*Hh, Gi, starts=6, iters=200), 4)
out = dict(deg=deg, p=p, centre=ka(d0['Hh'].astype(np.float64)))
rng = np.random.default_rng(3)
for t in range(pts):
    u = B @ rng.normal(size=B.shape[1]); u /= np.linalg.norm(u); x = w + 2*eta*(u[:p] + 1j*u[p:])
    out[f'random{t}'] = ka(hess_at(x))
print(json.dumps(out), flush=True)
