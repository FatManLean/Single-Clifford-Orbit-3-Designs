"""Variation of the preconditioned second-moment bound over the Kantorovich ball at p (default 103):
Hessians at x = w + 2 eta u for random horizontal unit u, with M = q(G)^{1/2} fixed from the centre (q = 1/x, affine)."""
import sys, json, numpy as np
from common import *
from fastnewton3 import setup, evaluate
p = int(sys.argv[1]) if len(sys.argv) > 1 else 103
S = reps(p); ctx = setup(p); n = len(S); j = np.arange(p)
w = np.exp(-2j*np.pi*(j**4 % p)/p)/np.sqrt(p)
a = np.r_[w.real, w.imag]; b = np.r_[-w.imag, w.real]; Q, _ = np.linalg.qr(np.c_[a, b, np.eye(2*p)]); B = Q[:, 2:2*p]
d0 = np.load(f'hd_{p}.npz'); Jh = d0['Jh']; F = d0['F']
G = Jh @ Jh.T; lam, U = np.linalg.eigh(G); eta = np.linalg.norm(Jh.T @ np.linalg.solve(G, F)); Gi = np.linalg.inv(G)
def hess_at(x):
    h = 1e-5; H = np.zeros((n, 2*p, 2*p))
    for k in range(2*p):
        e = np.zeros(2*p); e[k] = h; dz = e[:p] + 1j*e[p:]
        H[:, :, k] = (evaluate(x + dz, p, S, ctx, jac=True)[1] - evaluate(x - dz, p, S, ctx, jac=True)[1])/(2*h)
    return np.einsum('ia,vab,bj->vij', B.T, (H + H.transpose(0, 2, 1))/2, B, optimize=True)
def bound(Hh):
    K = np.einsum('vw,vab,wbc->ac', Gi, Hh, Hh); return eta*np.sqrt(np.linalg.eigvalsh((K + K.T)/2)[-1])
out = dict(p=p, centre=round(bound(d0['Hh'].astype(np.float64)), 4))
rng = np.random.default_rng(3)
for t in range(3):
    u = B @ rng.normal(size=B.shape[1]); u /= np.linalg.norm(u); x = w + 2*eta*(u[:p] + 1j*u[p:])
    out[f'random{t}'] = round(bound(hess_at(x)), 4)
print(json.dumps(out), flush=True)
