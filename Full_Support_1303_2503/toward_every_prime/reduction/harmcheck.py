"""Are the line tests harmonic on R^{2p}?  Trace of the full Euclidean Hessian of every F_v at random points (central
differences of the Jacobian), against the size of the Hessian.  Also the Bochner identity
<Hess F_v, Hess F_w> = (1/2) Laplacian(grad F_v . grad F_w), checked at one point by finite differences."""
import sys, numpy as np
from common import *
from fastnewton3 import setup, evaluate
for p in map(int, sys.argv[1:]):
    S = reps(p); ctx = setup(p); n = len(S); rng = np.random.default_rng(5)
    x = rng.normal(size=p) + 1j*rng.normal(size=p); x /= np.linalg.norm(x)
    def Jac(y): return evaluate(y, p, S, ctx, jac=True)[1]
    h = 1e-4; H = np.zeros((n, 2*p, 2*p))
    for k in range(2*p):
        e = np.zeros(2*p); e[k] = h; dz = e[:p] + 1j*e[p:]
        H[:, :, k] = (Jac(x + dz) - Jac(x - dz))/(2*h)
    H = (H + H.transpose(0, 2, 1))/2
    tr = np.einsum('vkk->v', H); fro = np.sqrt(np.einsum('vab,vab->v', H, H))
    print(f'p={p}: max |trace Hess F_v| = {np.abs(tr).max():.2e}, typical |Hess F_v|_F = {fro.mean():.2f}', flush=True)
    # Bochner at x for v, w = 0, 1:  Laplacian of g(y) = grad F_0(y) . grad F_1(y) by second differences along the 2p axes
    def g(y): Jy = Jac(y); return Jy[0] @ Jy[1]
    h2 = 1e-3; lap = 0.0; g0 = g(x)
    for k in range(2*p):
        e = np.zeros(2*p); e[k] = h2; dz = e[:p] + 1j*e[p:]
        lap += (g(x + dz) - 2*g0 + g(x - dz))/h2**2
    print(f'   Bochner: <H_0, H_1> = {np.sum(H[0]*H[1]):.5f},  Laplacian(grad F_0 . grad F_1)/2 = {lap/2:.5f}', flush=True)
