"""Worst-case curvature at the quartic phase: kappa = max over unit horizontal z of ||D^2F(w)[z,z]||_2.
Hessians H_v (2p x 2p, real coordinates) by central differences of the exact Jacobian; maximize sum_v (z^T H_v z)^2
over unit horizontal z by a power-type iteration from many starts.  Floating point."""
import sys, numpy as np
from common import *
from fastnewton3 import setup, evaluate
for p in map(int, sys.argv[1:]):
    S = reps(p); ctx = setup(p); n = len(S); j = np.arange(p)
    w = np.exp(-2j*np.pi*(j**4 % p)/p)/np.sqrt(p)
    h = 1e-5; H = np.zeros((n, 2*p, 2*p))
    for k in range(2*p):
        d = np.zeros(2*p); d[k] = h; dz = d[:p] + 1j*d[p:]
        Gp = evaluate(w + dz, p, S, ctx, jac=True)[1]; Gm = evaluate(w - dz, p, S, ctx, jac=True)[1]
        H[:, :, k] = (Gp - Gm)/(2*h)
    H = (H + H.transpose(0, 2, 1))/2
    # horizontal projector: orthogonal to w and i*w in real coordinates
    a = np.r_[w.real, w.imag]; b = np.r_[-w.imag, w.real]; Q, _ = np.linalg.qr(np.c_[a, b, np.eye(2*p)]); B = Q[:, 2:2*p]
    Hh = np.einsum('ia,vab,bj->vij', B.T, H, B)
    rng = np.random.default_rng(0); best = 0
    for start in range(40):
        z = rng.normal(size=2*p - 2); z /= np.linalg.norm(z)
        for it in range(300):
            q = np.einsum('i,vij,j->v', z, Hh, z)
            g = np.einsum('v,vij,j->i', q, Hh, z); z2 = g/np.linalg.norm(g)
            if np.linalg.norm(z2 - z) < 1e-10: z = z2; break
            z = z2
        q = np.einsum('i,vij,j->v', z, Hh, z); best = max(best, np.linalg.norm(q))
    # also the polarized operator norm bound: max over unit z of max_v |z^T H_v z| and sum of spectral norms
    specs = np.array([np.abs(np.linalg.eigvalsh(Hh[v])).max() for v in range(n)])
    print(f'p={p} n={n}: kappa_sup ~ {best:.2f} (kappa/sqrt p = {best/np.sqrt(p):.3f}); max_v ||H_v|| = {specs.max():.2f};'
          f' sqrt(sum_v ||H_v||^2) = {np.sqrt((specs**2).sum()):.2f}', flush=True)
