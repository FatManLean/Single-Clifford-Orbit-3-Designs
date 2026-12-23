"""Per-row Hessian norms at the quartic phase (which rows are worst), and the flattening bound
kappa <= ||sum_v H_v^2||^{1/2} (horizontal).  Floating point."""
import sys, numpy as np
from common import *
from fastnewton3 import setup, evaluate
for p in map(int, sys.argv[1:]):
    S = reps(p); ctx = setup(p); n = len(S); j = np.arange(p); lab = labels(p)
    w = np.exp(-2j*np.pi*(j**4 % p)/p)/np.sqrt(p)
    h = 1e-5; H = np.zeros((n, 2*p, 2*p))
    for k in range(2*p):
        d = np.zeros(2*p); d[k] = h; dz = d[:p] + 1j*d[p:]
        H[:, :, k] = (evaluate(w + dz, p, S, ctx, jac=True)[1] - evaluate(w - dz, p, S, ctx, jac=True)[1])/(2*h)
    H = (H + H.transpose(0, 2, 1))/2
    a = np.r_[w.real, w.imag]; b = np.r_[-w.imag, w.real]; Q, _ = np.linalg.qr(np.c_[a, b, np.eye(2*p)]); B = Q[:, 2:2*p]
    Hh = np.einsum('ia,vab,bj->vij', B.T, H, B)
    specs = np.array([np.abs(np.linalg.eigvalsh(Hh[v])).max() for v in range(n)])
    tags = ['iso' if d['U'] == 0 else ('rep' if d['rep'] else '') for d in lab]
    order = np.argsort(-specs)
    flat = np.sqrt(np.linalg.eigvalsh(np.einsum('vij,vjk->ik', Hh, Hh)).max())
    print(f'p={p}: flattening bound {flat:.2f} ({flat/np.sqrt(p):.2f} sqrt p); top rows:',
          ', '.join(f'{specs[v]:.1f}{"("+tags[v]+")" if tags[v] else ""}' for v in order[:4]),
          f'; median row {np.median(specs):.1f}; flattening w/o iso,rep:',
          f'{np.sqrt(np.linalg.eigvalsh(np.einsum("vij,vjk->ik", Hh[[v for v in range(n) if not tags[v]]], Hh[[v for v in range(n) if not tags[v]]])).max()):.2f}', flush=True)
