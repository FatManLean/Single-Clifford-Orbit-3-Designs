"""Spectrum of individual row Hessians (horizontal) at the quartic phase: is each H_v low-rank plus small?
Also: overlap of the dominant eigenvectors across rows (shared directions?)."""
import sys, numpy as np
from common import *
from fastnewton3 import setup, evaluate
p = int(sys.argv[1]); S = reps(p); ctx = setup(p); n = len(S); j = np.arange(p); lab = labels(p)
w = np.exp(-2j*np.pi*(j**4 % p)/p)/np.sqrt(p)
h = 1e-5; H = np.zeros((n, 2*p, 2*p))
for k in range(2*p):
    d = np.zeros(2*p); d[k] = h; dz = d[:p] + 1j*d[p:]
    H[:, :, k] = (evaluate(w + dz, p, S, ctx, jac=True)[1] - evaluate(w - dz, p, S, ctx, jac=True)[1])/(2*h)
H = (H + H.transpose(0, 2, 1))/2
a = np.r_[w.real, w.imag]; b = np.r_[-w.imag, w.real]; Q, _ = np.linalg.qr(np.c_[a, b, np.eye(2*p)]); B = Q[:, 2:2*p]
Hh = np.einsum('ia,vab,bj->vij', B.T, H, B)
np.save(f'Hh_{p}.npy', Hh); np.save(f'B_{p}.npy', B)
for v in [0, 1, 2, n//2, n-1]:
    ev = np.linalg.eigvalsh(Hh[v]); ae = np.sort(np.abs(ev))[::-1]
    tag = 'iso' if lab[v]['U'] == 0 else ('rep' if lab[v]['rep'] else 'ord')
    print(f'row {v} ({tag}): top |eig| {np.round(ae[:8], 1)}; 9th {ae[8]:.2f}; median {np.median(ae):.3f}; frob {np.linalg.norm(Hh[v]):.1f}; frob after top8 {np.sqrt((ae[8:]**2).sum()):.2f}')
# shared dominant subspace: stack top-4 eigvecs of all rows, singular values
V = []
for v in range(n):
    ev, U = np.linalg.eigh(Hh[v]); idx = np.argsort(-np.abs(ev))[:4]; V.append(U[:, idx])
V = np.hstack(V); sv = np.linalg.svd(V, compute_uv=False)
print('stacked top-4 eigenvectors of all rows: singular values', np.round(sv[:12], 2), '... total', V.shape[1])
