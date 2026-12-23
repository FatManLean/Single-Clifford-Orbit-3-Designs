"""Gram matrix of the horizontal Jacobian at the quartic and quintic phases: off-diagonal size scaling (times sqrt p and
times p), Gershgorin bound, spectrum edges.  If off-diagonals were O(1/p), Gershgorin would prove a uniform bound."""
import sys, numpy as np
from common import *
from fastnewton3 import setup, evaluate
def horiz(x, p):
    X = np.c_[np.r_[x.real, x.imag], np.r_[-x.imag, x.real]]
    Q, _ = np.linalg.qr(np.c_[X, np.eye(2*p)]); return Q[:, 2:2*p]
for p in map(int, sys.argv[1:]):
    S = reps(p); ctx = setup(p); j = np.arange(p); lab = labels(p)
    ordinary = np.array([d['U'] != 0 and not d['rep'] for d in lab])
    for name, z in [('quartic', np.exp(-2j*np.pi*(j**4 % p)/p)), ('quintic', np.exp(-2j*np.pi*np.array([pow(int(t), 5, p) for t in j])/p))]:
        if name == 'quintic' and p % 5 == 1: continue
        z = z/np.linalg.norm(z); F, G = evaluate(z, p, S, ctx, jac=True); Jh = G @ horiz(z, p)
        Gm = Jh @ Jh.T; d = np.sqrt(np.diag(Gm)); Gn = Gm/np.outer(d, d)
        sub = Gn[np.ix_(ordinary, ordinary)]; off = sub - np.diag(np.diag(sub))
        lam = np.linalg.eigvalsh(sub)
        print(f'p={p} {name:8s}: diag mean {np.mean(np.diag(Gm)[ordinary]):.2f}; max|off|*sqrt(p) {np.abs(off).max()*np.sqrt(p):.2f}, rms|off|*sqrt(p) {np.sqrt((off**2).mean())*np.sqrt(p):.2f}, rms*p {np.sqrt((off**2).mean())*p:.2f};'
              f' Gershgorin lower {1 - np.abs(off).sum(1).max():.2f}; normalized lambda in [{lam[0]:.3f}, {lam[-1]:.3f}]', flush=True)
