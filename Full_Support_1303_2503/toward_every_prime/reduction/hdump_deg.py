"""Dump horizontal Hessians, Jacobian and F at the phase e(-j^deg/p) (for offline analysis): hd<deg>_<p>.npz.  Usage: hdump_deg.py deg p1 p2 ..."""
import sys, time, numpy as np
from common import *
from fastnewton3 import setup, evaluate
deg = int(sys.argv[1])
for p in map(int, sys.argv[2:]):
    t0 = time.time(); S = reps(p); ctx = setup(p); n = len(S); j = np.arange(p); lab = labels(p)
    iso = [i for i, d in enumerate(lab) if d['U'] == 0][0]; rep = [i for i, d in enumerate(lab) if d['rep']][0]
    w = np.exp(-2j*np.pi*np.array([pow(int(t), deg, p) for t in j])/p)/np.sqrt(p)
    Fw, J = evaluate(w, p, S, ctx, jac=True)
    a = np.r_[w.real, w.imag]; b = np.r_[-w.imag, w.real]; Q, _ = np.linalg.qr(np.c_[a, b, np.eye(2*p)]); B = Q[:, 2:2*p]
    h = 1e-5; H = np.zeros((n, 2*p, 2*p), np.float32)
    for k in range(2*p):
        e = np.zeros(2*p); e[k] = h; dz = e[:p] + 1j*e[p:]
        H[:, :, k] = (evaluate(w + dz, p, S, ctx, jac=True)[1] - evaluate(w - dz, p, S, ctx, jac=True)[1])/(2*h)
    Hh = np.einsum('ia,vab,bj->vij', B.T.astype(np.float32), (H + H.transpose(0, 2, 1))/2, B.astype(np.float32), optimize=True)
    np.savez(f"hd{deg}_{p}.npz", Hh=Hh, Jh=J @ B, F=Fw, iso=iso, rep=rep)
    print(p, 'done', round(time.time() - t0, 1), flush=True)
