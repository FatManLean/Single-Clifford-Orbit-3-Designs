"""Is the quintic-phase Gram matrix a (twisted) convolution on the labels, i.e. does entry (v,w) depend only on
T_w/T_v and a few characters of T_v?  Group off-diagonal entries by the ratio and measure the spread."""
import sys, numpy as np
from collections import defaultdict
from common import *
from fastnewton3 import setup, evaluate
def horiz(x, p):
    X = np.c_[np.r_[x.real, x.imag], np.r_[-x.imag, x.real]]
    Q, _ = np.linalg.qr(np.c_[X, np.eye(2*p)]); return Q[:, 2:2*p]
for p in map(int, sys.argv[1:]):
    S = reps(p); ctx = setup(p); j = np.arange(p); lab = labels(p); g0, E, L = logs(p)
    for name, z in [('quartic', np.exp(-2j*np.pi*(j**4 % p)/p)), ('quintic', np.exp(-2j*np.pi*np.array([pow(int(t), 5, p) for t in j])/p))]:
        z = z/np.linalg.norm(z); F, G = evaluate(z, p, S, ctx, jac=True); Jh = G @ horiz(z, p); Gm = Jh @ Jh.T/36
        idx = [i for i, d in enumerate(lab) if d['U'] != 0 and not d['rep']]
        groups = defaultdict(list)
        for a in idx:
            for b in idx:
                if a == b: continue
                r = lab[b]['T']*pow(lab[a]['T'], -1, p) % p
                key = (r, chi2(lab[a]['T'], p))
                groups[key].append(Gm[a, b])
        spreads = [np.ptp(v) for v in groups.values() if len(v) > 1]
        scale = np.sqrt(np.mean([x**2 for v in groups.values() for x in v]))
        print(f'p={p} {name}: groups with >1 entry {len(spreads)}, median spread/rms {np.median(spreads)/scale:.3f}, max spread/rms {np.max(spreads)/scale:.3f}', flush=True)
