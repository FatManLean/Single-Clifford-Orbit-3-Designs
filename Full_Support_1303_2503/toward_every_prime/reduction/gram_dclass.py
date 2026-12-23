"""For p = 13 or 1 (mod 24) (d = 2, 4 quartic classes): is G_c = J_c J_c^T / 36 a twisted convolution on the labels,
i.e. does entry (v,w) depend only on T_w/T_v together with chi_k(T_v) for k | 4 or 12?  Uses the closed-form Jacobian."""
import sys, numpy as np
from collections import defaultdict
from common import *
from closedJ import Bclosed, J0, quartic_classes
for p in map(int, sys.argv[1:]):
    lab = labels(p); g0, E, L = logs(p); Bc = Bclosed(p)
    idx = [i for i, d in enumerate(lab) if d['U'] != 0 and not d['rep']]
    for c in quartic_classes(p)[:2]:
        J = J0(p, c, Bc); G = J @ J.T/36
        res = {}
        for name, key in [('ratio + chi2', lambda a: L[lab[a]['T']] % 2), ('ratio + chi4', lambda a: L[lab[a]['T']] % 4),
                          ('ratio + chi12', lambda a: L[lab[a]['T']] % 12), ('ratio + chi4(T) + chi3(V)', lambda a: (L[lab[a]['T']] % 4, L[lab[a]['V']] % 3))]:
            groups = defaultdict(list)
            for a in idx:
                for b in idx:
                    if a != b: groups[((lab[b]['T']*pow(lab[a]['T'], -1, p)) % p, key(a))].append(G[a, b])
            sp = [np.ptp(v) for v in groups.values() if len(v) > 1]
            res[name] = round(float(np.median(sp)/np.sqrt(np.mean(G[np.ix_(idx, idx)]**2))), 3) if sp else None
        print(p, p % 24, 'c =', c, 'median spread/rms by grouping:', res, flush=True)
