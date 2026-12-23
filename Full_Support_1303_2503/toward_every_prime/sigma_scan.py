"""Smallest singular value of the Jacobian at every quartic phase class (closed form, floating point; not a proof).
usage: python3 -B sigma_scan.py p1 p2 ...   (primes p = 1 mod 3)"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.path.insert(0, os.path.dirname(HERE))
import numpy as np
from closedJ import Bclosed, J0, quartic_classes
for p in map(int, sys.argv[1:]):
    assert p % 3 == 1 and all(p % k for k in range(2, int(p**.5) + 1))
    Bc = Bclosed(p); sv = []
    for c in quartic_classes(p):
        J = J0(p, c, Bc); sv.append((c, float(np.linalg.eigvalsh(J @ J.T)[0]**.5)))
    print(f'p={p} mod24={p % 24} n={len(Bc[0])}: ' + ', '.join(f'c={c} {s:.3f}' for c, s in sv) + f'   best {max(s for _, s in sv):.3f}', flush=True)
