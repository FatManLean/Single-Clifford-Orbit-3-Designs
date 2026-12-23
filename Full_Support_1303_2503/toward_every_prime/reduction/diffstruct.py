"""p = 13 (mod 24): is the difference of the two quartic-class Gram matrices, G_1 - G_c2, a twisted multiplicative
convolution on the ordinary labels?  Test D[T, T'] = psi(T) h(T/T') (or psi(T) psi'(T') h(T/T')) for characters psi, psi' of
order dividing 24, by the spread of D[T,T'] / (psi(T) psi'(T')) within each ratio class T/T'."""
import sys, json, itertools, numpy as np
from common import *
sys.path.insert(0, REPO + '/toward_every_prime')
from closedJ import Bclosed, J0
p = int(sys.argv[1]); g0, E, L = logs(p); m1 = p - 1; labs = labels(p)
from assess import quartic_classes
cs = quartic_classes(p); print('classes', cs)
Bc = Bclosed(p); G = [(lambda J: J @ J.T/36)(J0(p, c, Bc)) for c in cs[:2]]
O = [i for i, d in enumerate(labs) if d['U'] != 0 and not d['rep']]; lt = L[np.array([labs[i]['T'] for i in O])]
D = (G[0] - G[1])[np.ix_(O, O)]; M = (G[0] + G[1])[np.ix_(O, O)]/2
print('rms of G1 - G2 on ordinary rows', np.sqrt((D**2).mean()), ' rms of mean', np.sqrt((M**2).mean()))
R = (lt[:, None] - lt[None, :]) % m1
best = []
o = int(np.gcd(24, m1))
for k1 in range(o):
    for k2 in range(o):
        ph = np.exp(2j*np.pi*(k1*lt[:, None] + k2*lt[None, :])/o)
        X = D/ph                       # should depend only on R
        num = 0; den = 0
        for r in np.unique(R):
            v = X[R == r]
            if len(v) > 1: num += ((np.abs(v - v.mean()))**2).sum(); den += (np.abs(v)**2).sum()
        best.append((num/den, k1, k2))
best.sort(); print('best twisted-convolution fits (relative spread, k1, k2 in units of 1/o):', [(round(a, 4), b, c) for a, b, c in best[:5]])
