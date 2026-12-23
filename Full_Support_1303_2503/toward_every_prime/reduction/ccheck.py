"""Closed forms for the border block.  Isotropic column (derived):
  p C[T, iso] = 2 Re[chi2 chi3bar(T) J(chi2, chi3)] - 2 Re chi3(T) - 4p/(p-1) + 4/(p(p-1)),
with J(chi2, chi3) = sum_y chi2(y) chi3(1 - y).  Repeated column: its projection onto the six characters of order
dividing 6 restricted to S (found numerically)."""
import sys, numpy as np
from gram_large import build
from mellin import Mel
for p in map(int, sys.argv[1:]):
    B = build(p); Z = Mel(p); m = p - 1; lT = B['lT']; n = B['n']
    assert np.array_equal(Z.E[lT], B['T'])
    chi = lambda k: np.exp(2j*np.pi*k*lT/6)          # rho_{k m/6} on S: order-6 character to the power k
    y = np.arange(2, p); J23 = sum(Z.chi2(v)*np.exp(2j*np.pi*Z.L[(1 - v) % p]/3) for v in range(2, p))
    pred = (2*np.real(chi(3)*np.conj(chi(2))*J23) - 2*np.real(chi(2)) - 4*p/(p - 1) + 4/(p*(p - 1)))/p
    print(p, 'iso column: max |C - formula| =', np.abs(B['C'][:, 0] - pred).max(), ' |J|^2/p =', abs(J23)**2/p)
    Vc = np.column_stack([chi(k) for k in range(6)])
    for col, name in ((0, 'iso'), (1, 'rep')):
        c = B['C'][:, col]; coef = Vc.conj().T @ c/n
        resid = c - Vc @ coef
        print(f'  {name}: |C|^2 = {np.dot(c, c):.5f}, in span of order-6 characters: {np.linalg.norm(Vc @ coef)**2:.5f},'
              f' residual {np.vdot(resid, resid).real:.5f};  sqrt(p) * coefficients (k=0..5):', np.round(np.sqrt(p)*coef, 3))
