"""The repeated-row column of the border block, extended to all T in F_p^*:
  F(T) = sum_{t : P_T(t) != 0} D_rep(P_T(t)),  P_T(t) = 1 + (t^3 - T t)/T,  D_rep(z) = M_rep(z) - (p-2)/(p-1),
  M_rep(z) = #{t : t^3 - 3t = 2(1 - z)}.  On S, p C[T, rep] = F(T) + 2(2 - p)/(p(p-1)).
Prints the size profile of its Mellin transform."""
import sys, numpy as np
from mellin import Mel
from gram_large import build
for p in map(int, sys.argv[1:]):
    Z = Mel(p); m = p - 1; t = np.arange(p, dtype=np.int64)
    vals = (1 + ((t*t % p*t - 3*t) % p)*pow(-2, -1, p)) % p                                  # P_rep(t)
    Mrep = np.bincount(vals, minlength=p).astype(float); Drep = Mrep - (p - 2)/(p - 1); Drep[0] = 0
    t3 = t*t % p*t % p; F = np.zeros(p)
    for T in range(1, p):
        v = (1 + ((t3 - T*t) % p)*pow(T, -1, p)) % p
        F[T] = Drep[v].sum()                                                                   # Drep[0] = 0 drops P_T(t) = 0
    B = build(p); onS = B['T']
    print(p, 'check on S: max |p C_rep - F - 2(2-p)/(p(p-1))| =', np.abs(p*B['C'][:, 1] - F[onS] - 2*(2 - p)/(p*(p - 1))).max())
    Fh = Z.M(F); a = np.abs(Fh)/np.sqrt(p)
    print('   |Mellin(F)|/sqrt(p): quantiles', np.round(np.quantile(a, [0, .01, .1, .5, .9, .99, 1]), 3),
          ' at trivial, chi2, chi3:', np.round(a[[0, m//2, m//3]], 3))
    pass
