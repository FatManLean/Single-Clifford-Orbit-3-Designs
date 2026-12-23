"""Split the first-order moment into pieces.  With sigma = sigma_d + sigma_G + sigma_J + sigma_c
(delta at the trivial character, Gg(-j)/3, rho_j(27/4) J0(rho_j, chi2)/6, -rho_j(27/4)/2),
  T1(psi, psi') = (1/(p m)) sum_j khat(j) sigma(chi2 psibar rho_j^{-1}) sigma(psi' rho_j)
is the order-1 part of M1 = V^* (I + E K_S) V / p.  Characters of order dividing 6 are indexed by k (rho_{k m/6})."""
import sys, numpy as np
from mellin import Mel
def pieces(p):
    Z = Mel(p); m = p - 1; j = np.arange(m)
    Gg = Z.M(Z.g); kh = Gg[(m//2 - j) % m]*Gg[j]/p
    xx = np.arange(2, p); h = np.zeros(p); chi2v = np.array([0] + [Z.chi2(v) for v in range(1, p)], float); h[xx] = chi2v[(1 - xx) % p]
    J0 = Z.M(h); c = 27*Z.inv(4) % p; rc = np.exp(2j*np.pi*j*Z.L[c]/m)
    sd = np.zeros(m, complex); sd[0] = (p - 1)/6
    parts = dict(d=sd, G=Gg[(-j) % m]/3, J=rc*J0/6, c=-rc/2)
    six = [k*m//6 for k in range(6)]
    out = {}
    for a in parts:
        for b in parts:
            T = np.zeros((6, 6), complex)
            for i1, k1 in enumerate(six):
                for i2, k2 in enumerate(six):
                    # sigma(chi2 psibar rho_j^{-1}) has index m/2 - k1 - j; sigma(psi' rho_j) has index k2 + j
                    T[i1, i2] = (kh*parts[a][(m//2 - k1 - j) % m]*parts[b][(k2 + j) % m]).sum()/(p*m)
            out[a + b] = T
    return out
if __name__ == '__main__':
    res = {int(a): pieces(int(a)) for a in sys.argv[1:]}
    ps = sorted(res)
    for key in res[ps[0]]:
        mags = [np.abs(res[p][key]).max() for p in ps]
        print(f'{key}: max |entry| at p = {ps}:', np.round(mags, 5))
    for p in ps:
        tot = sum(res[p].values())
        print(p, 'T1 total (6x6, real/imag):'); print(np.round(tot.real, 4)); print(np.round(tot.imag, 4))
        for key in ('GG', 'GJ', 'JG', 'JJ'):
            print(' ', key, 'diag', np.round(np.diag(res[p][key]), 4)); print('   antidiag-ish (k, 6-k):', np.round([res[p][key][k, (6 - k) % 6] for k in range(6)], 4))
