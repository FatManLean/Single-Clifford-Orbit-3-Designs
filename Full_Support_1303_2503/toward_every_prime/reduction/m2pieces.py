"""Split the second-order moment T2 = M2 - 2 M1 + M0 into pieces by the parts of the three sigma factors:
  T2(psi, psi') = (1/(p m^2)) sum_{j1, j2} khat(j1) khat(j2) sigma(chi2 psibar rho_{j1}^{-1}) sigma(chi2 rho_{j1} rho_{j2}^{-1}) sigma(psi' rho_{j2}),
each sigma = d + G + J + c as in m1pieces.py.  The inner sum over j2 is a circular convolution (FFT)."""
import sys, itertools, numpy as np
from mellin import Mel
def setup(p):
    Z = Mel(p); m = p - 1; j = np.arange(m)
    Gg = Z.M(Z.g); kh = Gg[(m//2 - j) % m]*Gg[j]/p
    xx = np.arange(2, p); h = np.zeros(p); chi2v = np.array([0] + [Z.chi2(v) for v in range(1, p)], float); h[xx] = chi2v[(1 - xx) % p]
    J0 = Z.M(h); c = 27*Z.inv(4) % p; rc = np.exp(2j*np.pi*j*Z.L[c]/m)
    sd = np.zeros(m, complex); sd[0] = (p - 1)/6
    return Z, m, kh, dict(d=sd, G=Gg[(-j) % m]/3, J=rc*J0/6, c=-rc/2)
def T2pieces(p, which=None):
    Z, m, kh, parts = setup(p); j = np.arange(m); six = [k*m//6 for k in range(6)]
    out = {}
    for a, b, c in itertools.product(parts, repeat=3):
        if which and a + b + c not in which: continue
        B = parts[b]; T = np.zeros((6, 6), complex)
        for i2, k2 in enumerate(six):
            Cv = kh*parts[c][(k2 + j) % m]                      # C(j2)
            conv = np.fft.ifft(np.fft.fft(B)*np.fft.fft(Cv))    # (B * C)(r) = sum_j2 B(r - j2) C(j2)
            inner = conv[(m//2 + j) % m]                         # r = m/2 + j1
            for i1, k1 in enumerate(six):
                T[i1, i2] = (kh*parts[a][(m//2 - k1 - j) % m]*inner).sum()/(p*m*m)
        out[a + b + c] = T
    return out
if __name__ == '__main__':
    ps = [int(a) for a in sys.argv[1:]]; res = {p: T2pieces(p) for p in ps}
    for key in res[ps[0]]:
        mags = [np.abs(res[p][key]).max() for p in ps]
        if max(mags) > 2e-3: 
            print(f'{key}: max |entry|', np.round(mags, 5))
            for p in ps:
                T = res[p][key]; print('   p', p, 'diag', np.round(np.diag(T), 5), ' [2,4]', np.round(T[2, 4], 5), ' [1,5]', np.round(T[1, 5], 5))
    for p in ps:
        tot = sum(res[p].values()); print(p, 'T2 diag', np.round(np.diag(tot).real, 5), 'max offdiag', np.round(np.abs(tot - np.diag(np.diag(tot))).max(), 5))
