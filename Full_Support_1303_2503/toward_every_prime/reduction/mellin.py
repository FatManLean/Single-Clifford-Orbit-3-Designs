"""Mellin (multiplicative-character) formulas behind the moment conditions, p = 1 (mod 6).
Characters rho_j(x) = e(j log_g(x)/(p-1)), j mod m = p - 1.  For f on F_p^*, M[f](j) = sum_x f(x) rho_j(x).
  phi(x) = x(x-1)^2, N(w) = #{x : phi(x) = w}, g = N - 1,  Gg(j) = M[g](j)
  S = {T : N(1/T) = 3},  sigma(j) = M[1_S](j)
  kappa(t) = (1/p) sum_u chi2(u) g(u) g(ut),  khat(j) = M[kappa](j)
Claims (checked by check()):
  (G)  Gg(0) = -1;  Gg(j) = J0(rho_j, rho_j^2) := sum_{x != 0,1} rho_j(x) rho_j^2(1-x) for j != 0
  (S)  1_S(T) = (1 + chi2(4T - 27) + 2 g(1/T))/6 - (1/2)[T = 27/4], hence
       sigma(j) = (p-1)/6 [j=0] + Gg(-j)/3 + rho_j(27/4) J0(rho_j, chi2)/6 - rho_j(27/4)/2
  (K)  khat(j) = Gg(j + m/2) conj... precisely khat(j) = Gg(m/2 - j) Gg(j) / p   (indices mod m)"""
import sys, numpy as np
from core_lanczos import gen
class Mel:
    def __init__(self, p):
        self.p = p; m = self.m = p - 1; g0 = gen(p); E = np.empty(m, np.int64); e = 1
        for i in range(m): E[i] = e; e = e*g0 % p
        L = np.zeros(p, np.int64); L[E] = np.arange(m); self.E, self.L = E, L
        x = np.arange(p, dtype=np.int64); self.N = np.bincount(x*(x - 1) % p*(x - 1) % p, minlength=p)
        self.g = self.N - 1.0
    def M(self, f):                       # f indexed by x in F_p (f[0] ignored)
        return self.m*np.fft.ifft(np.asarray(f, complex)[self.E])
    def rho(self, j, x):                  # rho_j(x)
        return np.exp(2j*np.pi*j*self.L[x % self.p]/self.m)
    def chi2(self, x): x = x % self.p; return 0 if x == 0 else (1 if pow(int(x), self.m//2, self.p) == 1 else -1)
    def inv(self, a): return pow(int(a) % self.p, -1, self.p)
def check(p):
    Z = Mel(p); m, pp = Z.m, p; x = np.arange(p)
    Gg = Z.M(Z.g)
    # (G)
    J0sq = np.array([sum(Z.rho(j, xx)*Z.rho(2*j, (1 - xx) % p) for xx in range(2, p)) for j in (1, 5, m//2, m//3, m//6)])
    eG = max(abs(Gg[0] + 1), max(abs(Gg[j] - v) for j, v in zip((1, 5, m//2, m//3, m//6), J0sq)))
    # (S)
    S = np.zeros(p); T = np.arange(1, p); S[T] = (Z.N[[Z.inv(t) for t in T]] == 3)
    sig = Z.M(S)
    chi2v = np.array([0] + [Z.chi2(v) for v in range(1, p)], float)
    h = np.zeros(p); xx = np.arange(2, p); h[xx] = chi2v[(1 - xx) % p]        # h(x) = chi2(1-x), x != 0,1
    J0c = Z.M(h); c = 27*Z.inv(4) % p; rc = Z.rho(np.arange(m), np.full(m, c))
    pred = np.zeros(m, complex); pred[0] += (p - 1)/6
    pred += Gg[(-np.arange(m)) % m]/3 + rc*J0c/6 - rc/2
    eS = np.abs(sig - pred).max()
    # (K)
    kap = np.zeros(p); gl = Z.g[Z.E]; c2 = np.where(np.arange(m) % 2 == 0, 1.0, -1.0)
    kap[Z.E] = np.real(np.fft.ifft(np.conj(np.fft.fft(c2*gl))*np.fft.fft(gl)))/p
    kh = Z.M(kap); j = np.arange(m)
    eK = np.abs(kh - Gg[(m//2 - j) % m]*Gg[j]/p).max()
    return dict(p=p, err_G=float(eG), err_S=float(eS), err_K=float(eK), n=int(S.sum()))
if __name__ == '__main__':
    for a in sys.argv[1:]: print(check(int(a)))
