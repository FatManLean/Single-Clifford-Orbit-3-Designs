"""Check the closed form of Z = G_O - (I + E K_S) on ordinary rows:
Z = -(1/p) sum over the four exceptional characters chi of v_chi v_chi^*  -  (4/p)(11^T - 1_+ 1_+^T)  -  (4/p^2) 11^T,
where v_chi = chi restricted to S and 1_+ is the indicator of chi2(T) = +1."""
import sys, numpy as np
from common import *
sys.path.insert(0, REPO + '/toward_every_prime')
from closedJ import Bclosed, J0
for p in map(int, sys.argv[1:]):
    g0, E, L = logs(p); m1 = p - 1; gy = gfun(p); labs = labels(p)
    G = (lambda J: J @ J.T/36)(J0(p, 1, Bclosed(p)))
    O = [i for i, d in enumerate(labs) if d['U'] != 0 and not d['rep']]
    lt = L[np.array([labs[i]['T'] for i in O])]; n = len(O)
    gl = gy[E]; c2 = np.where(np.arange(m1) % 2 == 0, 1.0, -1.0)
    kappa = np.real(np.fft.ifft(np.conj(np.fft.fft(c2*gl))*np.fft.fft(gl)))/p
    Ed = np.where(lt % 2 == 0, 1.0, -1.0); A = np.eye(n) + Ed[:, None]*kappa[(lt[:, None] - lt[None, :]) % m1]
    V = np.c_[np.ones(n), Ed, np.exp(2j*np.pi*lt/3), np.exp(-2j*np.pi*lt/3)]
    one = np.ones((n, n)); plus = (Ed == 1).astype(float)
    Zf = -(V @ V.conj().T).real/p - (4/p)*(one - np.outer(plus, plus)) - (4/p**2)*one
    print(p, 'max |G_O - A - Z_formula| =', np.abs(G[np.ix_(O, O)] - A - Zf).max(), flush=True)
