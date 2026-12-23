import sys, numpy as np
from common import *
sys.path.insert(0, REPO + '/toward_every_prime')
from closedJ import Bclosed, J0
p = int(sys.argv[1])
g0, E, L = logs(p); m1 = p - 1; gy = gfun(p); labs = labels(p)
J = J0(p, 1, Bclosed(p)); G = J @ J.T/36
O = [i for i, d in enumerate(labs) if d['U'] != 0 and not d['rep']]
T = np.array([labs[i]['T'] for i in O]); lt = L[T]; n = len(O)
gl = gy[E]; c2 = np.where(np.arange(m1) % 2 == 0, 1.0, -1.0)
kappa = np.real(np.fft.ifft(np.conj(np.fft.fft(c2*gl))*np.fft.fft(gl)))/p
auto = np.real(np.fft.ifft(np.conj(np.fft.fft(gl))*np.fft.fft(gl)))/p
D = (lt[:, None] - lt[None, :]) % m1; Ed = np.where(lt % 2 == 0, 1.0, -1.0)
C1 = auto[D]; A = np.eye(n) + Ed[:, None]*kappa[D]
U = np.c_[np.ones(n), Ed, np.sqrt(2)*np.cos(2*np.pi*lt/3), np.sqrt(2)*np.sin(2*np.pi*lt/3)]/np.sqrt(p)
GO = G[np.ix_(O, O)]
print('C1 vs I - UU^T: max', np.abs(C1 - (np.eye(n) - U @ U.T)).max(), ' diag C1 range', C1.diagonal().min(), C1.diagonal().max())
R = GO - (C1 + Ed[:, None]*kappa[D]); print('G_O - (C1 + E K): max', np.abs(R).max(), ' op norm', np.abs(np.linalg.eigvalsh(R)).max())
s = np.linalg.svd(R, compute_uv=False); print('top singular values of residual', np.round(s[:6], 5))
print('residual values (x p):', np.unique(np.round(R*p, 3))[:20])
Pm = (R*p < -2)
print('fraction of -4/p entries', Pm.mean())
c3 = lt % 3; d0 = {k: labs[O[0]][k] for k in labs[O[0]]}; print('label keys', list(labs[O[0]].keys()))
hyps = {'E_i==E_j': Ed[:, None] == Ed[None, :], 'E_i==E_j==1': (Ed[:, None] == 1) & (Ed[None, :] == 1), 'E_i==E_j==-1': (Ed[:, None] == -1) & (Ed[None, :] == -1),
        'c3_i==c3_j': c3[:, None] == c3[None, :], 'c3 both 0': (c3[:, None] == 0) & (c3[None, :] == 0)}
for k in ('U', 'V'):
    if k in labs[O[0]]:
        vals = np.array([labs[i][k] for i in O]); ch = np.array([chi2(int(v), p) for v in vals]); hyps[f'chi2({k}) equal'] = ch[:, None] == ch[None, :]
        hyps[f'chi2({k}) both +1'] = (ch[:, None] == 1) & (ch[None, :] == 1); hyps[f'chi2({k}) both -1'] = (ch[:, None] == -1) & (ch[None, :] == -1)
        Lv = L[vals % p] % 3; hyps[f'chi3({k}) equal'] = Lv[:, None] == Lv[None, :]
for k, h in hyps.items(): print(f'{k:20s} agreement {np.mean(h == Pm):.4f}')
idx = np.where(Pm.any(1))[0]; print('rows touched', len(idx), 'of', n)
