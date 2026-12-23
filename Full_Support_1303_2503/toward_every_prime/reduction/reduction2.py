"""Sharper version of reduction.py: polynomial majorants of degree 2k (Hermite interpolation of f(x) = 1/(x - lambda) at
the simple node a = lambda_min and double nodes x_1..x_k).  Since f^(2k+1) < 0, q - f = (-f^(2k+1)(xi)/(2k+1)!)(x - a)
prod (x - x_i)^2 >= 0 on [a, oo), so U^T (A - lambda)^{-1} U <= U^T q(A) U, which needs the moments U^T A^m U, m <= 2k.
The nodes are free; they are optimized numerically (any choice gives a valid bound)."""
import sys, json, numpy as np
from scipy.optimize import minimize
from common import *
sys.path.insert(0, REPO + '/toward_every_prime')
from closedJ import Bclosed, J0
def hermite(lam, a, nodes, c):
    """Coefficients (in powers of (x - c)) of the degree-2k polynomial with q(a) = f(a), q(x_i) = f(x_i), q'(x_i) = f'(x_i)."""
    k = len(nodes); deg = 2*k; rows = []; rhs = []
    def prow(x, der=0):
        t = x - c
        return [0.0 if m < der else (np.prod(range(m - der + 1, m + 1)) * t**(m - der)) for m in range(deg + 1)]
    rows.append(prow(a)); rhs.append(1/(a - lam))
    for x in nodes:
        rows.append(prow(x)); rhs.append(1/(x - lam)); rows.append(prow(x, 1)); rhs.append(-1/(x - lam)**2)
    return np.linalg.solve(np.array(rows), np.array(rhs))
def moments(M, U, deg, c):
    out = []; V = U.copy(); Mc = M - c*np.eye(len(M))
    for m in range(deg + 1):
        out.append(U.T @ V); V = Mc @ V
    return out                                  # U^T (M - c)^m U
def form(mom, coef): return sum(cf*X for cf, X in zip(coef, mom))
def bisect(test, lo, hi):
    for _ in range(50):
        mid = (lo + hi)/2
        lo, hi = (mid, hi) if test(mid) else (lo, mid)
    return lo
def bound(mom, a, k, c, test_mat, lo):
    """Best lambda over node choices: test_mat(Q) True means lambda is certified."""
    def lam_for(z):
        nodes = a + np.exp(z)                    # nodes > a
        def ok(lam):
            try: return test_mat(form(mom, hermite(lam, a, nodes, c)), lam)
            except np.linalg.LinAlgError: return False
        return bisect(ok, lo, a - 1e-9)
    best = 0; bz = None
    rng = np.random.default_rng(0)
    for trial in range(12):
        z0 = np.sort(rng.uniform(np.log(0.05), np.log(2.0), k))
        r = minimize(lambda z: -lam_for(z), z0, method='Nelder-Mead', options=dict(maxiter=150, xatol=1e-3, fatol=1e-6))
        if -r.fun > best: best, bz = -r.fun, r.x
    return best, (a + np.exp(bz)).tolist()
for p in (map(int, sys.argv[1:]) if __name__ == "__main__" else []):
    g0, E, L = logs(p); m1 = p - 1; gy = gfun(p); labs = labels(p)
    J = J0(p, 1, Bclosed(p)); G = J @ J.T/36
    O = [i for i, d in enumerate(labs) if d['U'] != 0 and not d['rep']]; X = [i for i, d in enumerate(labs) if d['U'] == 0 or d['rep']]
    T = np.array([labs[i]['T'] for i in O]); lt = L[T]; n = len(O)
    gl = gy[E]; c2 = np.where(np.arange(m1) % 2 == 0, 1.0, -1.0)
    kappa = np.real(np.fft.ifft(np.conj(np.fft.fft(c2*gl))*np.fft.fft(gl)))/p
    D = (lt[:, None] - lt[None, :]) % m1; Ed = np.where(lt % 2 == 0, 1.0, -1.0)
    A = np.eye(n) + Ed[:, None]*kappa[D]; GO = G[np.ix_(O, O)]; Z = GO - A
    zw, zv = np.linalg.eigh(Z); neg = zw < -1e-9; U = zv[:, neg]*np.sqrt(-zw[neg])
    a = np.linalg.eigvalsh(A)[0]; C = G[np.ix_(O, X)]; DX = G[np.ix_(X, X)]
    res = dict(p=p, core_a=float(a), true_lam_GO=float(np.linalg.eigvalsh(GO)[0]), true_lam_G=float(np.linalg.eigvalsh(G)[0]))
    ks = [int(v) for v in sys.argv[2:]] if False else (1, 2, 3)
    for k in ks:
        c = 1.0
        momU = moments(A, U, 2*k, c)
        b1, nodes1 = bound(momU, a, k, c, lambda Q, lam: np.linalg.eigvalsh(Q)[-1] < 1, 0.0)
        momC = moments(GO, C, 2*k, c)
        b2, nodes2 = bound(momC, b1, k, c, lambda Q, lam: np.linalg.eigvalsh(DX - lam*np.eye(len(X)) - Q)[0] > 0, 0.0)
        res[f'k{k}'] = dict(moments_up_to=2*k, bound_lam_GO=round(b1, 5), bound_lam_G=round(b2, 5))
    # weaker core input: if only lambda_min(A) >= a0 were known, what would follow (k = 3)?
    k = 3; momU = moments(A, U, 6, 1.0); momC = moments(GO, C, 6, 1.0); res['if_core_only'] = {}
    for a0 in (0.24, 0.22, 0.20, 0.18):
        b1, _ = bound(momU, a0, k, 1.0, lambda Q, lam: np.linalg.eigvalsh(Q)[-1] < 1, 0.0)
        b2, _ = bound(momC, b1, k, 1.0, lambda Q, lam: np.linalg.eigvalsh(DX - lam*np.eye(len(X)) - Q)[0] > 0, 0.0)
        res['if_core_only'][str(a0)] = round(b2, 5)
    print(json.dumps(res), flush=True)
