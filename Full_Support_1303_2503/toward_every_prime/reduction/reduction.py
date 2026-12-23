"""From the one-sided core bound to the full Gram matrix, with a rigorous two-moment lemma.

Lemma.  Let A be real symmetric with lambda_min(A) >= a, let lambda < a < x0, f(x) = 1/(x - lambda), and
q(x) = f(x0) + f'(x0)(x - x0) + g (x - x0)^2 with g chosen so that q(a) = f(a).  Then q >= f on [a, oo)
(q - f has zeros a, x0, x0 and third derivative -f''' > 0), so (A - lambda)^{-1} <= q(A) and, for any U,
U^T (A - lambda)^{-1} U <= U^T q(A) U, which only needs U^T U, U^T A U and U^T A^2 U.
Hence lambda_min(A - U U^T) >= lambda whenever lambda_max(U^T q(A) U) < 1, and for a bordered matrix
[[B, C], [C^T, D]] with lambda_min(B) >= b, lambda_min >= lambda whenever D - lambda - C^T q_B(B) C > 0.

Applied here: on the ordinary rows G_O - A is exactly of low rank (rank 4 numerically: the exceptional characters, trivial,
chi2 and cubic, on S, plus a term in span{1, chi2} with entries -4/p off the chi2 = +1 block), where A = I + E K_S is the
clean core.  Its negative part U U^T is kept; its positive part is dropped.  The isotropic and repeated rows are the border.
Input taken as given: a = lambda_min(A) (the open core inequality).  Everything else is a moment of an explicit vector."""
import sys, json, numpy as np
from common import *
sys.path.insert(0, REPO + '/toward_every_prime')
from closedJ import Bclosed, J0
def qcoef(lam, a, x0):
    f = lambda x: 1/(x - lam); fp = -1/(x0 - lam)**2
    g = (f(a) - f(x0) - fp*(a - x0))/(a - x0)**2
    return f(x0), fp, g                        # q(x) = c0 + c1 (x - x0) + g (x - x0)^2
def qform(M, U, lam, a, x0):
    c0, c1, g = qcoef(lam, a, x0); MU = M @ U; X0 = U.T @ U; X1 = U.T @ MU; X2 = MU.T @ MU
    return c0*X0 + c1*(X1 - x0*X0) + g*(X2 - 2*x0*X1 + x0*x0*X0)
def best_lambda(test, a, lo=0.0):
    hi = a - 1e-9
    for _ in range(60):
        mid = (lo + hi)/2
        if test(mid): lo = mid
        else: hi = mid
    return lo
for p in map(int, sys.argv[1:]):
    g0, E, L = logs(p); m1 = p - 1; gy = gfun(p); labs = labels(p)
    J = J0(p, 1, Bclosed(p)); G = J @ J.T/36
    O = [i for i, d in enumerate(labs) if d['U'] != 0 and not d['rep']]; X = [i for i, d in enumerate(labs) if d['U'] == 0 or d['rep']]
    T = np.array([labs[i]['T'] for i in O]); lt = L[T]; n = len(O)
    gl = gy[E]; c2 = np.where(np.arange(m1) % 2 == 0, 1.0, -1.0)
    kappa = np.real(np.fft.ifft(np.conj(np.fft.fft(c2*gl))*np.fft.fft(gl)))/p
    D = (lt[:, None] - lt[None, :]) % m1; Ed = np.where(lt % 2 == 0, 1.0, -1.0)
    A = np.eye(n) + Ed[:, None]*kappa[D]
    GO = G[np.ix_(O, O)]; Z = GO - A                     # exactly low rank: exceptional characters and a 2-dim term in span{1, chi2}
    zw, zv = np.linalg.eigh(Z); keep = np.abs(zw) > 1e-9; err = float(np.abs(zw[~keep]).max())
    neg = zw < -1e-9; U = zv[:, neg]*np.sqrt(-zw[neg])                  # G_O >= A - U U^T (the positive part only helps)
    zspec = sorted(np.round(zw[keep], 5).tolist())
    ev = np.linalg.eigvalsh(A); a = ev[0]; amax = ev[-1]
    # step 1: lambda_min(G_O) >= lam1 from (a, moments of U)
    best1 = 0
    for x0 in np.linspace(a + 0.05, 2.0, 80):
        l = best_lambda(lambda lam: np.linalg.eigvalsh(qform(A, U, lam, a, x0))[-1] < 1, a)
        best1 = max(best1, l)
    # step 2: border with isotropic and repeated rows
    C = G[np.ix_(O, X)]; DX = G[np.ix_(X, X)]
    best2 = 0
    for x0 in np.linspace(best1 + 0.05, 2.5, 80):
        l = best_lambda(lambda lam: np.linalg.eigvalsh(DX - lam*np.eye(len(X)) - qform(GO, C, lam, best1, x0))[0] > 0, best1)
        best2 = max(best2, l)
    out = dict(p=p, n_total=len(labs), lowrank_residual=err, Z_nonzero_eigs=zspec, core_a=float(a), core_norm=float(max(-ev[0] + 1, ev[-1] - 1)),
               true_lam_GO=float(np.linalg.eigvalsh(GO)[0]), bound_lam_GO=float(best1), true_lam_G=float(np.linalg.eigvalsh(G)[0]),
               bound_lam_G=float(best2))
    print(json.dumps(out), flush=True)
