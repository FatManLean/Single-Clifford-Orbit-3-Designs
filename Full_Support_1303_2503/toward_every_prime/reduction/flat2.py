"""Curvature condition through second moments with a polynomial preconditioner.
Kantorovich in the target norm |M y| with M = q(G)^{1/2}, G = J J^T, q a polynomial with q(x) >= 1/x on [a, oo):
  sigma_M = sigma_min(M J) >= 1 if spec(G) is in [a, oo)  (this is where the spectral input (A) enters),
  kappa_M <= || sum_{v,w} q(G)_{vw} H_v H_w ||^{1/2}  (operator Cauchy-Schwarz),  eta unchanged.
Condition: R = eta * kappa_M / sigma_M <= 1/2.   q = 1/x exactly is the affine-invariant case (best possible).
q of degree 2k: Hermite majorants of 1/x touching at a and at k nodes (any nodes valid; optimized here).
Also the isotropic row weighted by beta."""
import os, sys, json, numpy as np
from scipy.optimize import minimize
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import reduction2 as R2
def analyze(p, beta=1.0, a_scale=None):
    d = np.load(f'hd_{p}.npz'); Hh = d['Hh'].astype(np.float64); Jh = d['Jh']; F = d['F']; iso = int(d['iso'])
    wv = np.ones(len(F)); wv[iso] = beta
    Jw = wv[:, None]*Jh; Fw = wv*F; Hw = wv[:, None, None]*Hh
    G = Jw @ Jw.T; lam, Q = np.linalg.eigh(G); eta = np.linalg.norm(Jw.T @ np.linalg.solve(G, Fw))
    L = np.einsum('vi,vab->iab', Q, Hw); L2 = np.einsum('iab,ibc->iac', L, L)        # L_i^2, L_i = sum_v Q[v,i] H_v
    top = lambda c: np.linalg.eigvalsh(np.einsum('i,iab->ab', c, L2))[-1]
    a = lam[0] if a_scale is None else a_scale*36
    res = dict(p=p, beta=beta, sigma=round(np.sqrt(lam[0]), 4), sqrtp_eta=round(np.sqrt(p)*eta, 4), a=round(a, 3))
    res['flat'] = round(eta*np.sqrt(top(np.ones(len(lam))))/np.sqrt(lam[0]), 4)         # q = 1/lambda_min (constant)
    res['affine'] = round(eta*np.sqrt(top(1/lam)), 4)                                      # q = 1/x
    for k in (1, 2):
        def R(z):
            nodes = a + np.exp(z)
            coef = R2.hermite(0.0, a, nodes, 1.0)                                          # powers of (x - 1)
            qv = sum(cf*(lam - 1.0)**m for m, cf in enumerate(coef))
            if np.any(qv < 1/lam - 1e-12): return 10.0
            return eta*np.sqrt(top(qv))
        best = 10; rng = np.random.default_rng(0)
        for t in range(6):
            z0 = np.sort(rng.uniform(np.log(0.05*a), np.log(3*a), k))
            r = minimize(R, z0, method='Nelder-Mead', options=dict(maxiter=200, xatol=1e-3, fatol=1e-5)); best = min(best, r.fun)
        res[f'poly_deg{2*k}'] = round(best, 4)
    return res
if __name__ == '__main__':
    for arg in sys.argv[1:]:
        p = int(arg)
        for beta in (1.0, 0.5):
            print(json.dumps(analyze(p, beta)), flush=True)
            print(json.dumps(analyze(p, beta, a_scale=0.22)), flush=True)
