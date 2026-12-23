"""How weak can the spectral input be?  For a = a_scale*36 (lambda_min(G/36) >= a_scale assumed), the best Hermite
majorant q of degree 2k (k = 2, 3) and the resulting Kantorovich ratio R (needs <= 1/2).  Also the flatness of
K = sum_{v,w} q(G)_{vw} H_v H_w: top eigenvalue over mean (1 means fixed moments determine its norm)."""
import os, sys, json, numpy as np
from scipy.optimize import minimize
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import reduction2 as R2
def run(p, beta=0.5):
    d = np.load(f'hd_{p}.npz'); Hh = d['Hh'].astype(np.float64); Jh = d['Jh']; F = d['F']; iso = int(d['iso'])
    wv = np.ones(len(F)); wv[iso] = beta
    Jw = wv[:, None]*Jh; Fw = wv*F; Hw = wv[:, None, None]*Hh
    G = Jw @ Jw.T; lam, Q = np.linalg.eigh(G); eta = np.linalg.norm(Jw.T @ np.linalg.solve(G, Fw))
    L = np.einsum('vi,vab->iab', Q, Hw); L2 = np.einsum('iab,ibc->iac', L, L)
    K = lambda c: np.einsum('i,iab->ab', c, L2)
    out = dict(p=p, beta=beta, lam_min_over36=round(lam[0]/36, 4), sqrtp_eta=round(np.sqrt(p)*eta, 4))
    ev = np.linalg.eigvalsh(K(1/lam)); out['affine'] = round(eta*np.sqrt(ev[-1]), 4); out['affine_top_over_mean'] = round(ev[-1]/ev.mean(), 3)
    for a_s in (0.22, 0.15, 0.10, 0.05):
        a = 36*a_s
        for k in (2, 3):
            def qv_of(z):
                coef = R2.hermite(0.0, a, a + np.exp(z), 1.0); return sum(cf*(lam - 1.0)**m for m, cf in enumerate(coef))
            def R(z):
                qv = qv_of(z)
                if np.any(qv < 1/lam - 1e-12): return 10.0
                return eta*np.sqrt(np.linalg.eigvalsh(K(qv))[-1])
            best, bz = 10, None; rng = np.random.default_rng(0)
            for t in range(6):
                z0 = np.sort(rng.uniform(np.log(0.05*a), np.log(3*a), k))
                r = minimize(R, z0, method='Nelder-Mead', options=dict(maxiter=250, xatol=1e-3, fatol=1e-5))
                if r.fun < best: best, bz = r.fun, r.x
            ev = np.linalg.eigvalsh(K(qv_of(bz)))
            out[f'a{a_s}_deg{2*k}'] = [round(best, 4), round(ev[-1]/ev.mean(), 3)]
    return out
if __name__ == '__main__':
    for arg in sys.argv[1:]: print(json.dumps(run(int(arg))), flush=True)
