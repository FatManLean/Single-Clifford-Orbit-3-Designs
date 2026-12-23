"""Fixed-moment curvature bound.  For K = sum_{v,w} q(G)_{vw} H_v H_w on the horizontal space (isotropic row weighted 1/2),
lambda_max(K) <= m + (tr (K - m)^4)^(1/4) with m = tr K / dim.  Reports eta*sqrt(lambda_max) and the moment bound
eta*sqrt(m + S4), for q = 1/x and for degree-6 Hermite majorants valid on [a, oo)."""
import sys, json, numpy as np
from scipy.optimize import minimize
import reduction2 as R2
def stats(Km, eta):
    ev = np.linalg.eigvalsh(Km); m = ev.mean(); s4 = (((ev - m)**4).sum())**0.25
    return dict(ratio=round(eta*np.sqrt(ev[-1]), 4), mom4=round(eta*np.sqrt(m + s4), 4), mean=round(eta*np.sqrt(m), 4), s4_over_m=round(s4/m, 3))
def run(path, a_list, beta=0.5, k=3):
    d = np.load(path); Hh = d['Hh'].astype(np.float64); Jh = d['Jh']; F = d['F']; iso = int(d['iso'])
    wv = np.ones(len(F)); wv[iso] = beta
    Jw = wv[:, None]*Jh; Fw = wv*F; Hw = wv[:, None, None]*Hh
    G = Jw @ Jw.T; lam, Q = np.linalg.eigh(G); eta = np.linalg.norm(Jw.T @ np.linalg.solve(G, Fw))
    L = np.einsum('vi,vab->iab', Q, Hw, optimize=True); L2 = np.einsum('iab,ibc->iac', L, L, optimize=True)
    K = lambda c: np.einsum('i,iab->ab', c, L2, optimize=True)
    out = dict(file=path.split('/')[-1], n=len(F), lam_min_over36=round(lam[0]/36, 4), sqrtp_eta=round(np.sqrt((Hh.shape[1] + 2)/2)*eta, 4),
               F_spread=float(np.ptp(F)/np.abs(F).mean()), affine=stats(K(1/lam), eta))
    for a_s in a_list:
        a = 36*a_s
        if a > lam[0]: continue
        def qv_of(z):
            coef = R2.hermite(0.0, a, a + np.exp(z), 1.0); return sum(cf*(lam - 1.0)**m for m, cf in enumerate(coef))
        def R(z):
            qv = qv_of(z)
            if np.any(qv < 1/lam - 1e-12): return 10.0
            st = stats(K(qv), eta); return st['mom4']
        best, bz = 10, None; rng = np.random.default_rng(0)
        for t in range(4):
            z0 = np.sort(rng.uniform(np.log(0.05*a), np.log(3*a), k))
            r = minimize(R, z0, method='Nelder-Mead', options=dict(maxiter=200, xatol=1e-3, fatol=1e-5))
            if r.fun < best: best, bz = r.fun, r.x
        out[f'a{a_s}'] = stats(K(qv_of(bz)), eta)
    return out
if __name__ == '__main__':
    a_list = [0.22, 0.10, 0.05]
    for arg in sys.argv[1:]:
        if arg.startswith('a='): a_list = [float(x) for x in arg[2:].split(',')]; continue
        print(json.dumps(run(arg, a_list)), flush=True)
