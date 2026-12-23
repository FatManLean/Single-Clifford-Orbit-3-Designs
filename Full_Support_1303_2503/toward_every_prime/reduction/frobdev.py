"""Is the curvature operator K_q determined by fixed moments?  Frobenius deviation ||K - mI||_F / m, m = tr K / dim."""
import sys, json, numpy as np
from scipy.optimize import minimize
import reduction2 as R2
def run(p, beta=0.5, a_s=0.22, k=3):
    d = np.load(f'hd_{p}.npz'); Hh = d['Hh'].astype(np.float64); Jh = d['Jh']; F = d['F']; iso = int(d['iso'])
    wv = np.ones(len(F)); wv[iso] = beta
    Jw = wv[:, None]*Jh; Fw = wv*F; Hw = wv[:, None, None]*Hh
    G = Jw @ Jw.T; lam, Q = np.linalg.eigh(G); eta = np.linalg.norm(Jw.T @ np.linalg.solve(G, Fw))
    L = np.einsum('vi,vab->iab', Q, Hw, optimize=True); L2 = np.einsum('iab,ibc->iac', L, L, optimize=True)
    K = lambda c: np.einsum('i,iab->ab', c, L2, optimize=True)
    out = dict(p=p, dim=Hh.shape[1])
    a = 36*a_s
    def qv_of(z):
        coef = R2.hermite(0.0, a, a + np.exp(z), 1.0); return sum(cf*(lam - 1.0)**m for m, cf in enumerate(coef))
    def R(z):
        qv = qv_of(z)
        if np.any(qv < 1/lam - 1e-12): return 10.0
        return eta*np.sqrt(np.linalg.eigvalsh(K(qv))[-1])
    best, bz = 10, None; rng = np.random.default_rng(0)
    for t in range(4):
        z0 = np.sort(rng.uniform(np.log(0.05*a), np.log(3*a), k))
        r = minimize(R, z0, method='Nelder-Mead', options=dict(maxiter=250, xatol=1e-3, fatol=1e-5))
        if r.fun < best: best, bz = r.fun, r.x
    for name, c in (('affine', 1/lam), (f'deg{2*k}', qv_of(bz))):
        Km = K(c); ev = np.linalg.eigvalsh(Km); m = ev.mean(); dev = ev - m
        out[name] = dict(ratio=round(eta*np.sqrt(ev[-1]), 4), mean_ratio=round(eta*np.sqrt(m), 4), top_over_mean=round(ev[-1]/m, 3),
                         frob_over_mean=round(np.sqrt((dev**2).sum())/m, 3), rms_over_mean=round(np.sqrt((dev**2).mean())/m, 4),
                         m4=round(((dev/m)**4).sum()**0.25, 3), m6=round(((dev/m)**6).sum()**(1/6), 3), m8=round(((dev/m)**8).sum()**(1/8), 3))
    return out
if __name__ == '__main__':
    for arg in sys.argv[1:]: print(json.dumps(run(int(arg))), flush=True)
