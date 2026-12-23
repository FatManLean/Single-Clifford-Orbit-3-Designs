"""Universal-proof assessment: Newton-Kantorovich quantities at the quartic phases w_c, all classes of c.
For each c: sigma_min, sigma_max of the horizontal Jacobian, eta = |J^+ F(w_c)|, Newton residuals,
an empirical Lipschitz constant K of the Jacobian along the Newton path, and h = K eta / sigma_min."""
import sys, json, time, numpy as np
from fastnewton import setup, evaluate, horiz
from rank_probe import reps
def quartic_classes(p):
    Hs = {pow(x, 4, p) for x in range(1, p)}; Hs |= {(-h) % p for h in Hs}
    left, reps_ = set(range(1, p)), []
    while left:
        c = min(left); reps_.append(c); left -= {c*h % p for h in Hs}
    return reps_
def run(p, c, maxit=6):
    S = reps(p); ctx = setup(p); j = np.arange(p)
    x0 = p**-0.5*np.exp(-2j*np.pi*(c*j**4 % p)/p); x = x0.copy()
    F0, G0 = evaluate(x0, p, S, ctx); H0 = horiz(x0, p); J0 = G0 @ H0
    sv = np.linalg.svd(J0, compute_uv=False); eta = np.linalg.norm(np.linalg.lstsq(J0, -F0, rcond=None)[0])
    res = [float(np.linalg.norm(F0))]; K = 0.0; Fx, Gx = F0, G0
    for k in range(maxit):
        Hx = horiz(x, p); d = Hx @ np.linalg.lstsq(Gx @ Hx, -Fx, rcond=None)[0]; x = x + d[:p] + 1j*d[p:]
        Fx, Gx = evaluate(x, p, S, ctx); res.append(float(np.linalg.norm(Fx)))
        if k < 2: K = max(K, np.linalg.norm((Gx - G0) @ H0, 2) / np.linalg.norm(x - x0))
        if res[-1] < 1e-12: break
    return dict(p=p, c=c, p_mod_24=p % 24, sigma_min=float(sv[-1]), sigma_max=float(sv[0]), eta_sqrtp=float(eta*np.sqrt(p)),
                K_over_sqrtp=float(K/np.sqrt(p)), h=float(K*eta/sv[-1]), newton=res, steps=len(res)-1,
                dist_sqrtp=float(np.linalg.norm(x - x0)*np.sqrt(p)))
if __name__ == '__main__':
    for p in map(int, sys.argv[1:]):
        for c in quartic_classes(p):
            t = time.time(); r = run(p, c); r['seconds'] = round(time.time()-t, 1); print(json.dumps(r), flush=True)
