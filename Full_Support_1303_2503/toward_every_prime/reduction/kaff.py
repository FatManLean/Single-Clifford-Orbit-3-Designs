"""Worst-case affine-invariant curvature at the base point: kappa_aff = sup over unit horizontal z of
|| G^{-1/2} D^2F[z,z] ||, G = WJJ^T W (isotropic row weighted 1/2), by power iteration from several starts, from a Hessian
dump.  The affine-invariant Kantorovich condition is eta * kappa_aff <= 1/2 (eta = |J^+ F|, unchanged by W).
Also the plain ratio kappa * eta / sigma_min with kappa = sup |D^2F[z,z]| (same iteration with G = I)."""
import sys, json, numpy as np
def sup_quad(Hs, P, starts=8, iters=300, seed=0):
    # maximize |P^{1/2} (z^T H_v z)_v| over unit z;  P = weight matrix on R^n (PSD)
    rng = np.random.default_rng(seed); best = 0; d = Hs.shape[1]
    for s in range(starts):
        z = rng.normal(size=d); z /= np.linalg.norm(z)
        for it in range(iters):
            Hz = np.einsum('vab,b->va', Hs, z, optimize=True); q = Hz @ z; g = (P @ q) @ Hz
            z2 = g/np.linalg.norm(g)
            if np.linalg.norm(z2 - z) < 1e-9: z = z2; break
            z = z2
        Hz = np.einsum('vab,b->va', Hs, z, optimize=True); q = Hz @ z
        best = max(best, float(np.sqrt(q @ P @ q)))
    return best
for path in (sys.argv[1:] if __name__ == "__main__" else []):
    d = np.load(path); Hh = d['Hh'].astype(np.float64); Jh = d['Jh']; F = d['F']; iso = int(d['iso']); n = len(F); p = (Hh.shape[1] + 2)//2
    wv = np.ones(n); wv[iso] = 0.5; Hw = wv[:, None, None]*Hh; Jw = wv[:, None]*Jh
    G = Jw @ Jw.T; lam = np.linalg.eigvalsh(G); eta = np.linalg.norm(Jw.T @ np.linalg.solve(G, wv*F))
    ka = sup_quad(Hw, np.linalg.inv(G)); k0 = sup_quad(Hh, np.eye(n)); kw = sup_quad(Hw, np.eye(n))
    print(json.dumps(dict(file=path.split('/')[-1], p=p, mod120=p % 120, lam_min_w=round(lam[0]/36, 4), sqrtp_eta=round(float(np.sqrt(p)*eta), 4),
                          kappa=round(k0, 2), kappa_w=round(kw, 2), plain_ratio_w=round(kw*eta/np.sqrt(lam[0]), 4), kappa_aff_w=round(ka, 4),
                          aff_ratio=round(ka*eta, 4))), flush=True)
