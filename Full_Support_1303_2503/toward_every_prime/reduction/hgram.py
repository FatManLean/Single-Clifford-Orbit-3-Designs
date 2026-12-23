"""Structure of the Hessian Gram matrix T_{vw} = tr(H_v H_w) (horizontal space) against the Jacobian Gram G = JJ^T:
least-squares fit T ~ c0 I + c1 G + c2 G^2 + c3 11^T on the ordinary rows, relative residual."""
import sys, json, numpy as np
for path in sys.argv[1:]:
    d = np.load(path); Hh = d['Hh'].astype(np.float64); Jh = d['Jh']; iso = int(d['iso']); rep = int(d['rep'])
    n, dim = Hh.shape[0], Hh.shape[1]; p = (dim + 2)//2
    T = np.einsum('vab,wab->vw', Hh, Hh, optimize=True)
    G = Jh @ Jh.T
    o = np.array([v not in (iso, rep) for v in range(n)])
    To, Go = T[np.ix_(o, o)], G[np.ix_(o, o)]
    basis = {'I': np.eye(o.sum()), 'G': Go, 'G2': Go @ Go, '11': np.ones_like(Go)}
    X = np.c_[[b.ravel() for b in basis.values()]].T; c, *_ = np.linalg.lstsq(X, To.ravel(), rcond=None)
    res = To.ravel() - X @ c
    offd = ~np.eye(o.sum(), dtype=bool)
    print(json.dumps(dict(file=path.split('/')[-1], p=p, diag_T_over_p=round(float(np.diag(To).mean()/p), 3), diag_G=round(float(np.diag(Go).mean()), 3),
        T_iso_over_p=round(T[iso, iso]/p, 3), T_rep_over_p=round(T[rep, rep]/p, 3), coef={k: round(float(v), 4) for k, v in zip(basis, c)},
        rel_resid=round(float(np.linalg.norm(res)/np.linalg.norm(To)), 4),
        offdiag_rms_over_diag=round(float(np.sqrt((To[offd]**2).mean())/np.diag(To).mean()), 4),
        corr_T_G_offdiag=round(float(np.corrcoef(To[offd], Go[offd])[0, 1]), 3))), flush=True)
