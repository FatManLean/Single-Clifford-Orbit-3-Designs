"""Part II Gram identity: Gbar = L L^T, L = [D/sqrt p, b/(p sqrt(p-1))], D_v(z) = M_v(z) - (p-3+a_v)/(p-1),
M_v(z) = #{t : 1 + (t^3 - U t)/V = z}, U = v.v/2, V = v1 v2 v3, b_v = 2 - p a_v (a_v = 1 on the repeated row).
For p = 7, 19 (mod 24) every G_c = J_c J_c^T / 36 equals Gbar.  Compare the bulk with the prediction
1 +- sqrt(5)/3 (identity plus a compressed reflection at density 1/6)."""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.path.insert(0, os.path.dirname(HERE))
import numpy as np
from representatives import reps
def gbar(p):
    S = reps(p); n = len(S); t = np.arange(p, dtype=np.int64); Lm = np.zeros((n, p))
    for r, s in enumerate(S):
        v = (1, s, (-1 - s) % p); U = (v[0]**2 + v[1]**2 + v[2]**2) * pow(2, -1, p) % p; V = v[0]*v[1]*v[2] % p
        a = 1 if len(set(v)) < 3 else 0
        z = (1 + (t**3 % p - U*t) % p * pow(V, -1, p)) % p
        M = np.bincount(z, minlength=p).astype(float)
        Lm[r, 1:] = (M[1:] - (p - 3 + a)/(p - 1))/np.sqrt(p); Lm[r, 0] = (2 - p*a)/(p*np.sqrt(p - 1))
    return Lm @ Lm.T
if __name__ == '__main__':
    edge = 1 - 5**.5/3
    a, b = 1/6, 1/2                       # Wachter law: projection of rank 1/6 compressed by one of rank 1/2, doubled
    lm, lp = (np.sqrt(a*(1-b)) - np.sqrt(b*(1-a)))**2, (np.sqrt(a*(1-b)) + np.sqrt(b*(1-a)))**2
    x = np.linspace(lm, lp, 400001)[1:-1]; f = np.sqrt((x - lm)*(lp - x))/(x*(1 - x)); cdf = np.cumsum(f); cdf /= cdf[-1]
    qs = np.array([.01, .05, .25, .5, .75, .95, .99]); print('quantiles', qs.tolist(), 'predicted', np.round(2*np.interp(qs, cdf, x), 3).tolist())
    for p in map(int, sys.argv[1:]):
        assert p % 3 == 1 and all(p % k for k in range(2, int(p**.5) + 1)), 'p must be a prime = 1 (mod 3)'
        ev = np.linalg.eigvalsh(gbar(p)); bulk = ev[:-1]
        print(f'p={p} mod24={p%24} n={len(ev)}: lambda_min {ev[0]:.4f} (prediction {edge:.4f}), bulk max {bulk[-1]:.4f} '
              f'(prediction {1+5**.5/3:.4f}), mean {bulk.mean():.4f}, top {ev[-1]:.3f}; sigma_min(J) = {6*ev[0]**.5:.3f}; quantiles {np.round(np.quantile(bulk, qs), 3).tolist()}', flush=True)
