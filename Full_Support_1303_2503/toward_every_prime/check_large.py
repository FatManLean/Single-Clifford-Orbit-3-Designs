"""Floating-point check (not a proof) at a prime p = 1 (mod 3), for each quartic class c:
 sigma_min of J_c (closed form), eta = |J^+ F(w_c)|, then the chord iteration x <- x - J0^+ F(x) with J0 = J_c fixed,
 horizontal at w_c (exact Newton step at w_c, then fixed-Jacobian corrections).  Curvature: K_N = 2|F(x1)|/|z0|^2 along the
 Newton step, and K_0 = |F(w+hz) + F(w-hz) - 2F(w)|/h^2 along the horizontal part of coordinate 0."""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.path.insert(0, os.path.dirname(HERE))
import time, json, numpy as np
from closedJ import Bclosed, J0, quartic_classes as classes
from fastF import Evaluator
def run(p, cs=None, tol=1e-13, maxit=12, log=print):
    t0 = time.time(); Bc = Bclosed(p); S = Bc[0]; n = len(S); ev = Evaluator(p); j = np.arange(p, dtype=np.int64)
    delta = 4*(p - 1)/(p*(p + 2)); out = []
    for c in (cs or classes(p)):
        J = J0(p, c, Bc); G = J @ J.T; lam = np.linalg.eigvalsh(G); smin = lam[0]**.5
        Gi = np.linalg.inv(G)
        w = np.exp(-2j*np.pi*(c*((j*j % p)*(j*j % p) % p) % p)/p)/p**.5
        def step(F):
            coef = -J.T @ (Gi @ F); gam = np.zeros(p, complex); gam[1:] = coef[:p-1] + 1j*coef[p-1:]
            return w * (p*np.fft.ifft(gam)), np.linalg.norm(coef)
        F = ev(w); res = [np.linalg.norm(F)]; log(f'  p={p} c={c}: sigma_min {smin:.4f}, |F(w)| {res[0]:.3e} (expect {delta*n**.5:.3e}, max dev {np.abs(F - delta).max():.1e})')
        z0, eta = step(F); x = w + z0; steps = [eta]
        for it in range(maxit):
            t = time.time(); F = ev(x); res.append(np.linalg.norm(F))
            log(f'  p={p} c={c} it={it+1}: |F| {res[-1]:.3e}  ratio {res[-1]/res[-2]:.2e}  ({time.time()-t:.0f}s)')
            if it == 0: KN = 2*res[-1]/eta**2
            if res[-1] < tol or (it > 2 and res[-1] > 0.3*res[-2]): break
            dz, nd = step(F); x = x + dz; steps.append(nd)
        z = np.zeros(p, complex); z[0] = 1; z = z - w*np.conj(w[0]); z /= np.linalg.norm(z); h = 1e-3
        K0 = np.linalg.norm(ev(w + h*z) + ev(w - h*z) - 2*delta)/h**2
        K = max(KN, K0)
        r = dict(p=p, p_mod_24=p % 24, n=n, c=c, sigma_min=float(smin), lambda_min_G_over_36=float(lam[0]/36), eta_sqrtp=float(eta*p**.5),
                 K_newton_dir=float(KN), K_coord0=float(K0), kantorovich_h=float(K*eta/smin), residuals=[float(v) for v in res],
                 dist_sqrtp=float(np.linalg.norm(x - w)*p**.5), seconds=round(time.time() - t0))
        log(json.dumps(r)); out.append(r)
    return out
if __name__ == '__main__':
    # usage: python3 -B check_large.py 9973 [more primes]; appends one JSON line per (p, c) to large_prime_checks.jsonl
    for p in map(int, sys.argv[1:]):
        assert p % 3 == 1 and all(p % k for k in range(2, int(p**.5) + 1))
        for r in run(p, log=lambda m: print(m, flush=True)):
            open(os.path.join(HERE, 'large_prime_checks.jsonl'), 'a').write(json.dumps(r) + '\n')
