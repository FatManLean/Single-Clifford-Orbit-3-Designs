"""Structure of the bottom eigenvector of the core matrix A = I + E K_S (ordinary labels):
participation ratio (n * sum u^4; 3 for a random Gaussian vector), its correlation with simple label functions, its weight on the
squares/non-squares, and the bottom spacings scaled by n^(2/3) (Tracy-Widom-like if generic)."""
import sys, json, numpy as np

from common import *
for p in map(int, sys.argv[1:]):
    g0, E, L = logs(p); m1 = p - 1; gy = gfun(p)
    lab = [d for d in labels(p) if d['T'] is not None and not d['rep']]
    T = np.array([d['T'] for d in lab]); lt = L[T]; n = len(T)
    gl = gy[E]; c2 = np.where(np.arange(m1) % 2 == 0, 1.0, -1.0)
    kappa = np.real(np.fft.ifft(np.conj(np.fft.fft(c2*gl))*np.fft.fft(gl)))/p
    D = (lt[:, None] - lt[None, :]) % m1; e = np.where(lt % 2 == 0, 1.0, -1.0)
    A = np.eye(n) + e[:, None]*kappa[D]; A = (A + A.T)/2
    lam, U = np.linalg.eigh(A); u = U[:, 0]
    feats = {'chi2(T)': e, 'chi3 real': np.cos(2*np.pi*(lt % 3)/3), 'chi3 imag': np.sin(2*np.pi*(lt % 3)/3),
             'chi6 real': np.cos(2*np.pi*(lt % 6)/6), 'g(1/T)': gy[np.array([pow(int(t), -1, p) for t in T])].astype(float),
             'chi2(4T-27)': np.array([chi2(4*int(t) - 27, p) for t in T], float), 'log T / p': lt/m1}
    corr = {k: round(float(abs(u @ (f - f.mean()))/np.linalg.norm(f - f.mean())), 3) for k, f in feats.items()}
    print(json.dumps(dict(p=p, n=n, lam=[round(x, 4) for x in lam[:5]], spacing_n23=[round(float(x), 3) for x in np.diff(lam[:5])*n**(2/3)],
                          participation=round(float(n*(u**4).sum()), 2), weight_on_squares=round(float((u[e > 0]**2).sum()), 3),
                          frac_square_labels=round(float((e > 0).mean()), 3), corr_with=corr, noise_level=round(1/np.sqrt(n), 3))), flush=True)
