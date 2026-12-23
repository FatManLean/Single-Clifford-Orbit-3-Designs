"""(1) Gram model (2/p) W W^T on non-isotropic labels splits as C1 + E K0 with C1 ~ I and K0 a multiplicative convolution
with unimodular multiplier.  (2) Singular values of the compression K0[S,S] versus the truncated-Haar prediction.
(3) The kernel kappa(r) of K0: magnitude profile."""
import sys, json, numpy as np
from common import *
for p in map(int, sys.argv[1:]):
    g0, E, L = logs(p); m1 = p-1; gy = gfun(p); lab = [d for d in labels(p) if d['T'] is not None]
    T = np.array([d['T'] for d in lab]); lt = L[T]; n = len(T)
    # kappa(r) on F*, in log coords: kappa[j] = (1/p) sum_sigma chi2(sigma) g(sigma) g(sigma * g0^j)
    gl = gy[E]; c2 = np.where(np.arange(m1) % 2 == 0, 1.0, -1.0)
    F1 = np.fft.fft(c2*gl); F2 = np.fft.fft(gl)
    kappa = np.real(np.fft.ifft(np.conj(F1)*F2))/p          # kappa[j] = (1/p) sum_i c2[i] gl[i] gl[i+j]
    auto = np.real(np.fft.ifft(np.conj(F2)*F2))/p
    mult = np.conj(F1)*F2/p                                  # multiplier of K0 in this convention
    D = (lt[:, None] - lt[None, :]) % m1                     # T/T' -> index lt - lt'
    C1 = auto[D]; K0 = kappa[D]; Ediag = np.array([1.0 if (l % 2 == 0) else -1.0 for l in lt])
    W = gy[(np.array(sorted(set((np.arange(1, p)**2 % p).tolist())))[None, :]*np.array([pow(int(t), -1, p) for t in T])[:, None]) % p]
    Gm = 2/p*W @ W.T
    err = np.abs(Gm - (C1 + Ediag[:, None]*K0)).max()
    sv = np.linalg.svd(K0, compute_uv=False); lamG = np.linalg.eigvalsh(Gm)
    mu = n/m1
    print(json.dumps(dict(p=p, mod24=p % 24, n=n, model_err=float(err), C1_offdiag=float(np.abs(C1 - np.diag(np.diag(C1))).max()),
        mult_abs_range=[float(np.abs(mult).min()), float(np.abs(mult).max())], K0SS_norm=float(sv[0]), K0SS_sv2=float(sv[1]),
        K0SS_min_sv=float(sv[-1]), haar_pred_norm=float(2*np.sqrt(mu*(1-mu))), lamG_min=float(lamG[0]),
        kappa_max_sqrtp=float(np.abs(kappa[1:]).max()*np.sqrt(p)), kappa0=float(kappa[0]))), flush=True)
