"""Second-moment ("flattening") curvature bounds at the quartic phase, and their Kantorovich ratios.
All horizontal Hessians H_v (by central differences of the Jacobian), the Jacobian J and F(w) at w = quartic phase:
  kappa_f   = ||sum_v H_v^2||^{1/2}           (>= worst-case curvature kappa, by operator Cauchy-Schwarz)
  omega_f   = ||sum_{v,w} (JJ^T)^{-1}_{vw} H_v H_w||^{1/2}   (>= affine-invariant curvature sup ||J^+ D^2F[z,z]||)
  eta = ||J^+ F(w)||,  sigma = sigma_min(J).
Kantorovich needs kappa*eta <= sigma/2 (Prop. 2) or, affine-invariant form, omega*eta <= 1/2.
Also with the isotropic row weighted by beta = 1/2 (same zeros, same Newton step)."""
import sys, json, time, numpy as np
from common import *
from fastnewton3 import setup, evaluate
for p in map(int, sys.argv[1:]):
    t0 = time.time(); S = reps(p); ctx = setup(p); n = len(S); j = np.arange(p); lab = labels(p)
    iso = [i for i, d in enumerate(lab) if d['U'] == 0][0]
    w = np.exp(-2j*np.pi*(j**4 % p)/p)/np.sqrt(p)
    Fw, J = evaluate(w, p, S, ctx, jac=True)
    a = np.r_[w.real, w.imag]; b = np.r_[-w.imag, w.real]; Q, _ = np.linalg.qr(np.c_[a, b, np.eye(2*p)]); B = Q[:, 2:2*p]
    Jh = J @ B; d = Jh.shape[1]
    h = 1e-5; H = np.zeros((n, 2*p, 2*p), np.float32)
    for k in range(2*p):
        e = np.zeros(2*p); e[k] = h; dz = e[:p] + 1j*e[p:]
        H[:, :, k] = (evaluate(w + dz, p, S, ctx, jac=True)[1] - evaluate(w - dz, p, S, ctx, jac=True)[1])/(2*h)
    Hh = np.einsum('ia,vab,bj->vij', B.T.astype(np.float32), (H + H.transpose(0, 2, 1))/2, B.astype(np.float32), optimize=True).astype(np.float64)
    del H
    G = Jh @ Jh.T; Gi = np.linalg.inv(G); sigma = np.sqrt(np.linalg.eigvalsh(G)[0])
    eta = np.linalg.norm(Jh.T @ (Gi @ Fw))
    out = dict(p=p, mod24=p % 24, n=n, sigma=round(sigma, 4), sqrtp_eta=round(np.sqrt(p)*eta, 4))
    for beta in (1.0, 0.5):
        wv = np.ones(n); wv[iso] = beta
        M = np.einsum('v,vij,vjk->ik', wv**2, Hh, Hh); evM = np.linalg.eigvalsh(M)
        Gw = (wv[:, None]*G*wv[None, :]); Gwi = np.linalg.inv(Gw); sig_w = np.sqrt(np.linalg.eigvalsh(Gw)[0])
        WH = np.einsum('v,vij->vij', wv, Hh)
        Mw = np.einsum('vw,vij,wjk->ik', Gwi, WH, WH); evMw = np.linalg.eigvalsh((Mw + Mw.T)/2)
        kf = np.sqrt(evM[-1]); of = np.sqrt(evMw[-1])
        out[f'beta{beta}'] = dict(kappa_f=round(kf, 2), kappa_f_over_sqrtp=round(kf/np.sqrt(p), 3), mean_over_p=round(evM.mean()/p, 3),
                                  sigma_w=round(sig_w, 4), ratio_flat=round(kf*eta/sig_w, 4), omega_f=round(of, 3), ratio_affine=round(of*eta, 4))
    out['seconds'] = round(time.time() - t0, 1)
    print(json.dumps(out), flush=True)
