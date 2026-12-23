"""Exact (floating) single-orbit solution near the quartic phase by min-norm Newton, and the shape of the correction
Delta(x) = z*(x)/w(x) - 1: symmetry, dependence on x^4, multiplicative-Fourier concentration, size scaling."""
import sys, json, numpy as np
from common import *
from fastnewton3 import setup, evaluate
def horiz(x, p):
    X = np.c_[np.r_[x.real, x.imag], np.r_[-x.imag, x.real]]
    Q, _ = np.linalg.qr(np.c_[X, np.eye(2*p)]); return Q[:, 2:2*p]
for p in map(int, sys.argv[1:]):
    S = reps(p); ctx = setup(p); j = np.arange(p)
    w = np.exp(-2j*np.pi*(j**4 % p)/p)/np.sqrt(p); x = w.copy(); hist = []
    for it in range(12):
        F, G = evaluate(x, p, S, ctx, jac=True); hist.append(np.linalg.norm(F))
        if hist[-1] < 1e-13: break
        H = horiz(x, p); d = H @ (np.linalg.pinv(G @ H) @ -F); x = x + d[:p] + 1j*d[p:]; x /= np.linalg.norm(x)
    # fix global phase to match w at the largest overlap
    ph = np.vdot(w, x); x = x*np.conj(ph)/abs(ph)
    D = x/w - 1
    g0, E, L = logs(p)
    fourth = [(t**4) % p for t in range(p)]
    # symmetry: D constant on fibers of x -> x^4 ?
    spread = 0
    for v in set(fourth[1:]):
        idx = [t for t in range(1, p) if fourth[t] == v]; spread = max(spread, np.ptp(D[idx].real) + np.ptp(D[idx].imag))
    # multiplicative Fourier of D on F*
    Dl = D[E]; Dh = np.fft.fft(Dl)/np.sqrt(p-1); pw = np.abs(Dh)**2; pw /= pw.sum()
    top = np.sort(pw)[::-1]
    # additive Fourier of D
    Da = np.fft.fft(D)/np.sqrt(p); pa = np.abs(Da)**2; pa /= pa.sum()
    print(json.dumps(dict(p=p, mod24=p % 24, newton=[float(f'{h:.2e}') for h in hist], sqrtp_normDelta=float(np.linalg.norm(D)/np.sqrt(p)*np.sqrt(p)),
        D0=complex(D[0]).__repr__(), max_abs_D=float(np.abs(D[1:]).max()), mean_abs_D=float(np.abs(D[1:]).mean()), x4_fiber_spread=float(spread),
        mult_top5_frac=[round(float(v), 3) for v in top[:5]], mult_frac_top10pct=float(top[:max(1, (p-1)//10)].sum()),
        add_top5_frac=[round(float(v), 3) for v in np.sort(pa)[::-1][:5]])), flush=True)
    np.save(f'zstar_{p}.npy', x)
