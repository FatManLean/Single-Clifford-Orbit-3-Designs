"""Search half of a faster certificate engine: Newton from the quartic phase with full support,
using an exact adjoint formula for the Jacobian (FFT based, no finite differences).
F_v(x) = p R_v(x) - 3p/(p+2)|x|^6,  R_v(x) = (1/p) sum_u F(u)F(su)F(tu),  F(u) = <x|W_u|x>.
dR_s = sum_u dF(u) M_s(u),  M_s(u) = (1/p)[F(su)F(tu) + F(u/s)F(tu/s) + F(u/t)F(su/t)],
and sum_u M(u) dF(u) = <dx|A x> + <x|A|dx> with A = sum_u M(u) W_u."""
import sys, time, json, numpy as np
from rank_probe import reps
def setup(p):
    w = np.exp(2j*np.pi*np.arange(p)/p); h2 = (p+1)//2
    A, B = np.meshgrid(np.arange(p), np.arange(p), indexing='ij')
    ph = w[(A*B*h2) % p]                     # omega^{ab/2}
    return w, h2, A, B, ph
def Ftable(x, p, ph):
    a = np.arange(p)[:, None]; xs = np.arange(p)[None, :]
    V = np.conj(x[(xs + a) % p]) * x[xs]      # V[a, x] = conj x(x+a) x(x)
    return p*np.fft.ifft(V, axis=1) * ph      # sum_x V[a,x] omega^{bx}, times omega^{ab/2}
def evaluate(x, p, S, ctx, jac=True):
    w, h2, A, B, ph = ctx; Ft = Ftable(x, p, ph); n = len(S)
    Fv = np.empty(n); G = np.empty((n, 2*p)) if jac else None
    nx6 = np.linalg.norm(x)**6; xs = np.arange(p)
    for r, s in enumerate(S):
        t = (-1 - s) % p; si, ti = pow(s, -1, p), pow(t, -1, p)
        Fs, Ft_ = Ft[(s*A) % p, (s*B) % p], Ft[(t*A) % p, (t*B) % p]
        Fv[r] = (Ft*Fs*Ft_).sum().real - 3*p/(p+2)*nx6
        if not jac: continue
        M = Fs*Ft_ + Ft[(si*A) % p, (si*B) % p]*Ft[(t*si*A) % p, (t*si*B) % p] + Ft[(ti*A) % p, (ti*B) % p]*Ft[(s*ti*A) % p, (s*ti*B) % p]
        # (A x)(y) = sum_a x(y-a) sum_b M(a,b) omega^{b(y-a) + ab/2}
        Mh = p*np.fft.ifft(M*ph, axis=1)      # Mh[a, c] = sum_b M(a,b) omega^{ab/2} omega^{bc}
        y = xs[None, :]; a = np.arange(p)[:, None]
        Ax = (x[(y - a) % p] * Mh[a, (y - a) % p]).sum(axis=0)
        Bx = (np.conj(x[(y + a) % p]) * Mh[a, y]).sum(axis=0)   # dF_v = sum conj(dx) Ax + sum dx Bx
        G[r, :p] = (Ax + Bx).real - 6*3*p/(p+2)*np.linalg.norm(x)**4*x.real
        G[r, p:] = (Ax - Bx).imag - 6*3*p/(p+2)*np.linalg.norm(x)**4*x.imag
    return Fv, G
def horiz(x, p):
    X = np.c_[np.r_[x.real, x.imag], np.r_[-x.imag, x.real]]
    Q, _ = np.linalg.qr(np.c_[X, np.eye(2*p)]); return Q[:, 2:2*p]
def newton(p, c=1, tol=1e-12, maxit=8, log=print):
    S = reps(p); ctx = setup(p); j = np.arange(p)
    x = p**-0.5*np.exp(-2j*np.pi*(c*j**4 % p)/p); hist = []
    for k in range(maxit + 1):
        t = time.time(); Fv, G = evaluate(x, p, S, ctx); te = time.time() - t
        r = np.linalg.norm(Fv); hist.append(r); log(f'  p={p} c={c} it={k} |F|={r:.3e} (eval {te:.1f}s)')
        if r < tol: break
        H = horiz(x, p); Jh = G @ H; d = H @ np.linalg.lstsq(Jh, -Fv, rcond=None)[0]
        x = x + d[:p] + 1j*d[p:]
    sv = np.linalg.svd(Jh, compute_uv=False)
    return x, hist, sv
if __name__ == '__main__':
    p = int(sys.argv[1]); c = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    t = time.time(); x, hist, sv = newton(p, c)
    print(json.dumps(dict(p=p, c=c, residuals=hist, sigma_min=float(sv[-1]), sigma_max=float(sv[0]), seconds=round(time.time()-t, 1))))
