"""Faster evaluate(): same F_v and Jacobian as fastnewton.evaluate, using Ax = conj(Bx)
(so only Bx is computed) and row/column permutation gathers instead of 2-D index arrays."""
import numpy as np
def setup(p):
    k = np.arange(p); w = np.exp(2j*np.pi*k/p); h2 = (p+1)//2
    ph = w[(np.outer(k, k) * h2) % p]
    return dict(p=p, k=k, w=w, ph=ph, shift=(k[None, :] + k[:, None]) % p)
def Ftable(x, c):
    V = np.conj(x[c['shift']]) * x[None, :]          # V[a, x] = conj x(x+a) x(x)
    return c['p']*np.fft.ifft(V, axis=1) * c['ph']
def evaluate(x, p, S, c, jac=True):
    k = c['k']; Ft = Ftable(x, c); n = len(S)
    def g(m):
        pm = (m*k) % p; return Ft[pm][:, pm]
    Fv = np.empty(n); G = np.empty((n, 2*p)) if jac else None
    n2 = np.linalg.norm(x)**2; nx6 = n2**3
    Xs = np.conj(x[c['shift']])                       # Xs[a, y] = conj x(y+a)
    for r, s in enumerate(S):
        t = (-1 - s) % p; Fs, Ftt = g(s), g(t)
        Fv[r] = (Ft*Fs*Ftt).sum().real - 3*p/(p+2)*nx6
        if not jac: continue
        si, ti = pow(s, -1, p), pow(t, -1, p)
        M = Fs*Ftt + g(si)*g(t*si % p) + g(ti)*g(s*ti % p)
        Mh = p*np.fft.ifft(M*c['ph'], axis=1)         # Mh[a, y] = sum_b M(a,b) w^{ab/2} w^{by}
        Bx = (Xs*Mh).sum(axis=0)
        nt = 18*p/(p+2)*n2**2
        G[r, :p] = 2*Bx.real - nt*x.real
        G[r, p:] = -2*Bx.imag - nt*x.imag
    return Fv, G
def horiz(x, p):
    X = np.c_[np.r_[x.real, x.imag], np.r_[-x.imag, x.real]]
    Q, _ = np.linalg.qr(np.c_[X, np.eye(2*p)]); return Q[:, 2:2*p]
def newton(p, c=1, tol=5e-14, maxit=14, log=print):
    """Newton from the quartic phase; once the residual is below 1e-3, keep that Jacobian (chord steps,
    which need only F); recompute the Jacobian if a chord step fails to reduce the residual 30-fold."""
    from rank_probe import reps
    from fastnewton3 import setup as setup3, evaluate as evaluate
    S = reps(p); ctx = setup3(p); j = np.arange(p)
    ctx32 = dict(ctx); ctx32['ph'] = ctx['ph'].astype(np.complex64)       # Jacobians in single precision:
    x = p**-0.5*np.exp(-2j*np.pi*(c*j**4 % p)/p); hist = []; G = None; fixed = None   # chord steps use double F
    for k in range(maxit + 1):
        if fixed is None and k == 0:                                 # first Jacobian in single precision
            Fv, G = evaluate(x.astype(np.complex64), p, S, ctx32, jac=True)
            Fv = Fv.astype(float); G = G.astype(float)
        elif fixed is None:                                          # the Jacobian kept for chord steps: double
            Fv, G = evaluate(x, p, S, ctx, jac=True)
        else:
            Fv, _ = evaluate(x, p, S, ctx, jac=False)
        r = np.linalg.norm(Fv); hist.append(r); log(f'  p={p} c={c} it={k} |F|={r:.3e} {"chord" if fixed else "newton"}')
        if r < tol: break
        if fixed is not None and r > hist[-2] / 30:
            if r < 1e-12: break                                  # floating-point floor reached
            _, G = evaluate(x, p, S, ctx, jac=True); fixed = None
        if fixed is None:
            H = horiz(x, p); Jh = G @ H; pinv = np.linalg.pinv(Jh)
            if r < 1e-2: fixed = (H, pinv)
        else:
            H, pinv = fixed
        d = H @ (pinv @ -Fv); x = x + d[:p] + 1j*d[p:]
    return x, hist, G
