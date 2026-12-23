"""evaluate() in multiplicative (log) coordinates: with a = g^i and b = a g^d, the map u -> s u is the
cyclic shift i -> i + log s at fixed d, so the per-class index gathers become contiguous rolls.
Same F_v and Jacobian as fastnewton2.evaluate."""
import numpy as np
def setup(p):
    k = np.arange(p); w = np.exp(2j*np.pi*k/p); h2 = (p+1)//2
    g = next(g for g in range(2, p) if all(pow(g, (p-1)//r, p) != 1 for r in range(2, p) if (p-1) % r == 0 and all(r % z for z in range(2, int(r**.5)+1))))
    E = np.array([pow(g, i, p) for i in range(p-1)]); L = np.zeros(p, int); L[E] = np.arange(p-1)
    i = np.arange(p-1)[None, :]; d = np.arange(p-1)[:, None]
    ai, bi = E[np.broadcast_to(i, (p-1, p-1))], E[(i + d) % (p-1)]          # H[d, i] = F[a, b]
    return dict(p=p, k=k, w=w, ph=w[(np.outer(k, k) * h2) % p], shift=(k[None, :] + k[:, None]) % p,
                E=E, L=L, flat=(ai * p + bi).ravel())
def Ftable(x, c):
    V = np.conj(x[c['shift']]) * x[None, :]
    return c['p']*np.fft.ifft(V, axis=1) * c['ph']
def evaluate(x, p, S, c, jac=True):
    Ft = Ftable(x, c); n = len(S); L = c['L']; E = c['E']
    H = Ft.ravel()[c['flat']].reshape(p-1, p-1)
    r0 = Ft[0, E]; c0 = Ft[E, 0]; f00 = Ft[0, 0]
    R = lambda A, m: np.roll(A, -m, axis=-1)                     # A[..., i + m]
    Fv = np.empty(n); G = np.empty((n, 2*p)) if jac else None
    n2 = np.linalg.norm(x)**2; nx6 = n2**3
    Xs = np.conj(x[c['shift']]) if jac else None
    for r, s in enumerate(S):
        t = (-1 - s) % p; sg, tg = int(L[s]), int(L[t])
        Hs, Ht = R(H, sg), R(H, tg)
        tot = f00**3 + (r0*R(r0, sg)*R(r0, tg)).sum() + (c0*R(c0, sg)*R(c0, tg)).sum() + np.vdot(np.conj(H*Hs), Ht)
        Fv[r] = tot.real - 3*p/(p+2)*nx6
        if not jac: continue
        MH = Hs*Ht + R(H, -sg)*R(H, tg - sg) + R(H, -tg)*R(H, sg - tg)
        M0 = lambda v: R(v, sg)*R(v, tg) + R(v, -sg)*R(v, tg - sg) + R(v, -tg)*R(v, sg - tg)
        M = np.empty(p*p, MH.dtype); M[c['flat']] = MH.ravel(); M = M.reshape(p, p)
        M[0, E] = M0(r0); M[E, 0] = M0(c0); M[0, 0] = 3*f00**2
        Mh = p*np.fft.ifft(M*c['ph'], axis=1)
        Bx = (Xs*Mh).sum(axis=0)
        nt = 18*p/(p+2)*n2**2
        G[r, :p] = 2*Bx.real - nt*x.real
        G[r, p:] = -2*Bx.imag - nt*x.imag
    return Fv, G
