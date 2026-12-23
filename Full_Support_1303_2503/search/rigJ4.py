"""rigJ3 with the per-class gathers done in multiplicative (log) coordinates: H[d, i] = F[g^i, g^(i+d)],
so F(m u) is a cyclic shift of H along i by log m.  Same values and the same error model as rigJ3:
F from real dgemm (error (2 sqrt2 gamma_p + 12u) V1(a) per row a), M from three products of shifted F,
EM = sum (|F1|+e1) e2 + e1 (|F2|+e2) + 8u sum (|F1|+e1)(|F2|+e2), Mh by real dgemm, Bx by summation."""
import numpy as np
from fractions import Fraction as Fr
from rigJ3 import U, gam, rmul
def jacobian(p, S, X, K, act):
    x = np.array([complex(a / 2**K, b / 2**K) for a, b in X]); ax = np.abs(x)
    k = np.arange(p); w = np.exp(2j*np.pi*k/p); h2 = (p+1)//2
    Om = w[np.outer(k, k) % p]; ph = w[(np.outer(k, k) * h2) % p]
    sh = (k[None, :] + k[:, None]) % p
    V = np.conj(x[sh]) * x[None, :]
    F = rmul(V, Om) * ph
    V1 = (ax[sh] * ax[None, :]).sum(axis=1)
    eF = (2*2**0.5*gam(p) + 12*U) * V1 * (1 + 1e-6)
    g0 = next(g for g in range(2, p) if all(pow(g, (p-1)//r, p) != 1 for r in range(2, p) if (p-1) % r == 0 and all(r % z for z in range(2, int(r**.5)+1))))
    E = np.array([pow(g0, i, p) for i in range(p-1)]); L = np.zeros(p, int); L[E] = np.arange(p-1)
    ii = np.arange(p-1)[None, :]; dd = np.arange(p-1)[:, None]
    flat = (E[np.broadcast_to(ii, (p-1, p-1))] * p + E[(ii + dd) % (p-1)]).ravel()
    H = F.ravel()[flat].reshape(p-1, p-1); r0, c0, f00 = F[0, E], F[E, 0], F[0, 0]
    eH = eF[E]                                       # error of F[a, b] depends on a = g^i only
    R = lambda A, m: np.roll(A, -m, axis=-1)
    pos = sorted({j % p for j in act}); col = {y: i for i, y in enumerate(pos)}
    OmP = w[np.outer(k, pos) % p]
    Xs = np.conj(x[(np.array(pos)[None, :] + k[:, None]) % p]); aXs = np.abs(Xs)
    G = np.empty((len(S), len(pos)), complex); Eb = np.empty((len(S), len(pos)))
    for r, s in enumerate(S):
        t = (-1 - s) % p; sg, tg = int(L[s]), int(L[t])
        pairs = [(sg, tg), (-sg, tg - sg), (-tg, sg - tg)]
        MH = 0; EMH = 0; PBH = 0; Mr0 = 0; Mc0 = 0; EMr0 = 0; EMc0 = 0; PBr0 = 0; PBc0 = 0
        for l1, l2 in pairs:
            h1, h2_ = R(H, l1), R(H, l2); e1, e2 = R(eH, l1)[None, :], R(eH, l2)[None, :]
            b1, b2 = np.abs(h1) + e1, np.abs(h2_) + e2
            MH = MH + h1*h2_; EMH = EMH + b1*e2 + e1*b2; PBH = PBH + b1*b2
            # a = 0 row: F[0, m b] has error eF[0];  b = 0 column: F[m a, 0] has error eF[m a]
            u1, u2 = R(r0, l1), R(r0, l2); f1 = np.abs(u1) + eF[0]; f2 = np.abs(u2) + eF[0]
            Mr0 = Mr0 + u1*u2; EMr0 = EMr0 + f1*eF[0] + eF[0]*f2; PBr0 = PBr0 + f1*f2
            v1, v2 = R(c0, l1), R(c0, l2); q1, q2 = R(eH, l1), R(eH, l2)
            g1, g2 = np.abs(v1) + q1, np.abs(v2) + q2
            Mc0 = Mc0 + v1*v2; EMc0 = EMc0 + g1*q2 + q1*g2; PBc0 = PBc0 + g1*g2
        b00 = abs(f00) + eF[0]
        M = np.empty(p*p, complex); M[flat] = MH.ravel(); M = M.reshape(p, p)
        M[0, E] = Mr0; M[E, 0] = Mc0; M[0, 0] = 3*f00**2
        EM = np.empty(p*p); EM[flat] = (EMH + 8*U*PBH).ravel(); EM = EM.reshape(p, p)
        EM[0, E] = EMr0 + 8*U*PBr0; EM[E, 0] = EMc0 + 8*U*PBc0; EM[0, 0] = 3*(2*b00*eF[0]) + 8*U*3*b00*b00
        Mb = np.abs(M) + EM
        Mh = rmul(M * ph, OmP)
        rowM = Mb.sum(axis=1)
        eMh = EM.sum(axis=1) + (2*2**0.5*gam(p) + 12*U) * rowM
        G[r] = (Xs * Mh).sum(axis=0)
        Eb[r] = (aXs * (eMh + 4*U*rowM)[:, None]).sum(axis=0) + gam(p) * (aXs * rowM[:, None]).sum(axis=0)
    Eb *= 1.01
    N2 = Fr(sum(a*a + b*b for a, b in X), 4**K)
    J, Eo = [], []
    for r in range(len(S)):
        row, erow = [], []
        for j in act:
            y = j % p; bx = G[r, col[y]]
            val = 2*Fr(float(bx.real)) if j < p else -2*Fr(float(bx.imag))
            comp = X[y][0] if j < p else X[y][1]
            row.append(val - 18 * p * N2**2 * Fr(comp, 2**K) / (p + 2)); erow.append(2 * float(Eb[r, col[y]]))
        J.append(row); Eo.append(erow)
    return J, Eo
