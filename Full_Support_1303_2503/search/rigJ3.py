"""Active Jacobian with an a posteriori rounding-error bound built from the computed magnitudes.
Same values as rigJ2 (Ax = conj Bx; complex products as real dgemm). Each level carries an absolute error
majorant: F (DFT of conj x(x+a) x(x)), M (three products of permuted F), Mh = (M w^{ab/2}) times w^{by},
Bx(y) = sum_a conj x(y+a) Mh[a,y].  Model: a computed dot product of length m has error at most
gamma_m * sum |terms| (any order, FMA or not); a complex product or the phases add at most 6u relative.
Returns J (exact rationals of the computed values minus the exact norm term) and E[r][j] >= |error|."""
import numpy as np
from fractions import Fraction as Fr
U = 2.0**-53
def gam(m): return m*U/(1 - m*U)
def rmul(A, B): return (A.real @ B.real - A.imag @ B.imag) + 1j*(A.real @ B.imag + A.imag @ B.real)
def jacobian(p, S, X, K, act):
    x = np.array([complex(a / 2**K, b / 2**K) for a, b in X]); ax = np.abs(x)
    k = np.arange(p); w = np.exp(2j*np.pi*k/p); h2 = (p+1)//2
    Om = w[np.outer(k, k) % p]; ph = w[(np.outer(k, k) * h2) % p]
    sh = (k[None, :] + k[:, None]) % p
    V = np.conj(x[sh]) * x[None, :]
    F = rmul(V, Om) * ph
    V1 = (ax[sh] * ax[None, :]).sum(axis=1)                       # sum_x |x(x+a)||x(x)|
    eF = (2*2**0.5*gam(p) + 12*U) * V1 * (1 + 1e-6)                # per row a
    aF = np.abs(F); Fb = aF + eF[:, None]                           # majorant of |F|
    pos = sorted({j % p for j in act}); col = {y: i for i, y in enumerate(pos)}
    OmP = w[np.outer(k, pos) % p]
    Xs = np.conj(x[(np.array(pos)[None, :] + k[:, None]) % p]); aXs = np.abs(Xs)
    G = np.empty((len(S), len(pos)), complex); Eb = np.empty((len(S), len(pos)))
    for r, s in enumerate(S):
        t = (-1 - s) % p; si, ti = pow(s, -1, p), pow(t, -1, p)
        def g(A, m):
            pm = (m*k) % p; return A[pm][:, pm]
        pairs = [(s, t), (si, t*si % p), (ti, s*ti % p)]
        M = 0; EM = 0; PB = 0
        for m1, m2 in pairs:
            g1, g2 = g(F, m1), g(F, m2); M = M + g1*g2
            e1 = eF[(m1*k) % p][:, None]; e2 = eF[(m2*k) % p][:, None]
            b1, b2 = np.abs(g1) + e1, np.abs(g2) + e2          # majorants of |F(m1 u)|, |F(m2 u)|
            EM = EM + b1*e2 + e1*b2; PB = PB + b1*b2
        EM = EM + 8*U*PB
        Mb = np.abs(M) + EM
        Mh = rmul(M * ph, OmP)
        rowM = Mb.sum(axis=1)                                       # bound on |Mh[a, y]| for every y
        eMh = EM.sum(axis=1) + (2*2**0.5*gam(p) + 12*U) * rowM      # error bound of Mh[a, y]
        G[r] = (Xs * Mh).sum(axis=0)
        Eb[r] = (aXs * (eMh + 4*U*rowM)[:, None]).sum(axis=0) + gam(p) * (aXs * rowM[:, None]).sum(axis=0)
    Eb *= 1.01
    N2 = Fr(sum(a*a + b*b for a, b in X), 4**K)
    J, E = [], []
    for r in range(len(S)):
        row, erow = [], []
        for j in act:
            y = j % p; bx = G[r, col[y]]
            val = 2*Fr(float(bx.real)) if j < p else -2*Fr(float(bx.imag))
            comp = X[y][0] if j < p else X[y][1]
            row.append(val - 18 * p * N2**2 * Fr(comp, 2**K) / (p + 2)); erow.append(2 * float(Eb[r, col[y]]))
        J.append(row); E.append(erow)
    return J, E
