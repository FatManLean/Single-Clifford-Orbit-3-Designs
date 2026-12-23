"""The full Gram matrix G = J J^T/36 at the quartic phase (p = 7, 19 mod 24) for large p, without forming J:
  ordinary block G_O = A + Z (A = I + E K_S by FFT, Z by its closed form, see zformula.py),
  isotropic and repeated rows from Part II's Gram identity G = L L^T, L = [D/sqrt p, b/(p sqrt(p-1))],
  D_v(z) = M_v(z) - (p - 3 + a_v)/(p - 1), M_v(z) = #{t : P_v(t) = z}, P_v(t) = 1 + (t^3 - U t)/V, b_v = 2 - p a_v.
  The class of an ordinary row is fixed by T = U^3/V^2, and P_v depends only on the class up to t -> lambda t, so U = V = T
  represents it.  Isotropic row: U = 0, V = 1.  Repeated row: v = (1, 1, -2), U = 3, V = -2.
Then (i) lambda_min(G) by Lanczos and (ii) the reduction of reduction2.py with a = 0.22 (moments up to order 6).
At small p everything is compared with the closed-form Jacobian (closedJ.py)."""
import sys, json, time, numpy as np
from scipy.sparse.linalg import LinearOperator, eigsh
from core_lanczos import gen, isprime
import reduction2 as R2
def build(p):
    m1 = p - 1; g0 = gen(p); E = np.empty(m1, np.int64); e = 1
    for i in range(m1): E[i] = e; e = e*g0 % p
    L = np.zeros(p, np.int64); L[E] = np.arange(m1)
    x = np.arange(p, dtype=np.int64); N = np.bincount((x*(x - 1) % p)*(x - 1) % p, minlength=p); gl = (N - 1.0)[E]
    c2 = np.where(np.arange(m1) % 2 == 0, 1.0, -1.0)
    kappa = np.real(np.fft.ifft(np.conj(np.fft.fft(c2*gl))*np.fft.fft(gl)))/p; Fk = np.fft.rfft(kappa)
    lT = np.nonzero(N[E[(-np.arange(m1)) % m1]] == 3)[0]; T = E[lT]; n = len(lT); Ed = np.where(lT % 2 == 0, 1.0, -1.0)
    def Amv(v):
        f = np.zeros(m1); f[lT] = v
        return v + Ed*np.fft.irfft(Fk*np.fft.rfft(f), n=m1)[lT]
    # Z = -(1/p)[1 1^T + Ed Ed^T + 2 Re(c3 c3^*)] - (4/p)(1 1^T - 1+ 1+^T) - (4/p^2) 1 1^T, in the basis Y = [1, Ed, cos, sin]
    one = np.ones(n); cs = np.cos(2*np.pi*lT/3); sn = np.sin(2*np.pi*lT/3); Y = np.c_[one, Ed, cs, sn]
    Mz = -np.diag([1/p, 1/p, 2/p, 2/p]); Mz[0, 0] -= 4/p + 4/p**2
    Mz[:2, :2] += 4/p*np.array([[.25, .25], [.25, .25]])
    Zmv = lambda v: Y @ (Mz @ (Y.T @ v))
    # isotropic and repeated rows
    t = np.arange(p, dtype=np.int64); t3 = t*t % p*t % p
    def Mcount(U, V):
        Vi = pow(V % p, -1, p); vals = (1 + ((t3 - U*t) % p)*Vi) % p
        return np.bincount(vals, minlength=p).astype(float), vals
    Mi, _ = Mcount(0, 1); Mr, _ = Mcount(3, -2)
    Di = Mi - (p - 3)/(p - 1); Dr = Mr - (p - 2)/(p - 1); Di[0] = 0; Dr[0] = 0
    bi, br = 2.0, 2.0 - p; bo = 2.0
    DX = np.array([[Di @ Di/p + bi*bi/(p*p*(p - 1)), Di @ Dr/p + bi*br/(p*p*(p - 1))],
                   [Di @ Dr/p + bi*br/(p*p*(p - 1)), Dr @ Dr/p + br*br/(p*p*(p - 1))]])
    C = np.empty((n, 2)); chunk = max(1, int(5e6//p))
    for s0 in range(0, n, chunk):
        Tc = T[s0:s0 + chunk].astype(np.int64); Ti = np.array([pow(int(a), -1, p) for a in Tc], np.int64)
        vals = (1 + (t3[None, :]*Ti[:, None]) % p - t[None, :]) % p          # P_T(t) = 1 + t^3/T - t
        C[s0:s0 + chunk, 0] = Di[vals].sum(1)/p + bo*bi/(p*p*(p - 1))
        C[s0:s0 + chunk, 1] = Dr[vals].sum(1)/p + bo*br/(p*p*(p - 1))
    return dict(p=p, n=n, T=T, lT=lT, Ed=Ed, Amv=Amv, Zmv=Zmv, Y=Y, Mz=Mz, C=C, DX=DX)
def lam_min_G(B):
    n = B['n']
    def mv(v):
        v = v.ravel(); vo, vx = v[:n], v[n:]
        return np.r_[B['Amv'](vo) + B['Zmv'](vo) + B['C'] @ vx, B['C'].T @ vo + B['DX'] @ vx]
    op = LinearOperator((n + 2, n + 2), matvec=mv, dtype=float)
    return float(eigsh(op, k=1, which='SA', tol=1e-7, ncv=64, maxiter=20000, return_eigenvectors=False)[0])
def lam_min_A(B):
    op = LinearOperator((B['n'], B['n']), matvec=lambda v: B['Amv'](v.ravel()), dtype=float)
    return float(eigsh(op, k=1, which='SA', tol=1e-7, ncv=64, maxiter=20000, return_eigenvectors=False)[0])
def reduction(B, a, k=3):
    # U U^T = negative part of Z, from its 4x4 representation in the basis Y
    Qy, Ry = np.linalg.qr(B['Y']); W = Ry @ B['Mz'] @ Ry.T; zw, zv = np.linalg.eigh((W + W.T)/2)
    neg = zw < -1e-12; U = Qy @ (zv[:, neg]*np.sqrt(-zw[neg]))
    def moms(mv, X, deg, c=1.0):
        out = []; V = X.copy()
        for m in range(deg + 1):
            out.append(X.T @ V); V = np.column_stack([mv(V[:, j]) for j in range(V.shape[1])]) - c*V
        return out
    momU = moms(B['Amv'], U, 2*k); GO = lambda v: B['Amv'](v) + B['Zmv'](v); momC = moms(GO, B['C'], 2*k)
    b1, _ = R2.bound(momU, a, k, 1.0, lambda Q, lam: np.linalg.eigvalsh(Q)[-1] < 1, 0.0)
    b2, _ = R2.bound(momC, b1, k, 1.0, lambda Q, lam: np.linalg.eigvalsh(B['DX'] - lam*np.eye(2) - Q)[0] > 0, 0.0)
    return b1, b2
if __name__ == '__main__':
    check = '--check' in sys.argv; args = [a for a in sys.argv[1:] if not a.startswith('--')]
    for a in args:
        q = int(a)
        while not (isprime(q) and q % 24 in (7, 19)): q += 1
        t0 = time.time(); B = build(q); out = dict(p=q, n=B['n'], build_s=round(time.time() - t0, 1))
        if check:
            from common import labels, REPO
            sys.path.insert(0, REPO + '/toward_every_prime'); from closedJ import Bclosed, J0
            G = (lambda J: J @ J.T/36)(J0(q, 1, Bclosed(q))); labs = labels(q)
            pos = {d['T']: i for i, d in enumerate(labs) if d['U'] != 0 and not d['rep']}
            iO = [pos[int(T)] for T in B['T']]; ii = [i for i, d in enumerate(labs) if d['U'] == 0][0]; ir = [i for i, d in enumerate(labs) if d['rep']][0]
            I = np.eye(B['n']); GOm = np.column_stack([B['Amv'](I[:, j]) + B['Zmv'](I[:, j]) for j in range(B['n'])])
            out['err_GO'] = float(np.abs(GOm - G[np.ix_(iO, iO)]).max())
            out['err_C'] = float(np.abs(B['C'] - G[np.ix_(iO, [ii, ir])]).max()); out['err_DX'] = float(np.abs(B['DX'] - G[np.ix_([ii, ir], [ii, ir])]).max())
            out['true_lam_G'] = float(np.linalg.eigvalsh(G)[0])
        out['lam_min_A'] = lam_min_A(B); out['lam_min_G'] = lam_min_G(B)
        b1, b2 = reduction(B, 0.22); out['reduction_a022'] = dict(lam_GO=round(b1, 5), lam_G=round(b2, 5))
        out['seconds'] = round(time.time() - t0, 1)
        print(json.dumps(out), flush=True)
