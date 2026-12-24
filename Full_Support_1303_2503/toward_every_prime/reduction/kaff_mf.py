"""Matrix-free affine-invariant Kantorovich ratio at the quartic phase (Conjecture 14 of Reduction-Note):
eta * kappa_aff with kappa_aff = sup over unit horizontal z of ||G^{-1/2} W D^2F(w)[z,z]||, G = W J J^T W (isotropic row
weighted 1/2), J the closed-form horizontal Jacobian (closedJ.py).  Power iteration as in kaff.py, but D^2F[z,z] from
second differences of F (fastF.py) and the weighted Hessian-vector product from differences of the weighted gradient
(one adjoint pass per gradient, C kernel wgrad.c), so no Hessian is stored.  Starts: the extreme eigenvectors (Lanczos) of
the Hessian of sum_v (W u_k)_v F_v for the bottom eigenvectors u_k of G, and a few random vectors; all are climbed a few steps
and the best two are finished.  The result is a lower estimate of the supremum, as for kaff.py, which it reproduces at
p = 103 and 193.  Floating point; evidence, not proof.
usage: python3 -B kaff_mf.py p [eigvecs] [maxit] [random starts] [first-climb steps]      appends to kaff_mf.jsonl"""
import sys, os, json, time, ctypes, numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); TEP = os.path.dirname(HERE); sys.path[:0] = [TEP, os.path.dirname(TEP)]
from closedJ import Bclosed, J0, logs
from fastF import Evaluator
from representatives import reps
SO = os.path.join(HERE, 'libwgrad.so')
if not os.path.exists(SO):
    import subprocess; subprocess.run(['gcc', '-O3', '-march=native', '-fopenmp', '-shared', '-fPIC', '-o', SO, os.path.join(HERE, 'wgrad.c')], check=True)
lib = ctypes.CDLL(SO); P_ = ctypes.POINTER(ctypes.c_double); PL = ctypes.POINTER(ctypes.c_long)
lib.wgrad.argtypes = [ctypes.c_long, P_, P_, ctypes.c_int, PL, PL, P_, P_, P_]
class Grad:
    def __init__(self, p):
        self.p = p; m = self.m = p - 1; self.S = reps(p); self.g, self.E, self.L = logs(p)
        self.sg = np.array([self.L[s] for s in self.S], np.int64); self.tg = np.array([self.L[(-1 - s) % p] for s in self.S], np.int64)
        k = np.arange(p, dtype=np.int64); self.k = k; self.h2 = (p + 1)//2
        self.ph = np.exp(2j*np.pi*((np.outer(k, k) % p)*self.h2 % p)/p)
        i = np.arange(m); self.rowsA = self.E                                  # H[d,i] = Ft[E[i], E[(i+d)%m]]
        self.Hr = np.empty((m, m)); self.Hi = np.empty((m, m)); self.Or = np.empty((m, m)); self.Oi = np.empty((m, m))
    def __call__(self, x, u):
        p, m, E, k = self.p, self.m, self.E, self.k
        Ft = p*np.fft.ifft(np.conj(x[(k[:, None] + k[None, :]) % p])*x[None, :], axis=1)*self.ph
        for d0 in range(0, m, 256):                                            # H by rows of d
            d = np.arange(d0, min(m, d0 + 256))
            cols = E[(np.arange(m)[None, :] + d[:, None]) % m]
            vals = Ft[E[None, :].repeat(len(d), 0), cols]
            self.Hr[d0:d0 + len(d)] = vals.real; self.Hi[d0:d0 + len(d)] = vals.imag
        u = np.ascontiguousarray(u, dtype=np.float64)
        lib.wgrad(m, self.Hr.ctypes.data_as(P_), self.Hi.ctypes.data_as(P_), len(self.S), self.sg.ctypes.data_as(PL),
                  self.tg.ctypes.data_as(PL), u.ctypes.data_as(P_), self.Or.ctypes.data_as(P_), self.Oi.ctypes.data_as(P_))
        M = np.zeros((p, p), complex)
        for d0 in range(0, m, 256):
            d = np.arange(d0, min(m, d0 + 256)); cols = E[(np.arange(m)[None, :] + d[:, None]) % m]
            M[E[None, :].repeat(len(d), 0), cols] = self.Or[d0:d0 + len(d)] + 1j*self.Oi[d0:d0 + len(d)]
        r0 = Ft[0, E]; c0 = Ft[E, 0]; R = lambda a, s: np.roll(a, -s)
        M0r = np.zeros(m, complex); M0c = np.zeros(m, complex)
        for w_, s, t in zip(u, self.sg, self.tg):
            s, t = int(s), int(t)
            M0r += w_*(R(r0, s)*R(r0, t) + R(r0, -s)*R(r0, t - s) + R(r0, -t)*R(r0, s - t))
            M0c += w_*(R(c0, s)*R(c0, t) + R(c0, -s)*R(c0, t - s) + R(c0, -t)*R(c0, s - t))
        M[0, E] = M0r; M[E, 0] = M0c; M[0, 0] = 3*Ft[0, 0]**2*u.sum()
        Mh = p*np.fft.ifft(M*self.ph, axis=1); del M, Ft
        Bx = np.zeros(p, complex)
        for a0 in range(0, p, 256):
            a = np.arange(a0, min(p, a0 + 256)); Bx += (np.conj(x[(a[:, None] + k[None, :]) % p])*Mh[a0:a0 + len(a)]).sum(axis=0)
        n2 = np.linalg.norm(x)**2; nt = 18*p/(p + 2)*n2**2*u.sum()
        return np.r_[2*Bx.real - nt*x.real, -2*Bx.imag - nt*x.imag]
def run(p, starts=3, maxit=150, tol=1e-7, seed=0, log=print, nrand=3, pre_its=40):
    t0 = time.time(); B = Bclosed(p); S = B[0]; n = len(S); J = J0(p, 1, B); j = np.arange(p, dtype=np.int64)
    iso = next(r for r, s in enumerate(S) if (s*s + s + 1) % p == 0); W = np.ones(n); W[iso] = 0.5
    Gu = J @ J.T; delta = 4*(p - 1)/(p*(p + 2)); eta = float(np.sqrt(delta**2*np.ones(n) @ np.linalg.solve(Gu, np.ones(n))))
    Gw = (W[:, None]*J) @ (J.T*W[None, :]); lam = np.linalg.eigvalsh(Gw); Pw = np.linalg.inv(Gw); del J
    w = np.exp(-2j*np.pi*((j*j % p)*(j*j % p) % p)/p)/np.sqrt(p)
    ev = Evaluator(p); gr = Grad(p); F0 = ev(w)
    xr = np.r_[w.real, w.imag]; xi = np.r_[-w.imag, w.real]
    proj = lambda v: v - xr*(xr @ v) - xi*(xi @ v)                      # xr, xi orthonormal (|w| = 1)
    cz = lambda v: v[:p] + 1j*v[p:]
    def q(z, h=2e-4): return (ev(w + h*cz(z)) + ev(w - h*cz(z)) - 2*F0)/h**2
    def hvp(z, u, h=1e-5): return (gr(w + h*cz(z), u) - gr(w - h*cz(z), u))/(2*h)
    from scipy.sparse.linalg import LinearOperator, eigsh
    lam_w, U = np.linalg.eigh(Gw); best = 0; hist = []; starts_z = []
    for kk in range(starts):                                # extreme Hessian directions of phi_{W u_k}, u_k bottom eigvecs of G
        uk = W*U[:, kk]
        op = LinearOperator((2*p, 2*p), matvec=lambda v, uk=uk: proj(hvp(proj(np.ravel(v)), uk)), dtype=float)
        for which in ('LA', 'SA'):
            vals, vecs = eigsh(op, k=1, which=which, tol=1e-2, maxiter=200, v0=proj(np.random.default_rng(kk).normal(size=2*p)))
            starts_z.append((abs(vals[0])/np.sqrt(lam_w[kk]), proj(vecs[:, 0])))
        log(f'  p={p} Lanczos for bottom eigvec {kk} done ({time.time() - t0:.0f}s)')
    lanczos_lb = max(v for v, _ in starts_z); log(f'  p={p} Lanczos lower bound {lanczos_lb:.4f}')
    rng = np.random.default_rng(seed)
    for r in range(nrand):
        z = proj(rng.normal(size=2*p)); starts_z.append((0.0, z/np.linalg.norm(z)))
    def climb(z, its):
        for it in range(its):
            qq = W*q(z); u = W*(Pw @ qq)
            g = proj(hvp(z, u)); z2 = g/np.linalg.norm(g)
            if np.linalg.norm(z2 - z) < tol: return z2, it + 1, True
            z = z2
        return z, its, False
    val_of = lambda z: float(np.sqrt((W*q(z)) @ Pw @ (W*q(z))))
    pre = []
    for (_, z) in starts_z:                                  # short climb from every start, then finish the best two
        z, it, conv = climb(z/np.linalg.norm(z), pre_its); pre.append((val_of(z), z, conv))
    pre.sort(key=lambda t: -t[0]); log(f'  p={p} after {pre_its} steps: ' + ' '.join(f'{v:.3f}' for v, _, _ in pre) + f' ({time.time() - t0:.0f}s)')
    for st, (v0, z, conv) in enumerate(pre[:2]):
        if not conv: z, it, conv = climb(z, maxit)
        val = val_of(z); best = max(best, val); hist.append(round(val, 4))
        log(f'  p={p} finish {st}: kappa_aff {val:.4f} converged {conv} ({time.time() - t0:.0f}s)')
    return dict(lanczos_lb=round(lanczos_lb, 4), p=p, mod24=p % 24, mod120=p % 120, n=n, lam_min_w=round(float(lam[0])/36, 4), sqrtp_eta=round(float(np.sqrt(p)*eta), 4),
                F_spread=float(np.abs(F0 - delta).max()), kappa_aff_w=round(best, 4), starts=hist, aff_ratio=round(best*eta, 4),
                sqrtp_aff_ratio=round(float(np.sqrt(p))*best*eta, 3), seconds=round(time.time() - t0))
if __name__ == '__main__':
    a = sys.argv[1:]; p = int(a[0]); ev_ = int(a[1]) if len(a) > 1 else 3; mi = int(a[2]) if len(a) > 2 else 150
    nr = int(a[3]) if len(a) > 3 else 1; pre = int(a[4]) if len(a) > 4 else 15
    r = run(p, ev_, mi, log=lambda m: print(m, flush=True), nrand=nr, pre_its=pre); print(json.dumps(r), flush=True)
    open(os.path.join(HERE, 'kaff_mf.jsonl'), 'a').write(json.dumps(r) + '\n')
