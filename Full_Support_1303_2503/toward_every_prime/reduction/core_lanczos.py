"""lambda_min(I + E K_S) at large p by Lanczos with FFT matrix-vector products (O(p log p) each, no n x n matrix).
Cross-checked against the dense value at p = 7759.  Floating point."""
import sys, json, time, numpy as np
from scipy.sparse.linalg import LinearOperator, eigsh
def isprime(m):
    if m < 2: return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if m % q == 0: return m == q
    d, s = m - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, m)
        if x in (1, m - 1): continue
        for _ in range(s - 1):
            x = x*x % m
            if x == m - 1: break
        else: return False
    return True
def gen(p):
    m, fac, d = p - 1, [], 2
    while d*d <= m:
        if m % d == 0:
            fac.append(d)
            while m % d == 0: m //= d
        d += 1
    if m > 1: fac.append(m)
    return next(g for g in range(2, p) if all(pow(g, (p - 1)//q, p) != 1 for q in fac))
def core(p):
    t0 = time.time(); m1 = p - 1; g0 = gen(p)
    E = np.empty(m1, np.int64); e = 1
    for i in range(m1): E[i] = e; e = e*g0 % p
    L = np.zeros(p, np.int64); L[E] = np.arange(m1)
    x = np.arange(p, dtype=np.int64); N = np.bincount((x*(x - 1) % p)*(x - 1) % p, minlength=p); gl = (N - 1.0)[E]
    c2 = np.where(np.arange(m1) % 2 == 0, 1.0, -1.0)
    kappa = np.real(np.fft.ifft(np.conj(np.fft.fft(c2*gl))*np.fft.fft(gl)))/p
    # S = {T : N(1/T) = 3}; in log coordinates l(1/T) = -l(T)
    lT = np.nonzero(N[E[(-np.arange(m1)) % m1]] == 3)[0]; n = len(lT); Ed = np.where(lT % 2 == 0, 1.0, -1.0)
    Fk = np.fft.rfft(kappa)
    def mv(v):
        f = np.zeros(m1); f[lT] = v.ravel()
        return v.ravel() + Ed*np.fft.irfft(Fk*np.fft.rfft(f), n=m1)[lT]
    op = LinearOperator((n, n), matvec=mv, dtype=float)
    w = eigsh(op, k=1, which='SA', tol=1e-7, ncv=64, maxiter=20000, return_eigenvectors=False)
    return dict(p=p, mod24=p % 24, n=n, core_lambda_min=float(w[0]), seconds=round(time.time() - t0, 1))
if __name__ == '__main__':
    for a in sys.argv[1:]:
        q = int(a)
        while not (isprime(q) and q % 24 in (7, 19)): q += 1
        print(json.dumps(core(q)), flush=True)
