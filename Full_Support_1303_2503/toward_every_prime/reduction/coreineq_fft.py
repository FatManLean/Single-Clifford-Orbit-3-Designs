"""Same constant c(p) as coreineq.py, for large p: (W W^T)[T,T'] = sum_{s in Q} g(s/T) g(s/T') is computed from two
multiplicative correlations by FFT (log coordinates), then the n x n matrix is gathered.  Cross-checked against
coreineq.py at small p.  Floating point."""
import sys, json, time, numpy as np
def gen(p):
    fac = []; m = p - 1; d = 2
    while d*d <= m:
        if m % d == 0: fac.append(d)
        while m % d == 0: m //= d
        d += 1
    if m > 1: fac.append(m)
    return next(g for g in range(2, p) if all(pow(g, (p-1)//q, p) != 1 for q in fac))
for p in map(int, sys.argv[1:]):
    t0 = time.time(); m1 = p - 1; g0 = gen(p)
    E = np.empty(m1, np.int64); e = 1
    for i in range(m1): E[i] = e; e = e*g0 % p
    L = np.zeros(p, np.int64); L[E] = np.arange(m1)
    x = np.arange(p, dtype=np.int64); N = np.bincount((x*(x-1) % p)*(x-1) % p, minlength=p); g = (N - 1.0)[E]   # g(g0^i)
    q = (np.arange(m1) % 2 == 0).astype(float)                                                                  # squares in log coords
    # (W W^T)[T,T'] = sum_i q[i] g[i - lT] g[i - lT'] = sum_k q[k + lT] g[k] g[k + lT - lT']   (k = i - lT)
    # = A[lT - lT'] + chi2(T) * B[lT - lT'] with q = (1 + c2)/2, c2[i] = (-1)^i:
    #   sum_k (1 + (-1)^(k + lT)) / 2 * g[k] g[k + d]
    Fg = np.fft.rfft(g); A = np.fft.irfft(np.conj(Fg)*Fg, n=m1)/2
    c2 = np.where(np.arange(m1) % 2 == 0, 1.0, -1.0); B = np.fft.irfft(np.conj(np.fft.rfft(c2*g))*Fg, n=m1)/2
    inv = lambda t: pow(int(t), -1, p)
    S = np.array([T for T in range(1, p) if N[inv(T)] == 3]); lT = L[S]
    D = (lT[:, None] - lT[None, :]) % m1
    M = A[D] + np.where(lT % 2 == 0, 1.0, -1.0)[:, None]*B[D]
    M = (M + M.T)/2
    lam = np.linalg.eigvalsh(M)/p
    print(json.dumps(dict(p=p, mod24=p % 24, n=len(S), c=float(lam[0]), c2nd=float(lam[1]), top=float(lam[-1]), s=round(time.time() - t0, 1))), flush=True)
