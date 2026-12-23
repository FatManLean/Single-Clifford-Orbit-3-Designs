"""Step 3 of the plan with J_inf chosen as the circulant part: G_S = C1 + E K0 on the labels S.  The Neumann series for
G_S^{-1} around C1 converges iff rho = ||C1^{-1/2} E K0 C1^{-1/2}|| < 1.  Report lambda_min(C1|S), ||K0[S,S]||, rho."""
import sys, json, numpy as np
for p in map(int, sys.argv[1:]):
    m1 = p - 1
    fac = []; m = m1; d = 2
    while d*d <= m:
        if m % d == 0: fac.append(d)
        while m % d == 0: m //= d
        d += 1
    if m > 1: fac.append(m)
    g0 = next(g for g in range(2, p) if all(pow(g, (p-1)//q, p) != 1 for q in fac))
    E = np.empty(m1, np.int64); e = 1
    for i in range(m1): E[i] = e; e = e*g0 % p
    Lg = np.zeros(p, np.int64); Lg[E] = np.arange(m1)
    x = np.arange(p, dtype=np.int64); N = np.bincount((x*(x-1) % p)*(x-1) % p, minlength=p); g = (N - 1.0)[E]
    Fg = np.fft.rfft(g); A = np.fft.irfft(np.conj(Fg)*Fg, n=m1)/p
    c2 = np.where(np.arange(m1) % 2 == 0, 1.0, -1.0); B = np.fft.irfft(np.conj(np.fft.rfft(c2*g))*Fg, n=m1)/p
    S = np.array([T for T in range(1, p) if N[pow(T, -1, p)] == 3]); lT = Lg[S]; D = (lT[:, None] - lT[None, :]) % m1
    C1 = A[D]; K0 = B[D]; Ev = np.where(lT % 2 == 0, 1.0, -1.0)
    lc, Uc = np.linalg.eigh(C1); Ci = Uc @ np.diag(lc**-0.5) @ Uc.T
    X = Ci @ (Ev[:, None]*K0) @ Ci; X = (X + X.T)/2
    print(json.dumps(dict(p=p, n=len(S), lam_min_C1=float(lc[0]), lam_max_C1=float(lc[-1]), normK0SS=float(np.linalg.norm(K0, 2)),
        rho=float(np.abs(np.linalg.eigvalsh(X)).max()), lam_min_GS=float(np.linalg.eigvalsh(C1 + Ev[:, None]*K0)[0]))), flush=True)
