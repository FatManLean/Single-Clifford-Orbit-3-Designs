"""Random model for (A): keep S, keep the involution pairing chi <-> chi*chi2, but replace the Gauss-sum phases m(chi) by
independent uniform phases (with m(chi chi2) = conj m(chi)).  Compare lambda_min of I + E K on S with the true value."""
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
    c2 = np.where(np.arange(m1) % 2 == 0, 1.0, -1.0)
    Fg = np.fft.fft(g); Fc = np.fft.fft(c2*g)
    true_mult = np.conj(Fc)*Fg/p                          # multiplier of K0 (index = frequency in log coords)
    S = np.array([T for T in range(1, p) if N[pow(T, -1, p)] == 3]); lT = Lg[S]; D = (lT[:, None] - lT[None, :]) % m1
    Ev = np.where(lT % 2 == 0, 1.0, -1.0)
    def lam(mult):
        k = np.real(np.fft.ifft(mult)); K = k[D]; M = Ev[:, None]*K; M = (M + M.T)/2
        return np.linalg.eigvalsh(np.eye(len(S)) + M)[[0, -1]]
    out = dict(p=p, n=len(S), true=[round(float(v), 4) for v in lam(true_mult)])
    rng = np.random.default_rng(0); rs = []
    for trial in range(3):
        mult = np.exp(2j*np.pi*rng.random(m1))
        h = m1//2
        # enforce the two exact symmetries of the true multiplier: reality of the kernel, mult[-f] = conj(mult[f]),
        # and the involution, mult[f + h] = conj(mult[f]); choose phases freely on orbit representatives
        seen = np.zeros(m1, bool)
        for f in range(m1):
            if seen[f]: continue
            orb = {f: mult[f], (-f) % m1: np.conj(mult[f]), (f + h) % m1: np.conj(mult[f]), (-f - h) % m1: mult[f]}
            if (-f) % m1 == f or (f + h) % m1 == f or (-f - h) % m1 == f:
                # self-paired frequencies: the forced value must be consistent; use +-1
                val = 1.0 if rng.random() < .5 else -1.0
                orb = {k: val for k in orb}
            for k2, v in orb.items(): mult[k2] = v; seen[k2] = True
        rs.append([round(float(v), 4) for v in lam(mult)])
    out['random'] = rs
    print(json.dumps(out), flush=True)
