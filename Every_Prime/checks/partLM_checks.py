"""Separate checks of Every-Prime, Parts L and M, written by Claude without Astra's code. It uses only line_tests.py
and gram_and_step.py from this folder. Floating point.
  1. L2: indicator of S = (1 + s + 2g)/6 - 1_r/2, and n = (p-7)/6
  2. L2: the Mellin multipliers of V and of eta*H5*H1 agree off the six sextic modes
  3. L7: X0* B^j X0 against I, T1, T2  (distance times sqrt p)
  4. L6: n^-1 tr (L-I)^k against the moments of the stated density, and the extreme eigenvalues
  5. L14: G_c - Gbar from the B-matrix formula against Gram matrices from the direct Weyl derivative
  6. M6: the sextic (3) of Part M against the project's line function, at a random non-even input"""
import sys, numpy as np
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))

def setup(p):
    m = p-1
    fac = [q for q in range(2, m+1) if m % q == 0 and all(q % r for r in range(2, int(q**.5)+1))]
    gen = next(a for a in range(2, p) if all(pow(a, m//q, p) != 1 for q in fac))
    lg = np.zeros(p, np.int64); E = np.empty(m, np.int64); e = 1
    for i in range(m): E[i] = e; lg[e] = i; e = e*gen % p
    X = np.arange(p, dtype=np.int64)
    N = np.bincount(X*(X-1)**2 % p, minlength=p); g = N-1          # g(u), u in F_p
    eta = np.zeros(p); eta[1:] = np.where(lg[1:] % 2 == 0, 1., -1.)
    nu = np.zeros(p, complex); nu[1:] = np.exp(2j*np.pi*(lg[1:] % 6)/6)
    return m, gen, lg, E, g, eta, nu

def kappa_all(p, m, lg, E, g, eta):
    # p*kappa(r) = sum_u eta(u) g(u) g(u r), a multiplicative correlation: use logs and FFT
    a = (eta*g)[E]; b = g[E].astype(float)
    corr = np.fft.ifft(np.conj(np.fft.fft(a))*np.fft.fft(b)).real   # corr[k] = sum_i a[i] b[i+k]
    kap = np.zeros(p); kap[E] = np.round(corr)/p                      # kappa(gen^k) = corr[k]/p
    return kap

def check(p):
    m, gen, lg, E, g, eta, nu = setup(p)
    inv = lambda u: pow(int(u), -1, p)
    r = 27*inv(4) % p
    # 1. indicator of S on Gamma
    S = [T for T in range(1, p) if g[inv(T)] == 2]
    gT = np.array([g[inv(T)] for T in range(1, p)]); sT = np.array([eta[(1-T*inv(r)) % p] for T in range(1, p)])
    P = (1+sT+2*gT)/6 - 0.5*(np.arange(1, p) == r)
    ind = np.zeros(m); ind[np.array(S)-1] = 1
    ok1 = np.allclose(P, ind) and len(S) == (p-7)//6
    # 2. multipliers: V_{T,T'} = eta(T) kappa(T/T'); U = eta H5 H1, H_j = convolution with nu^j(x) eta(1-x)/sqrt p
    kap = kappa_all(p, m, lg, E, g, eta)
    phi = lambda j: np.array([nu[x]**j*eta[(1-x) % p] for x in E])/np.sqrt(p)
    # convolution (H f)(t) = sum_y phi(t/y) f(y) -> in log coordinates a cyclic convolution with phi[E]
    mult = lambda vec: np.fft.fft(vec)
    mV = mult(kap[E]); mU = mult(phi(5))*mult(phi(1))
    k = np.arange(m); six = (k*6) % m == 0                            # rho^6 = 1  <=>  rho index k with 6k = 0 mod m
    d2 = np.abs(mV-mU)[~six].max()
    # 3. L7 moments
    Sarr = np.array(S); n = len(S)
    Tq = Sarr[:, None]*np.array([inv(t) for t in Sarr])[None, :] % p
    K = kap[Tq]; Bm = eta[Sarr][:, None]*K                               # B = L - I = E K_S
    e_cols = [np.sqrt(6/p)*nu[Sarr]**i for i in range(6)]
    f = np.sqrt(6)*eta[Sarr]*kap[Sarr*inv(r) % p]
    X0 = np.array(e_cols+[f]).T
    d = nu[2]**2                                                         # chi(2) with chi = nu^2
    T1 = np.zeros((7, 7), complex); T1[0, 0] = 2/3; T1[2, 4] = d/6; T1[4, 2] = np.conj(d)/6
    T2 = 5/36*np.eye(7); T2[0, 0] += 1/3
    M0 = X0.conj().T@X0; M1 = X0.conj().T@Bm@X0; M2 = X0.conj().T@Bm@Bm@X0
    T1b = T1.copy(); T1b[2, 4], T1b[4, 2] = T1[4, 2], T1[2, 4]
    dev = [np.abs(M0-np.eye(7)).max(), min(np.abs(M1-T1).max(), np.abs(M1-T1b).max()), np.abs(M2-T2).max()]
    orient = 'E24=d/6' if np.abs(M1-T1).max() <= np.abs(M1-T1b).max() else 'E24=conj(d)/6'
    # 4. bulk: moments of L - I against the density sqrt(4a(1-a)-t^2)/(2 pi a (1-t^2)), a = 1/6
    ev = np.linalg.eigvalsh(np.eye(n)+Bm)
    a = 1/6; c = np.sqrt(4*a*(1-a)); tt = np.linspace(-c, c, 400001)[1:-1]
    dens = np.sqrt(c*c-tt*tt)/(2*np.pi*a*(1-tt*tt))
    mass = np.trapezoid(dens, tt)
    mom = [np.trapezoid(dens*tt**j, tt) for j in range(1, 9)]
    emp = [np.mean((ev-1)**j) for j in range(1, 9)]
    momdev = max(abs(x-y) for x, y in zip(mom, emp))
    return dict(p=p, n=n, ok1=ok1, mult_dev=d2, mom7=dev, orient=orient, mass=mass, momdev=momdev,
                lmin=ev[0], lmax=ev[-1], edges=(1-c, 1+c))

def l14(p):
    """G_c - Gbar: direct Weyl derivative (gram_and_step.jac) against the formula of page L14."""
    import gram_and_step as gs
    from line_tests import classes
    m = p-1; S = classes(p)
    dd = {1: 4, 13: 2}[p % 24]
    _, gen, lg, E, _, _, _ = setup(p)
    inv = lambda u: pow(int(u), -1, p)
    # K(t) = (1/p) sum_{xyz=t} e((x+y+z)/6) + 1/(p m)
    i6 = inv(6); ex = np.exp(2j*np.pi*((np.arange(p)*i6) % p)/p)
    a1 = ex[E]; c2 = np.fft.ifft(np.fft.fft(a1)**3)                # sum over x y z = gen^k
    Kt = np.zeros(p, complex); Kt[E] = c2/p + 1/(p*m)
    rows = []
    for s in S:
        s = int(s); U = (1+s+s*s) % p; V = (-s*(1+s)) % p; iv = inv(V); av = 1 if s == 1 else 0
        x = np.arange(p); M = np.bincount((1+(x**3-U*x) % p*iv) % p, minlength=p)
        bv = 2-p*av
        Bv = np.array([bv/m+sum(M[u]*Kt[t*u % p] for u in range(1, p)) for t in range(1, p)])
        rows.append(Bv)
    Bm = np.array(rows)                                                  # rows v, columns t = 1..p-1
    Cs = gs.reps_c(p); Gs = {}
    for c in Cs:
        _, _, _, R = gs.jac(p, c); Gs[c] = R@R.T/36
    Gbar = sum(Gs.values())/len(Gs)
    Gbar_f = (Bm@Bm.conj().T).real/p**2
    psi = np.zeros(p, complex); psi[1:] = np.exp(2j*np.pi*(lg[1:] % dd)/dd)
    out = [np.abs(Gbar-Gbar_f).max()]
    for c in Cs:
        ac = 2*inv(3*c) % p
        D = sum(np.conj(psi[ac])**j*(Bm*psi[1:]**j)@Bm.conj().T for j in range(1, dd))   # conj(psi^j(a_c)), as on page L14
        out.append(np.abs(Gs[c]-Gbar-D.real/p**2).max())
    return p, dd, out

def m6(p, seed=1):
    import gram_and_step as gs
    from line_tests import classes
    rng = np.random.default_rng(seed); x = rng.normal(size=p)+1j*rng.normal(size=p); x /= np.linalg.norm(x)
    S = classes(p); f, _ = gs.Fun(x, S); n2 = 1.0
    out = []
    for k, s in enumerate(S):
        v = np.array([1, int(s), (-1-int(s)) % p])
        tot = 0j
        A = np.array(np.meshgrid(np.arange(p), np.arange(p), np.arange(p), indexing='ij')).reshape(3, -1)
        for a in range(p):
            B = (A+a*v[:, None]) % p
            keep = (v@((A+B) % p)) % p == 0
            Ak, Bk = A[:, keep], B[:, keep]
            tot += np.prod(x[Ak]*np.conj(x[Bk]), axis=0).sum()
        Fs = p*tot.real-3*p/(p+2)*n2**3
        out.append(abs(Fs-f[k]))
    return p, max(out)

# usage: python3 -B partLM_checks.py L 103 499 2011 5023 ; ... L14 37 61 73 97 ; ... M6 7 13 19
if __name__ == '__main__':
    what = sys.argv[1]
    for p in map(int, sys.argv[2:]):
        if what == 'L': print(check(p), flush=True)
        if what == 'L14': print('L14', l14(p), flush=True)
        if what == 'M6': print('M6 sextic vs line function', m6(p), flush=True)
