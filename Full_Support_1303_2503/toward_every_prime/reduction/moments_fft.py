"""M_m = V^* A^m V / p for the six characters of order dividing 6 on S (m = 0, 1, 2), A = I + E K_S, by FFT.
Index k means the character rho_{k m/6}: k = 0 trivial, 3 = chi2, 2 = chi3, 4 = chi3bar, 1 and 5 of order 6.
Also prints chi3(2) in the same normalization, to compare with the predicted limits."""
import sys, json, time, numpy as np
from core_lanczos import gen, isprime
def run(p):
    t0 = time.time(); m1 = p - 1; g0 = gen(p); E = np.empty(m1, np.int64); e = 1
    for i in range(m1): E[i] = e; e = e*g0 % p
    L = np.zeros(p, np.int64); L[E] = np.arange(m1)
    x = np.arange(p, dtype=np.int64); N = np.bincount((x*(x - 1) % p)*(x - 1) % p, minlength=p); gl = (N - 1.0)[E]
    c2 = np.where(np.arange(m1) % 2 == 0, 1.0, -1.0)
    kappa = np.real(np.fft.ifft(np.conj(np.fft.fft(c2*gl))*np.fft.fft(gl)))/p; Fk = np.fft.fft(kappa)
    lT = np.nonzero(N[E[(-np.arange(m1)) % m1]] == 3)[0]; Ed = np.where(lT % 2 == 0, 1.0, -1.0)
    def A(v):
        f = np.zeros(m1, complex); f[lT] = v
        return v + Ed*np.fft.ifft(Fk*np.fft.fft(f))[lT]
    V = np.column_stack([np.exp(2j*np.pi*k*lT/6) for k in range(6)])
    AV = np.column_stack([A(V[:, k]) for k in range(6)]); A2V = np.column_stack([A(AV[:, k]) for k in range(6)])
    M = [V.conj().T @ W/p for W in (V, AV, A2V)]
    w3 = np.exp(2j*np.pi*L[2]/3)
    return dict(p=p, mod24=p % 24, chi3_2=[round(w3.real, 6), round(w3.imag, 6)],
                M=[[np.round(Mi.real, 6).tolist(), np.round(Mi.imag, 6).tolist()] for Mi in M], s=round(time.time() - t0, 1))
if __name__ == '__main__':
    for a in sys.argv[1:]:
        q = int(a)
        while not (isprime(q) and q % 24 in (7, 19)): q += 1
        print(json.dumps(run(q)), flush=True)
