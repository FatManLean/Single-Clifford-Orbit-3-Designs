"""Closed-form Jacobian at the quartic phase w_c (PhaseDesigns Part II, Sections 01-02), O(n p log p):
B_v(q) for q != 0 from Gauss sums:  Bhat(chi) = g_chi^3 / p * sum_{z != 0} conj chi(z) M_v(z)  (chi != 1),  Bhat(1) = 2 - p a_v,
B_v(q) = (1/(p-1)) sum_chi conj chi(q) Bhat(chi).  Columns: direction d_t = w_c e(t j) -> 6 Re B_v(q_t)/p,
direction i d_t -> -6 Im B_v(q_t)/p,  q_t = 2 t^4 / (3c)."""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.path.insert(0, os.path.dirname(HERE))
import numpy as np
from representatives import reps
def gen(p): return next(g for g in range(2, p) if all(pow(g, (p-1)//r, p) != 1 for r in range(2, p) if (p-1) % r == 0 and all(r % z for z in range(2, int(r**.5)+1))))
def logs(p):
    g = gen(p); E = np.empty(p-1, np.int64); e = 1
    for i in range(p-1): E[i] = e; e = e*g % p
    L = np.zeros(p, np.int64); L[E] = np.arange(p-1); return g, E, L
def Bclosed(p):
    S = reps(p); n = len(S); g, E, L = logs(p); i6 = pow(6, -1, p)
    gk = (p-1)*np.fft.ifft(np.exp(2j*np.pi*((E*i6) % p)/p))
    t = np.arange(p, dtype=np.int64); B = np.empty((n, p-1), complex)
    for r, s in enumerate(S):
        v = (1, s, (-1-s) % p); U = (1 + s*s + v[2]*v[2]) * pow(2, -1, p) % p; V = s*v[2] % p
        a = 1 if len(set(v)) < 3 else 0
        z = (1 + ((t**3 % p - U*t) % p) * pow(V, -1, p)) % p
        M = np.bincount(z, minlength=p).astype(float)
        Bh = gk**3/p * np.fft.fft(M[E]); Bh[0] = 2 - p*a
        B[r] = np.fft.fft(Bh)/(p-1)                   # B[r, i] = B_v(g^i)
    return S, B, E, L
def quartic_classes(p):
    """One c per class of quartic phases: c and c h give the same Gram matrix for h = +-(fourth power)."""
    Hs = {pow(x, 4, p) for x in range(1, p)}; Hs |= {(-h) % p for h in Hs}; left, out = set(range(1, p)), []
    while left: c = min(left); out.append(c); left -= {c*h % p for h in Hs}
    return out
def J0(p, c, B=None):
    if B is None: S, B, E, L = Bclosed(p)
    else: S, B, E, L = B
    t = np.arange(1, p, dtype=np.int64); q = (2 * pow(3*c, -1, p) * ((t*t % p)*(t*t % p) % p)) % p
    Bt = B[:, L[q]]; return np.hstack([6*Bt.real/p, -6*Bt.imag/p])    # columns: d_1..d_{p-1}, i d_1..i d_{p-1}
