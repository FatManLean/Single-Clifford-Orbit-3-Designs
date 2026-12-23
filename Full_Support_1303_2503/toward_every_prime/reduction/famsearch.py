"""Automated collapse search.  For each structured family z_theta and random parameters, count the distinct line-test
values F_v (rounded) at several primes p = 1 (mod 3).  A family 'collapses' if the count stays bounded (independent of p)
for generic parameters; report the counts and which invariants (chi2(U), chi3(V), iso, rep) explain the classes."""
import sys, json, itertools, numpy as np
from common import *
from fastnewton3 import setup, evaluate
rng = np.random.default_rng(1)
def chars(p):
    g0, E, L = logs(p); x = np.arange(p)
    lg = np.where(x > 0, L[x], 0)
    def chi(order, k=1):
        v = np.exp(2j*np.pi*k*(lg % order)/order) if (p-1) % order == 0 else None
        if v is not None: v = v.copy(); v[0] = 0
        return v
    return chi
def families(p):
    x = np.arange(p); chi = chars(p); d0 = (x == 0).astype(complex)
    def ph(k, c=1): return np.exp(-2j*np.pi*(c*np.array([pow(int(t), k, p) for t in x]) % p)/p)
    F = {}
    for k in (3, 4, 5):
        F[f'deg{k}+eps0'] = (1, lambda th, k=k: ph(k) + th[0]*d0)
        for o in (2, 3, 6):
            if (p-1) % o: continue
            F[f'deg{k}*(1+b chi{o})+eps0'] = (3, lambda th, k=k, o=o: ph(k)*(1 + th[1]*chi(o)) + th[0]*d0)
            F[f'deg{k}*(1+b chi{o}+b2 chi{o}^-1)'] = (2, lambda th, k=k, o=o: ph(k)*(1 + th[0]*chi(o) + th[1]*chi(o, -1)))
    # coset-dependent cubic coefficient: c_j on the j-th cubic coset
    g0, E, L = logs(p); lg = np.where(x > 0, L[x], 0)
    F['cubic coeff by cubic coset'] = (3, lambda th: np.where(x > 0, np.exp(-2j*np.pi*((np.array([1, 2, 5])[lg % 3] * (x**3 % p)) % p)/p), 0) * np.where(x > 0, np.abs(1 + 0*th[0]), 0) + th[0]*d0)
    F['quartic coeff by quadratic coset'] = (2, lambda th: np.where(x > 0, np.exp(-2j*np.pi*((np.array([1, 3])[lg % 2] * (x**4 % p)) % p)/p), 0) + th[0]*d0)
    F['chi3 pure +eps0'] = (1, lambda th: chi(3) + th[0]*d0) if (p-1) % 3 == 0 else None
    F['chi6 pure +eps0'] = (1, lambda th: chi(6) + th[0]*d0) if (p-1) % 6 == 0 else None
    F['cubic + b quartic sup'] = (2, lambda th: ph(3) + th[0]*ph(4) + th[1]*d0)
    F['cubic(c) + b cubic(c\')'] = (2, lambda th: ph(3, 1) + th[0]*ph(3, 2) + th[1]*d0)
    return {k: v for k, v in F.items() if v is not None}
def invariants(p):
    out = []
    g0, E, L = logs(p)
    for d in labels(p):
        out.append((('iso' if d['U'] == 0 else chi2(-2*d['U'], p)), int(L[d['V']] % 3), d['rep']))
    return out
if __name__ == '__main__':
    primes = [int(a) for a in sys.argv[1:]]
    res = {}
    for p in primes:
        S = reps(p); ctx = setup(p); inv = invariants(p)
        for name, (k, f) in families(p).items():
            counts = []
            for trial in range(2):
                th = rng.normal(size=k) + 1j*rng.normal(size=k)
                z = f(th).astype(complex); z /= np.linalg.norm(z)
                Fv, _ = evaluate(z, p, S, ctx, jac=False)
                vals = np.round(Fv, 8)
                counts.append(len(np.unique(vals)))
                if trial == 0:
                    # do the invariants determine the value?
                    det = {}
                    ok = True
                    for key, v in zip(inv, vals):
                        if key in det and abs(det[key] - v) > 1e-7: ok = False
                        det[key] = v
            res.setdefault(name, []).append((p, len(S), counts, ok))
    for name, rows in res.items():
        print(f'{name:38s}', ' '.join(f'p{p}:{c}/{n}{"*" if ok else ""}' for p, n, c, ok in rows))
