"""Base-point test for the cubic phase e(-c j^3/p)/sqrt p when p = 1 (mod 3), all three cubic classes c (and with a real
amplitude u at j = 0): lambda_min of G/36 on the horizontal space, sqrt(p)*eta, residual spread, and how many distinct
eigenvalues G has (a clean structure would show few)."""
import sys, json, numpy as np
from common import *
from fastnewton3 import setup, evaluate
def classes3(p):
    cubes = {pow(x, 3, p) for x in range(1, p)}; left, out = set(range(1, p)), []
    while left: c = min(left); out.append(c); left -= {c*h % p for h in cubes}
    return out
for p in map(int, sys.argv[1:]):
    S = reps(p); ctx = setup(p); j = np.arange(p); n = len(S)
    for c in classes3(p):
        for u in (0.0,):
            w = np.exp(-2j*np.pi*(c*j**3 % p)/p).astype(complex); w[0] += u; w /= np.linalg.norm(w)
            F, J = evaluate(w, p, S, ctx, jac=True)
            Qb, _ = np.linalg.qr(np.c_[np.r_[w.real, w.imag], np.r_[-w.imag, w.real]])
            JQ = J @ Qb; G = J @ J.T - JQ @ JQ.T; lam = np.linalg.eigvalsh(G)
            x = np.linalg.lstsq(G, F, rcond=None)[0]; eta = np.sqrt(max(x @ F, 0))
            ev = np.round(lam/36, 6)
            print(json.dumps(dict(p=p, c=c, n=n, lam_min=round(lam[0]/36, 5), lam_max=round(lam[-1]/36, 4), distinct_eigs=int(len(np.unique(ev))),
                                  sqrtp_eta=round(float(np.sqrt(p)*eta), 4), F_mean_p=round(float(F.mean()*p), 4), F_distinct=int(len(np.unique(np.round(F*p*p, 5)))),
                                  normF_sqrtp=round(float(np.linalg.norm(F)*np.sqrt(p)), 4))), flush=True)
