"""Base points psi(j) e(-c j^4/p)/sqrt(p-1) (+ amplitude u at j = 0) with psi a multiplicative character of order o:
lambda_min(WGW/36) (isotropic row weighted 1/2), sqrt(p)*eta, residual norm.  Usage: twistbase.py p1 p2 ..."""
import sys, json, numpy as np
from common import *
from fastnewton3 import setup, evaluate
def gen(p): return next(g for g in range(2, p) if all(pow(g, (p-1)//q, p) != 1 for q in {q for q in range(2, p) if (p-1) % q == 0 and all(q % r for r in range(2, int(q**.5)+1))}))
for p in map(int, sys.argv[1:]):
    S = reps(p); ctx = setup(p); lab = labels(p); j = np.arange(p); n = len(S)
    iso = [i for i, d in enumerate(lab) if d['U'] == 0][0]
    g = gen(p); L = np.zeros(p, int); t = 1
    for k in range(p-1): L[t] = k; t = t*g % p
    for o in (1, 2, 4, 8, 16, 3, 5):
        if (p-1) % o: continue
        for u in (0.0, 1.0):
            psi = np.exp(2j*np.pi*(L % o)/o); psi[0] = u
            w = psi*np.exp(-2j*np.pi*(j**4 % p)/p); w = w/np.linalg.norm(w)
            F, J = evaluate(w, p, S, ctx, jac=True)
            Qb, _ = np.linalg.qr(np.c_[np.r_[w.real, w.imag], np.r_[-w.imag, w.real]])
            wv = np.ones(n); wv[iso] = 0.5; Jw = wv[:, None]*J; JQ = Jw @ Qb
            G = Jw @ Jw.T - JQ @ JQ.T; lam = np.linalg.eigvalsh(G); x = np.linalg.lstsq(G, wv*F, rcond=None)[0]
            print(json.dumps(dict(p=p, mod120=p % 120, order=o, u0=u, lam_min_w=round(lam[0]/36, 4), sqrtp_eta=round(float(np.sqrt(p*max(x @ (wv*F), 0))), 4),
                                  normF_sqrtp=round(float(np.linalg.norm(F)*np.sqrt(p)), 3))), flush=True)
