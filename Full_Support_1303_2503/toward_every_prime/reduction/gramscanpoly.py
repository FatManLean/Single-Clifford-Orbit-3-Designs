"""Base-point quality for a polynomial phase e(-f(j)/p)/sqrt p: lambda_min(WGW/36) (W halves the isotropic row) and sqrt(p)*eta.
Usage: gramscanpoly.py "c5,c4,c3,c2,c1" p1 p2 ...   (coefficients from the top degree down; '@a' in place of a number means a, scanned 1..A)"""
import sys, json, numpy as np
from common import *
from fastnewton3 import setup, evaluate
def quality(p, coef, S=None, ctx=None, lab=None):
    S = S or reps(p); ctx = ctx or setup(p); lab = lab or labels(p); j = np.arange(p)
    iso = [i for i, d in enumerate(lab) if d['U'] == 0][0]
    f = np.zeros(p, dtype=np.int64)
    for c in coef: f = (f*j + c) % p
    w = np.exp(-2j*np.pi*f/p)/np.sqrt(p)
    F, J = evaluate(w, p, S, ctx, jac=True)
    Qb, _ = np.linalg.qr(np.c_[np.r_[w.real, w.imag], np.r_[-w.imag, w.real]])
    wv = np.ones(len(F)); wv[iso] = 0.5; Jw = wv[:, None]*J; JQ = Jw @ Qb
    G = Jw @ Jw.T - JQ @ JQ.T; lam = np.linalg.eigvalsh(G); x = np.linalg.solve(G, wv*F)
    return dict(lam_min_w=round(lam[0]/36, 4), sqrtp_eta_w=round(float(np.sqrt(p*max(x @ (wv*F), 0))), 4), F_spread=round(float(np.ptp(F)/abs(F.mean())), 3))
if __name__ == '__main__':
    spec = sys.argv[1]
    for p in map(int, sys.argv[2:]):
        S = reps(p); ctx = setup(p); lab = labels(p)
        A = [None] if '@' not in spec else range(1, 13)
        for a in A:
            coef = [int(t) if t != '@' else a for t in spec.split(',')]
            print(json.dumps(dict(p=p, coef=coef, **quality(p, coef, S, ctx, lab))), flush=True)
