"""Spectral input for the quintic route: lambda_min(W G W / 36) on the horizontal space at the quintic phase e(-j^5/p)/sqrt p
(W halves the isotropic row), with sqrt(p)*eta.  Usage: gramscan5.py deg p1 p2 ...  -> jsonl."""
import sys, json, time, numpy as np
from common import *
from fastnewton3 import setup, evaluate
deg = int(sys.argv[1])
for p in map(int, sys.argv[2:]):
    t0 = time.time(); S = reps(p); ctx = setup(p); lab = labels(p); j = np.arange(p)
    iso = [i for i, d in enumerate(lab) if d['U'] == 0][0]
    w = np.exp(-2j*np.pi*np.array([pow(int(t), deg, p) for t in j])/p)/np.sqrt(p)
    F, J = evaluate(w, p, S, ctx, jac=True)
    Qb, _ = np.linalg.qr(np.c_[np.r_[w.real, w.imag], np.r_[-w.imag, w.real]])
    res = {}
    for beta in (1.0, 0.5):
        wv = np.ones(len(F)); wv[iso] = beta; Jw = wv[:, None]*J; JQ = Jw @ Qb
        G = Jw @ Jw.T - JQ @ JQ.T; lam = np.linalg.eigvalsh(G)
        x = np.linalg.solve(G, wv*F); eta = np.sqrt(max(x @ (wv*F), 0.0))
        res[beta] = (lam[0]/36, lam[1]/36, np.sqrt(p)*eta)
    print(json.dumps(dict(p=p, deg=deg, mod24=p % 24, n=len(F), lam_min=round(res[1.0][0], 4), lam_min_w=round(res[0.5][0], 4),
                          lam_2_w=round(res[0.5][1], 4), sqrtp_eta_w=round(res[0.5][2], 4), F_spread=round(float(np.ptp(F)/np.abs(F).mean()), 3),
                          secs=round(time.time() - t0, 1))), flush=True)
