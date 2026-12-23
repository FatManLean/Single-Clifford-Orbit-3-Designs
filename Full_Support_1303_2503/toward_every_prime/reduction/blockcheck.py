"""Rigorous-reduction bookkeeping, numerically: true Gram G = J_c J_c^T/36 (closed form, d = 1) versus the clean model G_S
on ordinary rows.  Reports: gamma = e^T G e on the normalized all-ones vector of ordinary rows (Theorem A gives >= n/K_p),
beta = ||P_perp G e|| (cross term), lambda_min of G restricted to e-perp within ordinary rows, couplings of the isotropic
and repeated rows to the ordinary block, and the final lambda_min(G)."""
import sys, json, numpy as np
from common import *
from closedJ import Bclosed, J0
for p in map(int, sys.argv[1:]):
    lab = labels(p); J = J0(p, 1, Bclosed(p)); G = J @ J.T/36; n = len(lab)
    O = [i for i, d in enumerate(lab) if d['U'] != 0 and not d['rep']]; iso = [i for i, d in enumerate(lab) if d['U'] == 0]; rep = [i for i, d in enumerate(lab) if d['rep']]
    GO = G[np.ix_(O, O)]; e = np.ones(len(O))/np.sqrt(len(O))
    gamma = e @ GO @ e; Ge = GO @ e; beta = np.linalg.norm(Ge - (e @ Ge)*e)
    Pp = np.eye(len(O)) - np.outer(e, e); lam_perp = np.linalg.eigvalsh(Pp @ GO @ Pp + 10*np.outer(e, e))[0]
    Kp = p*(2*p - 1)/(4*(p - 1))
    out = dict(p=p, n=n, gamma=float(gamma), thmA_lower=float(len(O)/Kp), beta=float(beta), lam_min_on_e_perp=float(lam_perp),
               iso_diag=float(G[iso[0], iso[0]]), iso_coupling=float(np.linalg.norm(G[iso[0], O])), rep_diag=float(G[rep[0], rep[0]]),
               rep_coupling=float(np.linalg.norm(G[rep[0], O])), iso_rep=float(G[iso[0], rep[0]]), lam_min_G=float(np.linalg.eigvalsh(G)[0]),
               lam_min_GO=float(np.linalg.eigvalsh(GO)[0]))
    print(json.dumps(out), flush=True)
