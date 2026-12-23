"""Check p*kappa(r) = -a_p(E_r) - 1 - chi2(r) for every r != 1 (E_r: w^3 - w = r z^3 - z, projective count), and the value at r = 1."""
import sys, numpy as np
for p in map(int, sys.argv[1:]):
    x = np.arange(p); g = np.bincount((x*(x-1)**2) % p, minlength=p) - 1
    chi2 = np.array([0] + [1 if pow(int(a), (p-1)//2, p) == 1 else -1 for a in range(1, p)])
    cw = np.bincount((x**3 - x) % p, minlength=p); z3 = (x**3) % p; s = np.arange(1, p)
    bad = []
    for r in range(1, p):
        kap = int((chi2[s]*g[s]*g[(s*r) % p]).sum())
        npts = int(cw[(r*z3 - x) % p].sum()) + int(((r*z3) % p == 1).sum())
        ap = p + 1 - npts
        if r != 1 and kap != -ap - 1 - chi2[r]: bad.append(r)
        if r == 1: k1 = (kap, ap)
    print(f'p={p}: identity fails for {len(bad)} of {p-2} values r != 1;  at r = 1: p*kappa = {k1[0]}, a_p = {k1[1]} (E_1 is reducible)', flush=True)
