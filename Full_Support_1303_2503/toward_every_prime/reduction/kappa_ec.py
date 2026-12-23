"""Is p*kappa(r) = -a_p(E_r) + (small explicit integer), with E_r the plane cubic w^3 - w = r z^3 - z ?
kappa(r) = (1/p) sum_s chi2(s) g(s) g(s r), g(y) = #{x : x(x-1)^2 = y} - 1.  Projective point count of E_r by brute force."""
import sys, numpy as np
from collections import Counter
for p in map(int, sys.argv[1:]):
    x = np.arange(p); N = np.bincount((x*(x-1)**2) % p, minlength=p); g = N - 1
    chi2 = np.array([0] + [1 if pow(int(a), (p-1)//2, p) == 1 else -1 for a in range(1, p)])
    cubes_w = (x**3 - x) % p                                    # w^3 - w for each w
    cnt_w = np.bincount(cubes_w, minlength=p)                   # how many w give each value
    z3 = (x**3) % p
    diffs = Counter()
    for r in range(1, p):
        kap = int(sum(chi2[s]*g[s]*g[(s*r) % p] for s in range(1, p)))          # p*kappa(r)
        aff = int(cnt_w[(r*z3 - x) % p].sum())                                   # affine points of w^3 - w = r z^3 - z
        # points at infinity of w^3 - r z^3 (t = 0): number of [w:z] with w^3 = r z^3
        inf = sum(1 for zz in range(p) if (pow(zz, 3, p) * r) % p == 1) if True else 0   # [w:z] = [1:zz] with r zz^3 = 1
        npts = aff + inf
        ap = p + 1 - npts
        diffs[(kap + ap, chi2[r], int(pow(r, (p-1)//3, p)) if (p-1) % 3 == 0 else 0)] += 1
    print(p, 'p*kappa + a_p  by (chi2(r), r^((p-1)/3)):', dict(sorted(diffs.items())), flush=True)
