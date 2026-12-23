"""Full-support certificate for one prime p = 1 (mod 3), starting from the quartic phase.
Proof obligations (same contraction argument as verify.py, l-infinity box of radius rho on n active
real coordinates, the other coordinates fixed):  ||C F(x0)|| <= rho/4  and  D + ||C|| H rho < 1/2, where
D bounds ||I - C DF(x0)|| (exact product with the enclosed Jacobian plus ||C|| n E) and
H = p^4 * 120 * M^4 + 180 p N^4 bounds the absolute second derivatives of each F_v on the box
(M = max |x_j|, N = |x|, both on the box; |T_v| = p^3 sextic terms with coefficient p)."""
import sys, math, json, time, numpy as np
from fractions import Fraction as Fr
from fastnewton2 import newton, setup, evaluate
from exact3 import exact_S
from rigJ4 import jacobian
from rank_probe import reps
import scipy.linalg as sl
def certify(p, K=48, log=print, c=1):
    t0 = time.time(); S = reps(p); n = len(S); ctx = setup(p)
    x, hist, G = newton(p, c=c, log=lambda m: None); x /= np.linalg.norm(x); t1 = time.time()
    _, _, piv = sl.qr(G, pivoting=True); act = sorted(piv[:n].tolist())
    X = [(int(round(v.real * 2**K)), int(round(v.imag * 2**K))) for v in x]
    mx = max(abs(a) + abs(b) for a, b in X); bits = math.ceil(4*math.log2(p) + 6*math.log2(mx)) + 4
    ex, mods = exact_S(p, S, X, bits); assert all(e[1] == 0 for e in ex), 'imaginary part'
    assert all(e[0] % p == 0 for e in ex), 'divisibility by p'
    N6 = sum(a*a + b*b for a, b in X)**3
    F = [Fr((p+2)*e[0] - 3*p*N6, (p+2) * 2**(6*K)) for e in ex]; t2 = time.time()
    J, E = jacobian(p, S, X, K, act); t3 = time.time()
    Jf = np.array([[float(v) for v in row] for row in J]); C = np.linalg.inv(Jf)
    Ci = [[int(round(c * 2**50)) for c in row] for row in C]                 # C = Ci / 2^50 exactly
    # exact motion
    dF = math.lcm(*[f.denominator for f in F]); Fi = [f.numerator * (dF // f.denominator) for f in F]
    A = Fr(max(abs(sum(c * f for c, f in zip(row, Fi))) for row in Ci), 2**50 * dF)
    # exact defect of the enclosed Jacobian
    dJ = math.lcm(*[v.denominator for row in J for v in row]); Ji = [[v.numerator * (dJ // v.denominator) for v in row] for row in J]
    cols = list(zip(*Ji)); scale = 2**50 * dJ
    D0 = max(sum(abs((scale if i == j else 0) - sum(c * v for c, v in zip(Ci[i], cols[j]))) for j in range(n)) for i in range(n))
    Cn = Fr(max(sum(map(abs, row)) for row in Ci), 2**50)
    if isinstance(E, list):
        Em = np.array(E); extra = float((np.abs(C) @ Em).sum(axis=1).max()) * 1.001 + Em.max() * 1e-9
        D = Fr(D0, scale) + Fr(extra); E = float(Em.max())
    else:
        D = Fr(D0, scale) + Cn * n * Fr(E)
    rho = max(4 * A * Fr(1001, 1000), Fr(1, 2**(K+4)))      # 4A <= rho suffices: A + rho/2 < rho
    M = Fr(max(math.isqrt(a*a + b*b) + 1 for a, b in X), 2**K) + 2 * rho     # >= max |x_j| on the box
    Nb = Fr(math.isqrt(sum(a*a + b*b for a, b in X)) + 1, 2**K) + 2 * n * rho  # >= |x| on the box
    H = p**4 * 120 * M**4 + 180 * p * Nb**4
    var = Cn * H * rho
    ok = 4 * A <= rho and D + var < Fr(1, 2)
    res = dict(p=p, n=n, PASS=ok, motion=float(A), rho=float(rho), defect=float(D), C_rowsum=float(Cn), H=float(H),
               variation=float(var), margin=float(Fr(1, 2) - D - var), moduli=len(mods), entry_error_bound=E,
               newton_residuals=hist, max_abs_x_times_sqrt_p=float(M) * math.sqrt(p),
               seconds=dict(newton=round(t1-t0, 1), exact_F=round(t2-t1, 1), jacobian=round(t3-t2, 1), total=round(time.time()-t0, 1)))
    log(json.dumps(res)); return res, dict(p=p, K=K, X=X, active=act)
if __name__ == '__main__':
    res, cert = certify(int(sys.argv[1]))
    json.dump(cert, open(f'cert_{sys.argv[1]}.json', 'w'))
