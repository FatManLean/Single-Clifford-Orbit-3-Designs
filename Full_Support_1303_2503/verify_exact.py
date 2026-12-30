"""Exact replay of the full-support certificates.  No floating-point number enters F(x0), the Jacobian or any inequality;
floating point is used only to propose the preconditioner C, which is then rounded to a dyadic matrix and used exactly.
For each certificate (p, K, integer center X with x0 = X / 2^K, n active real coordinates):
  F_v(x0) exactly and J = DF(x0) on the active coordinates exactly (exactV.py),
  A = |C F(x0)|_inf,  D = |I - C J|_inf,  rho = max(4.004 A, 2^-(K+4)),
  H = 120 p^4 M^4 + 180 p N^4 with M >= max_j |x_j| and N >= |x| on the box,
  PASS iff 4A <= rho and D + |C|_inf H rho < 1/2.
Then y -> y - C F(y) maps the box of radius rho into itself and contracts, so F has a zero there (see the note).
engine/verify.py does the same check several times faster for centers with X_j = X_-j (all of them from 4297 on).
usage:  python3 -B verify_exact.py                  all 229 certificates in certs/, coverage checked
        python3 -B verify_exact.py certs/cert_1303.json [...]"""
import sys, os, json, math, time, numpy as np
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from exactV import exact_all
from representatives import reps
def isprime(n): return n > 1 and all(n % k for k in range(2, math.isqrt(n) + 1))
def check(cert):
    t0 = time.time(); p, K, X, act = cert['p'], cert['K'], [tuple(v) for v in cert['X']], cert['active']
    assert isprime(p) and p % 3 == 1, 'p'
    S = reps(p); n = len(S)
    assert len(X) == p and all(type(a) is int and type(b) is int for a, b in X), 'center'
    assert act == sorted(set(act)) and len(act) == n and 0 <= act[0] and act[-1] < 2*p, 'active coordinates'
    pos = sorted({j % p for j in act}); col = {y: i for i, y in enumerate(pos)}
    ex, B, mods = exact_all(p, S, X, pos)
    assert all(e[1] == 0 for e in ex) and all(e[0] % p == 0 for e in ex), 'exact values: real and divisible by p'
    N2 = sum(a*a + b*b for a, b in X)
    F = [Fr((p + 2)*e[0] - 3*p*N2**3, (p + 2) * 2**(6*K)) for e in ex]
    J = [[Fr(2*B[r][col[j % p]][0] if j < p else -2*B[r][col[j % p]][1], 2**(5*K))
          - Fr(18 * p * N2**2 * (X[j % p][0] if j < p else X[j % p][1]), (p + 2) * 2**(5*K)) for j in act] for r in range(n)]
    C = np.linalg.inv(np.array([[float(v) for v in row] for row in J]))
    Ci = [[int(round(c * 2**50)) for c in row] for row in C]                       # C = Ci / 2^50, used exactly
    dF = math.lcm(*[f.denominator for f in F]); Fi = [f.numerator * (dF // f.denominator) for f in F]
    A = Fr(max(abs(sum(c * f for c, f in zip(row, Fi))) for row in Ci), 2**50 * dF)
    dJ = math.lcm(*[v.denominator for row in J for v in row]); cols = list(zip(*[[v.numerator * (dJ // v.denominator) for v in row] for row in J]))
    scale = 2**50 * dJ
    D = Fr(max(sum(abs((scale if i == j else 0) - sum(c * v for c, v in zip(Ci[i], cols[j]))) for j in range(n)) for i in range(n)), scale)
    Cn = Fr(max(sum(map(abs, row)) for row in Ci), 2**50)
    rho = max(4 * A * Fr(1001, 1000), Fr(1, 2**(K + 4)))
    M = Fr(max(math.isqrt(a*a + b*b) + 1 for a, b in X), 2**K) + 2 * rho
    Nb = Fr(math.isqrt(N2) + 1, 2**K) + 2 * n * rho
    H = 120 * p**4 * M**4 + 180 * p * Nb**4
    var = Cn * H * rho
    ok = 4 * A <= rho and D + var < Fr(1, 2)
    full = all(Fr(a*a + b*b, 4**K) > 4 * rho**2 for a, b in X)          # every coordinate stays nonzero on the box (|change| <= sqrt2 rho)
    return dict(p=p, PASS=bool(ok), margin=float(Fr(1, 2) - D - var), motion=float(A), defect=float(D), variation=float(var),
                radius=float(rho), equations=n, full_support=bool(full), moduli=len(mods), seconds=round(time.time() - t0, 1))
if __name__ == '__main__':
    files = sys.argv[1:]
    if not files:
        cdir = os.path.join(HERE, 'certs')
        files = sorted((os.path.join(cdir, f) for f in os.listdir(cdir) if f.startswith('cert_')), key=lambda f: int(f.split('_')[-1][:-5]))
        want = [p for p in range(1303, 5023) if p % 3 == 1 and isprime(p)]
        have = [json.load(open(f))['p'] for f in files]
        assert have == want, 'certificate files must be exactly the primes p = 1 (mod 3) from 1303 through 5022'
    res = []
    for f in files:
        r = check(json.load(open(f))); res.append(r); print(json.dumps(r), flush=True)
    good = [r['p'] for r in res if r['PASS']]
    if len(good) == len(res):
        print(f'PASS {len(res)} primes: {res[0]["p"]} to {res[-1]["p"]}; minimum margin {min(r["margin"] for r in res):.6f}' + ('; all coordinates nonzero' if all(r['full_support'] for r in res) else ''))
    else:
        print('FAIL', [r['p'] for r in res if not r['PASS']]); sys.exit(1)
