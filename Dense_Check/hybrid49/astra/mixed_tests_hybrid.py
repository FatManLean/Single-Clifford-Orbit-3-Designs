"""Which natural test families span all third-moment conditions on pure states, for composite d?
Global SL(2,Z/d)-orbits factor over CRT: O = (O_q)_q.  Every candidate functional below is a combination
sum_O c(O) S_O of orbit sums S_O = sum_{(u,v) in O} T(u,v) (convention of ../ope_fast.py, valid for all d),
with c a product of local coefficient vectors c_q:
   line_q(a)  : multiplicity of (a1 x, a2 x), x in (Z/q)^2, in O_q   (Astra's line test, local factor)
   fib_q(w)   : [det O_q = w]                                          (local symplectic fiber = local Fourier test)
Families:  LINES = all products of line_q;  LINES+FIB = add global fibers (products of fib_q);
           MIXED = products where each factor is line_q or fib_q (2^r patterns);  ALL = all orbit sums.
In this variant, at prime-power factors q = p^k (k >= 2) the 'fib' family also contains the hybrid vectors
   hyb_q(l, w) = [ (u,v) mod p has rank <= 1 with row space inside the line l of F_p^2 ] * [det = w]
(a line condition modulo p combined with the Fourier/fiber condition modulo q).
Ranks on random Haar states are compared with M(d)."""
import numpy as np, sys, os, itertools, json, time
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE); sys.path.insert(0, ROOT)
from ope_fast import FastOP
from threshold import factor

def rank(E, tol=1e-9):
    n = np.linalg.norm(E, axis=0); keep = n > 1e-10 * n.max()
    E = E[:, keep] / n[keep][None, :]
    s = np.linalg.svd(E, compute_uv=False); return int((s > tol * s[0]).sum())

def local_data(q):
    op = FastOP(q); lab = op.lab.astype(np.int64); Bq = op.B; q2 = q * q
    first = np.full(Bq, -1, np.int64); idx = np.arange(len(lab)); first[lab[::-1]] = idx[::-1]
    iu, iv = np.divmod(first, q2); a, b = np.divmod(iu, q); c, e = np.divmod(iv, q)
    det = (b * c - a * e) % q
    x, y = np.divmod(np.arange(q2), q)
    lines = []
    for a1 in range(q):
        for a2 in range(q):
            u = ((a1 * x) % q) * q + (a1 * y) % q; v = ((a2 * x) % q) * q + (a2 * y) % q
            lines.append(np.bincount(lab[u * q2 + v], minlength=Bq).astype(float))
    lines = np.unique(np.array(lines), axis=0)
    fibs = np.array([(det == w).astype(float) for w in range(q)])
    fibs = fibs[fibs.sum(axis=1) > 0]
    p = min(f for f in range(2, q + 1) if q % f == 0)
    hyb = []
    if p < q:
        A = np.stack([a % p, c % p, b % p, e % p], axis=1)          # rows (u1,v1),(u2,v2) mod p
        r0 = (A[:, 0] * A[:, 3] - A[:, 1] * A[:, 2]) % p == 0       # rank <= 1 mod p
        pts = [(1, s) for s in range(p)] + [(0, 1)]
        for (al, be) in pts:                                          # row space inside line spanned by (al, be)
            inside = r0 & ((A[:, 0] * be - A[:, 1] * al) % p == 0) & ((A[:, 2] * be - A[:, 3] * al) % p == 0)
            for w in range(q):
                v = (inside & (det == w)).astype(float)
                if v.sum() > 0: hyb.append(v)
    hyb = np.array(hyb) if hyb else np.zeros((0, Bq))
    return lab, Bq, lines, np.vstack([fibs, hyb]) if len(hyb) else fibs

def run(d, seed=3):
    t0 = time.time(); rng = np.random.default_rng(seed + d)
    fac = [p ** k for p, k in factor(d)]
    op = FastOP(d); B = op.B; lab = op.lab.astype(np.int64); d2 = d * d
    from threshold import M as Mf
    M = Mf(d)[0]; K = 2 * (M or 100) + 40
    # global orbit -> tuple of local orbit labels
    first = np.full(B, -1, np.int64); idx = np.arange(len(lab)); first[lab[::-1]] = idx[::-1]
    iu, iv = np.divmod(first, d2); a, b = np.divmod(iu, d); c, e = np.divmod(iv, d)
    loc = []; LD = []
    for q in fac:
        lq, Bq, lines, fibs = local_data(q)
        pair = ((a % q) * q + b % q) * q * q + (c % q) * q + e % q
        loc.append(lq[pair]); LD.append((Bq, lines, fibs))
    Eo = np.zeros((K, B), complex)
    for k in range(K):
        z = rng.normal(size=d) + 1j * rng.normal(size=d); z /= np.linalg.norm(z)
        Eo[k] = (op.G(z) + op.h) * op.size                         # orbit sums (|z| = 1)
    def family(choice):            # choice: list over factors of 'L' or 'F'
        mats = [LD[i][1] if ch == 'L' else LD[i][2] for i, ch in enumerate(choice)]
        cols = []
        for combo in itertools.product(*[range(len(m)) for m in mats]):
            v = np.ones(B)
            for i, j in enumerate(combo): v = v * mats[i][j][loc[i]]
            cols.append(v)
        return np.array(cols).T
    one = np.ones((K, 1)); r = len(fac)
    CL = family(['L'] * r); CF = family(['F'] * r)
    CM = np.hstack([family(list(ch)) for ch in itertools.product('LF', repeat=r)])
    res = dict(d=d, factors=fac, M=M, B=B,
               lines=rank(np.hstack([Eo @ CL, one])), lines_fib=rank(np.hstack([Eo @ CL, Eo @ CF, one])),
               mixed=rank(np.hstack([Eo @ CM, one])), all=rank(np.hstack([Eo, one])))
    print("d=%3d %-12s M=%4s B=%5d | lines %4d | lines+global fibers/hybrids %4d | mixed line/(Fourier+hybrid) %4d | all orbits %4d  [%.0fs]"
          % (d, 'x'.join(map(str, fac)), M, B, res['lines'], res['lines_fib'], res['mixed'], res['all'], time.time() - t0), flush=True)
    return res

if __name__ == '__main__':
    out = [run(int(x)) for x in sys.argv[1:]]
    json.dump(out, open(os.path.join(HERE, 'mixed_tests_hybrid_%s.json' % '_'.join(sys.argv[1:])), 'w'), indent=1, default=int)
