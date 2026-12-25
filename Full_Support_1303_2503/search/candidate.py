"""Fast search for one certificate center (primes from 2671 on).  Fixed-Jacobian Newton from the quartic phase with the
closed-form Jacobian (code in ../toward_every_prime), active coordinates by pivoted QR inside a cyclic window of positions
(so that the exact kernel's derivative step can use shorter transforms), then a correction of the active coordinates
against exact test values, which leaves only their 2^-K rounding.  Not part of the proof; ../verify_exact.py decides.
usage:  python3 -B candidate.py OUTDIR p [classes to try]      writes OUTDIR/cand_<p>.json"""
import sys, os, json, time, subprocess, numpy as np, scipy.linalg as sl
from math import prod
HERE = os.path.dirname(os.path.abspath(__file__)); FS = os.path.dirname(HERE)
OUT, p = os.path.abspath(sys.argv[1]), int(sys.argv[2]); ncl = int(sys.argv[3]) if len(sys.argv) > 3 else 2
if not os.path.exists(os.path.join(HERE, 'sumsV')): subprocess.run(['gcc', '-O3', '-march=native', '-o', os.path.join(HERE, 'sumsV'), os.path.join(HERE, 'sumsV.c')], check=True)
sys.path[:0] = [os.path.join(FS, 'toward_every_prime'), FS]
from closedJ import Bclosed, J0, quartic_classes
from fastF import Evaluator
from exactV import moduli
K = 46
def exactF(p, S, X):
    mx = max(abs(a) + abs(b) for a, b in X); need = 2*p**4*mx**6 + 1; cnt = 1
    while prod(q for q, *_ in moduli(p, cnt)) <= need: cnt += 1
    mods = moduli(p, cnt); M = prod(q for q, *_ in mods); tot = [0]*len(S); pts = '\n'.join(f'{a} {b}' for a, b in X)
    for q, w, I, rl, L in mods:
        o = subprocess.run([os.path.join(HERE, 'sumsV')], input=f'{p} {q} {w} {I} {rl} {L} {len(S)}\n{" ".join(map(str, S))}\n0\n\n{pts}\n', capture_output=True, text=True, check=True).stdout.split()
        assert len(o) == len(S); co = (M//q)*pow(M//q, -1, q)
        for k, v in enumerate(o): tot[k] += int(v)*co
    N2 = sum(a*a + b*b for a, b in X); d = (p + 2) << (6*K); F = []
    for v in tot:
        v %= M; v = v - M if v > M//2 else v; F.append(((p + 2)*v - 3*p*N2**3)/d)      # int/int: correctly rounded
    return np.array(F)
t0 = time.time(); B = Bclosed(p); S = B[0]; n = len(S); ev = Evaluator(p); j = np.arange(p, dtype=np.int64); log = dict(p=p)
for c in quartic_classes(p)[:ncl]:
    J = J0(p, c, B); Gi = np.linalg.inv(J @ J.T); w = np.exp(-2j*np.pi*(c*((j*j % p)*(j*j % p) % p) % p)/p)/p**.5; x = w.copy(); res = []
    for it in range(16):
        F = ev(x); res.append(float(np.linalg.norm(F)))
        if res[-1] < 1e-12 or (it > 3 and res[-1] > .5*res[-2]): break
        co = -J.T @ (Gi @ F); g = np.zeros(p, complex); g[1:] = co[:p-1] + 1j*co[p-1:]; x = x + w*(p*np.fft.ifft(g))
    if not res[-1] < 1e-10: print(json.dumps(dict(p=p, c=c, error='Newton did not converge', res=res)), flush=True); continue
    kap = np.zeros((n, p), complex); kap[:, 1:] = J[:, :p-1] + 1j*J[:, p-1:]; g = w*(p*np.fft.ifft(kap, axis=1)); G = np.hstack([g.real, g.imag]); del kap, g
    Lw = 1
    while Lw < p + (n + 1)//2 - 1: Lw *= 2
    while True:                                            # active positions in a cyclic window of width Lw - p + 1: the
        wd = Lw - p + 1                                    # exact kernel's derivative pass then uses length-Lw transforms.
        best = None                                        # Near a power of two the window is too narrow for a well-
        for y0 in ([0] if wd >= p else range(0, p, max(1, p // 8))):   # conditioned choice: then double Lw.
            cols = list(range(2*p)) if wd >= p else [(y0 + k) % p for k in range(wd)] + [(y0 + k) % p + p for k in range(wd)]
            _, _, pv = sl.qr(G[:, cols], mode='economic', pivoting=True); a_ = sorted(cols[k] for k in pv[:n]); C_ = np.linalg.inv(G[:, a_])
            cn_ = float(np.abs(C_).sum(1).max())
            if best is None or cn_ < best[0]: best = (cn_, a_, C_)
        if best[0] < 1e4 or wd >= p: break
        Lw *= 2
    Cn, act, C = best
    X = [[int(round(v.real*2**K)), int(round(v.imag*2**K))] for v in x]; t1 = time.time(); mot = []; best = None
    for it in range(8):
        F = exactF(p, S, X); d = C @ F; mot.append(float(np.abs(d).max()))
        if best is None or mot[-1] < best[0]: best = (mot[-1], [v[:] for v in X])
        Mx = max(np.hypot(a_, b_) for a_, b_ in X)/2**K
        if Cn*(120*p**4*Mx**4 + 180*p)*4.004*mot[-1] < 0.08: break      # enough for a wide margin
        st = [int(round(v*2**K)) for v in d]
        if not any(st) or (it > 1 and mot[-1] > .7*mot[-2]): break
        for a, s in zip(act, st): X[a % p][a // p] -= s
    X = best[1]; rho = max(4.004*best[0], 2.0**-(K + 4)); M = max(np.hypot(a, b) for a, b in X)/2**K
    est = Cn*(120*p**4*M**4 + 180*p)*rho
    log.update(c=c, res=res, Cn=Cn, window=min(wd, p), motion=mot, est_variation=est, newton_s=round(t1 - t0, 1), total_s=round(time.time() - t0, 1)); print(json.dumps(log), flush=True)
    if est < .4:
        json.dump(dict(p=p, K=K, X=X, active=act), open(f'{OUT}/cand_{p}.json.tmp', 'w')); os.replace(f'{OUT}/cand_{p}.json.tmp', f'{OUT}/cand_{p}.json'); break
else:
    open(f'{OUT}/cand_{p}.fail', 'w').write('no candidate\n')
