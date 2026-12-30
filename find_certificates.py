"""How the certificates in witnesses_ext2_part1.json and _part2.json were found. Not needed to verify them.

Needs NumPy and SciPy. From the repository root:
    python3 -B find_certificates.py 1009 1 out.json
For a prime p = 1 (mod 3) and a seed, it picks a random support of size floor(p/6)+12,
starts from equal amplitudes with random signs, follows a continuation path to a float
solution of the line-test equations, rounds to the integer center, makes one exact
Newton correction, builds the preconditioner C and checks the record with verify.check.
The first eight records (1009 to 1087) used two further exact correction steps.
Generated with Claude for the FatManLean project. See LICENSE (Apache 2.0)."""
import sys, json, time
import numpy as np
import verify as v

def build(p, support):
    polys = list(v.polynomials(p, support))
    rows, keys, cnt = [], [], []
    for r, d in enumerate(polys):
        k = np.array(list(d.keys()), dtype=np.int32); c = np.array(list(d.values()), dtype=np.float64)
        keys.append(k); cnt.append(c); rows.append(np.full(len(c), r, dtype=np.int32))
    return polys, np.concatenate(rows), np.concatenate(keys), np.concatenate(cnt)

def system(p, z, rows, keys, cnt, nr):
    Z = z[keys]
    pre = np.ones((len(Z), 7)); suf = np.ones((len(Z), 7))
    for c in range(6): pre[:, c+1] = pre[:, c]*Z[:, c]
    for c in range(5, -1, -1): suf[:, c] = suf[:, c+1]*Z[:, c]
    w = (p+2)*cnt
    F = np.bincount(rows, w*pre[:, 6], minlength=nr) - 3
    n = len(z); J = np.zeros(nr*n)
    for c in range(6):
        J += np.bincount(rows.astype(np.int64)*n + keys[:, c], w*pre[:, c]*suf[:, c+1], minlength=nr*n)
    J = J.reshape(nr, n)
    return np.append(F, z@z - 1), np.vstack([J, 2*z])

def solve(p, seed, log=print):
    rng = np.random.default_rng(seed)
    m, size = p//6 + 2, p//6 + 12
    support = sorted(rng.choice(p, size, replace=False).tolist())
    t = time.time(); polys, rows, keys, cnt = build(p, support)
    log(f'p={p} seed={seed} support={size} monomials={len(cnt)} build {time.time()-t:.0f}s')
    z = rng.choice([-1., 1.], size); z /= np.linalg.norm(z)
    F, J = system(p, z, rows, keys, cnt, m-1); F0 = F.copy(); it = 0
    for tau in np.linspace(0, 1, 41)[1:]:
        for _ in range(8):
            G = F - (1-tau)*F0; it += 1
            z = z - J.T@np.linalg.solve(J@J.T, G)
            F, J = system(p, z, rows, keys, cnt, m-1)
            if np.linalg.norm(F - (1-tau)*F0) < (1e-13 if tau == 1 else 1e-6): break
    for _ in range(6):
        z = z - J.T@np.linalg.solve(J@J.T, F); F, J = system(p, z, rows, keys, cnt, m-1); it += 1
    err = np.linalg.norm(F)
    log(f'  float solve: {it} its, residual {err:.1e}, min|z| {np.abs(z).min():.1e}')
    if err > 1e-11 or np.abs(z).min() < 1e-6: return None
    # choose m active columns by pivoted QR
    import scipy.linalg as sl
    _, _, piv = sl.qr(J, pivoting=True); active = sorted(piv[:m].tolist())
    Ja = J[:, active]; cond = np.linalg.cond(Ja); log(f'  cond {cond:.1e}')
    R = v.R
    x = [int(round(t*R)) for t in z]
    # One exact Newton correction from the float solution, with C from the Jacobian there.
    f, Jint, H = v.evaluate(p, x, active, polys)
    Jt = np.array([[float(e)/1e170 for e in row] for row in Jint])
    C = [[int(round(c*1e34)) for c in row] for row in np.linalg.inv(Jt)]
    step = [sum(a*b for a, b in zip(row, f))//R**6 for row in C]
    for i, j in enumerate(active): x[j] -= step[i]
    log(f'  Newton correction: max step {max(abs(s) for s in step):.3e} (units 1e-34)')
    rec = dict(p=p, support=support, center=x, active=active, C=C)
    t = time.time(); row = v.check(rec); log(f'  v.check PASS {row} ({time.time()-t:.0f}s)')
    return rec

if __name__ == '__main__':
    p = int(sys.argv[1]); out = sys.argv[3] if len(sys.argv) > 3 else f'w{p}.json'
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    for s in range(seed, seed+20):
        rec = solve(p, s)
        if rec: json.dump(rec, open(out, 'w')); print('WROTE', out, flush=True); break
