"""Numerical diagnostics for the extension certificates. Not part of the proof.
Needs NumPy and SciPy. Generated with Claude for the FatManLean project. See LICENSE (Apache 2.0).
For each record: support pattern statistics, coefficient statistics, singular values of the
square active Jacobian and of the full Jacobian at the rounded center, float residuals,
and the exact contraction margins when supplied in a rows file.
usage: python3 diagnostics_ext.py out_prefix witnesses.json [more.json ...] [--rows extension2.txt] [--seeds seeds.json] [--cache earlier.json]"""
import sys, json, math, time
import numpy as np
from find_certificates import build, system
args = sys.argv[1:]; rows = {}; seeds = {}
if '--rows' in args:
    i = args.index('--rows'); rows = {l.split()[0]: l.strip() for l in open(args[i+1]) if l[:1].isdigit()}; del args[i:i+2]
if '--seeds' in args: i = args.index('--seeds'); seeds = json.load(open(args[i+1])); del args[i:i+2]
cache = {}
if '--cache' in args: i = args.index('--cache'); cache = {x['p']: x for x in json.load(open(args[i+1]))}; del args[i:i+2]
out, files = args[0], args[1:]
recs = sorted((r for f in files for r in json.load(open(f))), key=lambda r: r['p'])
R = 10**34; res = []
for r in recs:
    t = time.time(); p = r['p']; S = r['support']; m = p//6 + 2
    d = dict(cache[p]) if p in cache and cache[p]['support'] == S else None
    if d is None:
        z = np.array([c / R for c in r['center']]); polys, rw, keys, cnt = build(p, S)
        F, J = system(p, z, rw, keys, cnt, m - 1)
        Ja = J[:, r['active']]; sa = np.linalg.svd(Ja, compute_uv=False); sf = np.linalg.svd(J, compute_uv=False)
        Sset = set(S); diffs = {(a - b) % p for a in S for b in S}
        qr = {x*x % p for x in range(1, p)}
        rowsum = np.bincount(rw, cnt, minlength=m-1); Hb = max(2*m, int(30*(p+2)*rowsum.max()))
        Nb = max(sum(abs(c) for c in row) for row in r['C'])
        d = dict(p=p, p_mod_3=p % 3, seed=seeds.get(str(p)), support_size=len(S), active=m, fixed=len(S) - m,
                 monomials=int(len(cnt)), support=S, zero_in_support=0 in Sset,
                 support_negation_symmetric=all((-a) % p in Sset for a in S),
                 support_qr_fraction=round(sum(a in qr for a in S if a) / max(1, sum(1 for a in S if a)), 4),
                 difference_coverage=len(diffs) / p,
                 max_abs_z=float(abs(z).max()), min_abs_z=float(abs(z).min()), negative=int((z < 0).sum()),
                 sum_z=float(z.sum()), sum_z4=float((z**4).sum()), sqrt_support_times_max=float(abs(z).max()*math.sqrt(len(S))),
                 float_residual=float(np.abs(F).max()),
                 active_sv_max=float(sa[0]), active_sv_min=float(sa[-1]), active_cond=float(sa[0]/sa[-1]),
                 full_sv_max=float(sf[0]), full_sv_min=float(sf[-1]), full_cond=float(sf[0]/sf[-1]),
                 H_bound=Hb, C_max_row_sum=Nb / R, variation_estimate=Nb * Hb / (R * 10**16),
                 contraction_margin_estimate=0.5 - Nb * Hb / (R * 10**16),
                 active_singular_values=[float(x) for x in sa], full_singular_values=[float(x) for x in sf])
    if str(p) in rows:
        c = rows[str(p)].split('|')[0].split()
        mo, de, va = int(c[5]), int(c[6]), int(c[7])
        d.update(exact_row=rows[str(p)], motion_bound=mo*1e-30, defect_bound=de*1e-28, variation_bound=va*1e-12,
                 motion_margin_vs_rho_over_4=mo*1e-30/(1e-16/4), contraction_margin=0.5 - (de*1e-28 + va*1e-12), H=int(c[4]))
    res.append(d); print(p, f'cond {d["active_cond"]:.2e} smin {d["active_sv_min"]:.3e} ({time.time()-t:.0f}s)', flush=True)
json.dump(res, open(out + '.json', 'w'), indent=1)
cols = [k for k in res[0] if not isinstance(res[0][k], list) and k != 'exact_row']
cols += [k for k in ('H_bound','C_max_row_sum','variation_estimate','contraction_margin_estimate','motion_bound','defect_bound','variation_bound','contraction_margin','H') if any(k in x for x in res) and k not in cols]
with open(out + '.csv', 'w') as f:
    f.write(','.join(cols) + '\n')
    for x in res: f.write(','.join(str(x.get(k, '')) for k in cols) + '\n')
P = np.array([x['p'] for x in res], float)
def fit(key):
    y = np.array([x[key] for x in res], float); a, b = np.polyfit(np.log(P), np.log(y), 1); return a, math.exp(b)
with open(out + '-summary.txt', 'w') as f:
    f.write(f'{len(res)} certificates, p from {int(P.min())} to {int(P.max())}\n')
    for k in ('active_cond', 'active_sv_min', 'active_sv_max', 'full_cond', 'max_abs_z', 'min_abs_z', 'sqrt_support_times_max', 'monomials', 'H_bound', 'C_max_row_sum', 'variation_estimate'):
        a, c = fit(k); f.write(f'{k:24s} ~ {c:.3g} * p^{a:.2f}\n')
    if any('variation_bound' in x for x in res):
        v = [x for x in res if 'variation_bound' in x]
        f.write(f'max variation bound (||C|| H rho) {max(x["variation_bound"] for x in v):.3e}; max defect {max(x["defect_bound"] for x in v):.1e}; '
                f'max motion {max(x["motion_bound"] for x in v):.1e}; min contraction margin {min(x["contraction_margin"] for x in v):.6f}\n')
print(open(out + '-summary.txt').read())
