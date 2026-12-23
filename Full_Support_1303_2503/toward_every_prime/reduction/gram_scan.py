"""lambda_min of the full Gram matrix G (and of the core A) for every prime p = 7, 19 (mod 24) in [lo, hi], with
gram_large.build (closed forms, checked against closedJ at p = 1303).  Floating point."""
import sys, json, os, time
from core_lanczos import isprime
from gram_large import build, lam_min_A, lam_min_G
lo, hi, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
done = set(json.loads(l)['p'] for l in open(out)) if os.path.exists(out) else set()
with open(out, 'a') as fh:
    for q in range(lo, hi + 1):
        if q % 24 in (7, 19) and q not in done and isprime(q):
            t0 = time.time(); B = build(q)
            fh.write(json.dumps(dict(p=q, n=B['n'], lam_min_A=lam_min_A(B), lam_min_G=lam_min_G(B), s=round(time.time() - t0, 1))) + '\n'); fh.flush()
