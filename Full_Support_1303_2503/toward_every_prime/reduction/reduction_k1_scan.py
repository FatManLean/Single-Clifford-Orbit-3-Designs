"""Proposition 3 with moments up to order 2 (k = 1) and a = 0.22, at every prime p = 7, 19 (mod 24) in [lo, hi),
with the actual moments (gram_large.build).  Appends to reduction_k1_scan.jsonl.  Floating point."""
import sys, json
from core_lanczos import isprime
from gram_large import build, reduction
with open('reduction_k1_scan.jsonl', 'a') as out:
    for q in range(int(sys.argv[1]), int(sys.argv[2])):
        if q % 24 in (7, 19) and isprime(q):
            b1, b2 = reduction(build(q), 0.22, 1)
            out.write(json.dumps(dict(p=q, k=1, a=0.22, lam_GO=round(b1, 5), lam_G=round(b2, 5))) + '\n'); out.flush()
