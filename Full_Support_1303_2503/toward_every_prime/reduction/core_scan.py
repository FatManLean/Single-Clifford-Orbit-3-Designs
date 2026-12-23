"""Every prime p = 7, 19 (mod 24) in [lo, hi]: lambda_min(I + E K_S) by core_lanczos.core.  Appends to a JSON-lines file,
skipping primes already present."""
import sys, json, os
from core_lanczos import core, isprime
lo, hi, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
done = set()
if os.path.exists(out):
    for l in open(out): done.add(json.loads(l)['p'])
with open(out, 'a') as fh:
    for q in range(lo, hi + 1):
        if q % 24 in (7, 19) and q not in done and isprime(q):
            fh.write(json.dumps(core(q)) + '\n'); fh.flush()
