"""Check the certificates in ../certs: coverage first, then every inequality in exact arithmetic.
Centers with X_j = X_-j go to the accelerated verifier verify.py, the others to the stock verifier ../verify_exact.py.
usage: python3 -B verify_all.py                 all 229 certificates
       python3 -B verify_all.py 4297 5022       only the primes in this range
       python3 -B verify_all.py --list          show which verifier each prime uses"""
import json, os, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE); sys.path.insert(0, ROOT)
from verify_exact import isprime
def is_even(c): return all(c['X'][t] == c['X'][-t] for t in range(1, c['p']))
if __name__ == '__main__':
    a = sys.argv[1:]; show = '--list' in a; a = [int(v) for v in a if v != '--list']; lo, hi = (a + [1303, 5022])[:2] if len(a) == 2 else (1303, 5022)
    cdir = os.path.join(ROOT, 'certs'); files = {int(f[5:-5]): os.path.join(cdir, f) for f in os.listdir(cdir) if f.startswith('cert_')}
    want = [p for p in range(1303, 5023) if p % 3 == 1 and isprime(p)]
    assert sorted(files) == want, 'certificate files must be exactly the primes p = 1 (mod 3) from 1303 through 5022'
    bad = []; done = []
    for p in want:
        if not lo <= p <= hi: continue
        c = json.load(open(files[p])); assert c['p'] == p; e = is_even(c)
        if show: print(p, 'engine/verify.py' if e else 'verify_exact.py'); continue
        r = subprocess.run([sys.executable, '-B', os.path.join(HERE, 'verify.py') if e else os.path.join(ROOT, 'verify_exact.py'), files[p]], capture_output=True, text=True)
        rows = [json.loads(l) for l in r.stdout.splitlines() if l.startswith('{') and '"PASS"' in l]
        ok = r.returncode == 0 and len(rows) == 1 and rows[0]['p'] == p and rows[0]['PASS'] is True and rows[0]['full_support'] is True
        d = {k: v for k, v in rows[0].items() if k != 'elapsed'} if rows else {'p': p, 'PASS': False}
        if rows and 'elapsed' in rows[0]: d['seconds'] = round(rows[0]['elapsed'], 1)
        d['verifier'] = 'engine' if e else 'stock'; print(json.dumps(d), flush=True); (done if ok else bad).append(d)
    if show: sys.exit(0)
    if bad or not done: print('FAIL', [d['p'] for d in bad] or 'no prime in range'); sys.exit(1)
    print(f'PASS {len(done)} primes: {done[0]["p"]} to {done[-1]["p"]}; minimum margin {min(d["margin"] for d in done):.6f}; all coordinates nonzero')
