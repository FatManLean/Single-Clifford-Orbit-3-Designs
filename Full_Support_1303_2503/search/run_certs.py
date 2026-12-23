"""Certify primes p = 1 (mod 3) in increasing order with the full-support engine; save each result at once."""
import sys, json, os, time, traceback
import certify_full as cf
ONE = '--one' in sys.argv
sys.argv = [a for a in sys.argv if a != '--one']
from assess import quartic_classes
start, stop = int(sys.argv[1]), int(sys.argv[2]); off, stride = (int(sys.argv[3]), int(sys.argv[4])) if len(sys.argv) > 4 else (0, 1)
primes = [p for p in range(start, stop + 1) if p % 3 == 1 and all(p % k for k in range(2, int(p**.5) + 1))][off::stride]
done = {int(f.split('_')[1].split('.')[0]) for f in os.listdir('certs') if f.startswith('cert_')}
for p in primes:
    done = {int(f.split('_')[1].split('.')[0]) for f in os.listdir('certs') if f.startswith('cert_')}
    failed = {int(l) for l in open('certs/failed.txt')} if os.path.exists('certs/failed.txt') else set()
    if p in done or p in failed: continue
    for c in quartic_classes(p)[:2]:
        try:
            t = time.time(); res, cert = cf.certify(p, log=lambda m: None, c=c)
            cert['c'] = c; res['c'] = c
            line = json.dumps(res); open('certs/results.jsonl', 'a').write(line + '\n')
            if res['PASS']:
                json.dump(cert, open(f'certs/cert_{p}.json', 'w')); print('PASS', p, round(res['margin'], 4), res['seconds']['total'], flush=True); break
            print('FAIL', p, line, flush=True)
        except Exception:
            print('ERROR', p, traceback.format_exc()[-800:], flush=True); open('certs/failed.txt', 'a').write(f'{p}\n'); break
    else:
        open('certs/failed.txt', 'a').write(f'{p}\n')
    if ONE: break
