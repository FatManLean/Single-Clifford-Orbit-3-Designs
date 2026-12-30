"""Check file integrity, coverage, structural identities, and exact certificates."""
from pathlib import Path
import argparse,hashlib,sys,json,subprocess
import structure
HERE=Path(__file__).resolve().parent

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--structure',action='store_true',help='integrity, inventory and algebra only')
    parser.add_argument('--audit',action='store_true',help='add independent floating-point comparisons')
    parser.add_argument('--jobs',type=int,default=1,help='number of concurrent verifier processes')
    args=parser.parse_args()
    if not 1<=args.jobs<=49:parser.error('choose 1 to 49 jobs')
    for record in (HERE/'SHA256SUMS').read_text().splitlines():
        digest,file=record.split('  ',1)
        if hashlib.sha256((HERE/file).read_bytes()).hexdigest()!=digest:
            raise ValueError('digest mismatch '+file)
    primes=[p for p in structure.primes(1201) if p>523]
    if len(primes)!=49 or list(json.loads((HERE/'centers.json').read_text()))!=list(map(str,primes)):
        raise ValueError('input inventory')
    if [int(row.split()[1]) for row in (HERE/'results.txt').read_text().splitlines()]!=primes:
        raise ValueError('certificate log inventory')
    print('File integrity and 49-prime inventory verified.',flush=True)
    structure.main()
    sys.stdout.flush()
    if args.structure:return
    from concurrent.futures import ThreadPoolExecutor
    def run(i):
        subprocess.run([sys.executable,'-B',str(HERE/'check.py'),*map(str,primes[i::args.jobs])],check=True)
    with ThreadPoolExecutor(args.jobs) as pool:list(pool.map(run,range(args.jobs)))
    if args.audit:subprocess.run([sys.executable,'-B',str(HERE/'audit.py')],check=True)
    print('All 49 new real certificates passed.',flush=True)
if __name__=='__main__':main()
