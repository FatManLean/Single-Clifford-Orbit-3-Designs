"""Rebuild and check the new proofs. No downloaded data or precompiled binaries."""
import argparse,hashlib,os,shutil,subprocess,sys,tempfile
from pathlib import Path
root=Path(__file__).resolve().parent
def check_files():
    files=(root/'SHA256SUMS').read_text().splitlines()
    for row in files:
        digest,name=row.split('  ',1)
        if hashlib.sha256((root/name).read_bytes()).hexdigest()!=digest:
            raise ValueError('file has changed: '+name)
    print('PASS',len(files),'file hashes',flush=True)
def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--jobs',type=int,default=2)
    cli.add_argument('--prime',type=int,help='restrict Newton checks to one of the 31 primes')
    cli.add_argument('--audit',action='store_true',help='include the independent checks')
    cli.add_argument('--short',action='store_true',help='omit the Newton computation entirely')
    args=cli.parse_args()
    if args.jobs<1:cli.error('use a positive job count')
    if args.prime and args.short:cli.error('--prime needs the Newton computation')
    check_files()
    with tempfile.TemporaryDirectory() as tmp:
        for f in [*root.glob('*.py'),root/'transform.cpp',root/'inputs.json',root/'symmetry.txt']:
            shutil.copy(f,tmp)
        def run(script,*params):
            subprocess.run([sys.executable,'-B',script,*params],cwd=tmp,check=True)
        shutil.copytree(root/'rank',Path(tmp)/'rank')
        run('rank/curves.py')
        run('slots.py')
        run('symmetry.py')
        if args.audit:
            run('rank/crosscheck.py')
            run('symmetry_audit.py')
            run('enumerate_slots.py')
        run('coverage.py')
        if not args.short:
            subprocess.run([os.environ.get('CXX','g++'),'-O3','-std=c++20','transform.cpp','-o','transform'],cwd=tmp,check=True)
            opts=['--jobs',str(args.jobs)]
            if args.prime is not None:opts+=['--prime',str(args.prime)]
            run('check.py',*opts)
            if args.audit:run('audit.py',*opts)
    print('PASS all requested checks')
if __name__=='__main__':main()
