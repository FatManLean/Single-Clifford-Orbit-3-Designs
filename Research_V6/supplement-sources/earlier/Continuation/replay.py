"""Replay continuation certificates from source in a temporary directory."""
import sys,os,subprocess,hashlib,tempfile,shutil,argparse
from pathlib import Path
root=Path(__file__).resolve().parent
def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--jobs',type=int,default=2)
    cli.add_argument('--prime',type=int,help='run one certified dimension')
    cli.add_argument('--symbolic',action='store_true',help='also run SymPy checks')
    cli.add_argument('--algebra-only',action='store_true',help='only hashes and SymPy checks')
    cli.add_argument('--audit',action='store_true',help='also run direct numerical comparison at --prime, default 1033')
    opt=cli.parse_args()
    if opt.jobs<1:cli.error('jobs must be positive')
    if opt.algebra_only and (opt.prime or opt.audit):cli.error('choose algebra-only or a path computation')
    listing=(root/'SHA256SUMS').read_text().splitlines()
    for row in listing:
        h,name=row.split('  ',1)
        if hashlib.sha256((root/name).read_bytes()).hexdigest()!=h:raise ValueError(name)
    print('PASS',len(listing),'checksums',flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        for f in [*root.glob('*.py'),root/'transform.cpp',root/'paths.json']:
            shutil.copy(f,tmp)
        def run(*params):
            subprocess.run([sys.executable,'-B',*params],cwd=tmp,check=True)
        if opt.symbolic or opt.algebra_only:run('symbolic.py')
        if not opt.algebra_only:
            subprocess.run([os.environ.get('CXX','g++'),'-std=c++20','-O3','transform.cpp','-o','transform'],cwd=tmp,check=True)
            args=['--jobs',str(opt.jobs)]
            if opt.prime is not None:args+=['--prime',str(opt.prime)]
            run('validate.py',*args)
            if opt.audit:run('compare.py',*args)
    print('PASS all requested checks',flush=True)
if __name__=='__main__':main()
