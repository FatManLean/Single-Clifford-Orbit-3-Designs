"""Run this script in the extracted folder. Python 3.10+.
The default uses saved integer rows. --recompute rebuilds them via GMP.
"""
import argparse,hashlib,subprocess,sys,json,gzip,tempfile,shutil
from pathlib import Path
ROOT=Path(__file__).resolve().parent
Q=ROOT/'quartic'
def hashes():
    for line in (ROOT/'SHA256SUMS').read_text().splitlines():
        expected,f=line.split('  ',1)
        path=(ROOT/f).resolve()
        if not path.is_relative_to(ROOT) or hashlib.sha256(path.read_bytes()).hexdigest()!=expected:
            raise ValueError('Hash mismatch: '+f)
    print('Checksums passed.',flush=True)
def cached(args):
    sys.path.insert(0,str(Q))
    import recheck as r
    raw=json.loads(gzip.decompress((Q/'rows.json.gz').read_bytes()))
    if args.part!='five':
        points=r.adaptive.inputs()
        x=json.loads((Q/'direction.json').read_text())['x']
        rows=[(name,u,raw[name]) for name,u in zip(
            ['qinit','qend','step1','step2','step3','step4'],
            [points[0],x,*points[1:]],strict=True)]
        r.trajectory(mod=args.modular,precomputed=rows)
    if args.part!='path':
        r.five(mod=args.modular,precomputed=[raw[str(t['p'])] for t in r.verify.inventory()])
    print('Inequalities passed using the stored rows. Use --recompute to generate the rows from scratch.')
def recompute(args):
    with tempfile.TemporaryDirectory() as t:
        d=Path(t)/'quartic'
        # Use a fresh directory without the row cache.
        shutil.copytree(Q,d,ignore=shutil.ignore_patterns('*.gz','__pycache__','complex_rows'))
        subprocess.run(['g++','-O3','-std=c++17','complex_rows.cpp','-o','complex_rows',
                        '-lgmpxx','-lgmp'],cwd=d,check=True)
        options=[] if args.modular else ['--no-modular']
        subprocess.run([sys.executable,'-B','recheck.py','--jobs',str(args.jobs),
                        '--part',args.part,*options],cwd=d,check=True)
    print('All selected checks passed using recomputed rows.')
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--jobs',type=int,default=2)
    parser.add_argument('--part',choices=['all','path','five'],default='all')
    parser.add_argument('--recompute',action='store_true')
    parser.add_argument('--modular',action='store_true')
    args=parser.parse_args()
    hashes()
    (recompute if args.recompute else cached)(args)
