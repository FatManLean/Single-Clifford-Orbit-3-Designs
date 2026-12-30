"""Run from an extracted copy. The default requires NumPy and Python 3.10+.
Use --sample or --full to build the C++ programs with GMP as well.
"""
from hashlib import sha256
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
import argparse
import sys
import subprocess
import tempfile
import json
from math import isqrt

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'quartic'))
sys.path.insert(0,str(ROOT/'extension'))

def require(truth,message):
    if not truth:raise ValueError(message)

def read(folder,filename):
    return (ROOT/folder/filename).read_text().splitlines()

def basic():
    for line in read('.','SHA256SUMS'):
        hashval,name=line.split('  ',1)
        file=(ROOT/name).resolve()
        require(file.is_relative_to(ROOT) and sha256(file.read_bytes()).hexdigest()==hashval,name)
    print('Checksums passed.',flush=True)
    primes=[p for p in range(2,524) if all(p%i for i in range(2,isqrt(p)+1))]
    one=[p for p in primes if p%3==1]
    two=[p for p in primes if p%3==2 and p>=5]
    require((len(primes),len(one),len(two))==(99,46,51),'prime counts')
    for folder,cases in [('quartic',one),('extension',one[25:])]:
        records=json.loads((ROOT/folder/'centers.json').read_text())
        require([r['p'] for r in records]==cases,'inventory '+folder)
        require([int(v.split()[0]) for v in read(folder,'results.txt')[1:-1]]==cases,'log '+folder)
    print('Inventories agree. The two lists of split primes overlap.',flush=True)
    for folder,program,log in [('.','check_arc.py','arc.txt'),('.','test_identities.py','identities.txt'),
                               ('.','orbit_test.py','orbit.txt'),
                               ('previous','verify.py','verification.txt'),('previous','midpoint.py','midpoint.txt')]:
        out=subprocess.run([sys.executable,'-B',program],cwd=ROOT/folder,check=True,
                           text=True,capture_output=True).stdout
        require(out.splitlines()==read(folder,log),program)
        print(folder+'/'+program,'matched',log,flush=True)

def check_one(args):
    import verify as v
    import audit
    import check
    import alternate
    import io,contextlib
    folder,exe,r,expected,modlog,with_mod=args
    p=r['p']
    if folder=='quartic':
        data=v.parse(r)
        v.HERE=exe.parent
        raw=v.rowdata(*data[:4])
        result=v.verify(r,raw)
        if with_mod:observed=' '.join(map(str,audit.audit(r,raw)))
    else:
        result=check.verify(r,exe)
        if with_mod:
            alternate.HERE=exe.parent
            stream=io.StringIO()
            with contextlib.redirect_stdout(stream):alternate.audit(r)
            observed=stream.getvalue().strip()
    require(' '.join(map(str,result))==expected,(folder,p,'contraction'))
    if with_mod:require(observed==modlog,(folder,p,'modular audit'))
    return folder,p

def extended(args):
    with tempfile.TemporaryDirectory() as tmp:
        for folder,src,log in [('quartic','complex_rows','audit.txt'),('extension','rows','alternate.txt')]:
            exe=Path(tmp)/src
            subprocess.run(['g++','-O3','-std=c++17',str(ROOT/folder/(src+'.cpp')),
                            '-o',str(exe),'-lgmpxx','-lgmp'],check=True)
            records=json.loads((ROOT/folder/'centers.json').read_text())
            expected=read(folder,'results.txt')[1:-1]
            modlog=read(folder,log)
            tasks=[(folder,exe,r,ref,mod,not args.no_modular)
                   for r,ref,mod in zip(records,expected,modlog,strict=True)
                   if args.full or r['p'] in [7,13,19,271]]
            with ProcessPoolExecutor(args.jobs) as pool:
                for result in pool.map(check_one,tasks):
                    print('PASS',*result,flush=True)
            print('Matched',len(tasks),'certificates in',folder,flush=True)

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument('--sample',action='store_true')
    mode.add_argument('--full',action='store_true')
    parser.add_argument('--no-modular',action='store_true')
    parser.add_argument('--jobs',type=int,default=2)
    args=parser.parse_args()
    basic()
    if args.full or args.sample:
        extended(args)
    else:
        print('Basic checks passed. Use --full to recompute all new certificates.')
