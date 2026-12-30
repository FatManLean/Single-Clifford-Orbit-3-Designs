"""Exact checks for the rank note. Run with python3 replay.py. No packages required."""
import math
import pathlib
import subprocess
import tempfile
import sys
root = pathlib.Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("Run without -O, as checks use assert.")
for script in ('harm.py', 'quick.py'):
    subprocess.run([sys.executable, '-B', str(root / script)],check=True)
with tempfile.TemporaryDirectory() as tmp:
    results = {}
    for name in ('gaps','pair'):
        exe = pathlib.Path(tmp)/name
        subprocess.run(['g++','-O3','-std=c++17',str(root/(name+'.cpp')),'-o',str(exe)],check=True)
        for limit,expected in ((30000,(385,42,0)),(500000,(5137,623,2))):
            proc = subprocess.run([str(exe),str(limit)],capture_output=True,text=True,check=True)
            counts = tuple(int(k) for k in proc.stderr.split() if k.isdigit())
            assert counts == expected
            cases = [tuple(map(int,line.split())) for line in proc.stdout.splitlines()]
            if name=='gaps':
                cases = [(p,A,B) for p,a,A,B,n in cases]
            assert cases == ([(256441,13683,27760),(271729,13571,22752)] if limit==500000 else [])
            print(name,limit,counts,cases,flush=True)
print("PASS. These checks concern the Jacobian and polynomial identities only.")
