"""Rebuild all data from the three centers. Run with Python 3.10+, NumPy and GNU g++."""
from check import *
import constants
import hashlib
def main():
    require(prime(p) and p==4297 and c==5 and n==717 and h==1075,'parameters')
    require(weights==[1]+[4]*(h-1),'fourth powers')
    os.environ.setdefault('OMP_NUM_THREADS','8')
    with tempfile.TemporaryDirectory() as td:
        t=Path(td)
        for name in ['initial','weyl']:
            cmd=['g++','-std=c++20','-O3','-march=native','-fopenmp']
            if os.environ.get('SANITIZE')=='1':cmd+=['-fsanitize=undefined','-fno-sanitize-recover=all']
            subprocess.run([*cmd,str(HERE/(name+'.cpp')),'-o',str(t/name)],check=True)
        print('Constructing all 717 rows of the initial Jacobian',flush=True)
        J=getJ(t/'initial')
        require(J.shape==(n,2*h-2),'initial size')
        print('Integer Weyl evaluations at three centers',flush=True)
        result=subprocess.run([str(t/'weyl')],text=True,input=prepare(),check=True,stdout=subprocess.PIPE)
        print('Weyl output digest',hashlib.sha256(result.stdout.encode()).hexdigest(),flush=True)
        check(J,result.stdout.splitlines())
        if os.environ.get('AUDIT')=='1':
            from audit import audit
            audit(result.stdout.splitlines())
    print('PASS  p = 4297, c = 5. All three steps, matrix bound and local zero.',flush=True)
if __name__=='__main__':main()
