"""Fast input-rejection, integer-arithmetic and convolution tests, no certificate search."""
from verify import validate,dot_exact
from pathlib import Path
import tempfile,ctypes,subprocess,json,sys,math
import numpy as np
def testdot():
    with tempfile.TemporaryDirectory() as f:
        t=Path(f)/'dot.so'
        src=Path(__file__).with_name('dot.c')
        subprocess.run(['gcc','-O3','-shared','-fPIC','-fopenmp',str(src),'-o',str(t)],check=True)
        lib=ctypes.CDLL(str(t))
        rng=np.random.default_rng(222)
        for b in [0,7,55,59,60,61,119,120,273,311]:
            x=rng.integers(-2**54,2**54,size=(11,11),dtype=np.int64)
            z=np.array([[int.from_bytes(rng.bytes(40),signed=True)>>(320-b) for _ in range(11)] for i in range(11)],object)
            if not np.array_equal(dot_exact(x,z,lib,2),x.astype(object)@z):raise ArithmeticError(b)
    print('PASS ten signed matrix products against arbitrary-precision Python')
def inputcheck(path):
    data=json.loads(path.read_text());validate(data)
    for change in ['asymmetry','denominator','type','active','length','fullsupport','composite']:
        d=json.loads(path.read_text())
        if change=='asymmetry':d['X'][1][0]+=1
        if change=='denominator':d['K']=-1
        if change=='type':d['X'][0][0]=True
        if change=='active':d['active'][0]=d['active'][1]
        if change=='length':d['X'].pop()
        if change=='fullsupport':d['X'][0]=[0,0]
        if change=='composite':d['p']=49
        try: validate(d)
        except ValueError: continue
        raise ArithmeticError(change)
    print('PASS seven malformed or unsupported input rejections')
def patch():
    # Deterministic integer vectors. Compare the shortened cyclic transform
    # plus the tail convolution with direct evaluation of required outputs.
    rng=np.random.default_rng(4327)
    used=set()
    for p in [17,19,43,65,71,97,257,513,1025,4327,4339,8193,9821,12345]:
        L=1<<(2*p-2).bit_length();N=L//2
        t=2*p-1-N
        if (1<<(2*t-2).bit_length())>L//4:t=0;N=L
        used.add(t>0)
        a=rng.integers(-70,70,p);c=rng.integers(-80,80,p)
        w=np.zeros(N,np.int64)
        for i in range(1-p+t,p):w[i%N]=c[abs(i)]
        u=np.arange(p)
        if t:cor=np.convolve(a[-t:],c[p-1:p-1-t:-1]-c[N-p+1:N-p+1+t])
        for k in sorted({0,1,max(0,t-2),max(0,t-1),t,p//2,p-1}):
            test=w[(k-u)%N]@a+(cor[t-1+k] if k<t else 0)
            if test!=c[abs(k-u)]@a:raise ArithmeticError((p,k))
    if len(used)!=2:raise ArithmeticError('branch coverage')
    print('PASS both convolution branches, boundary and interior checks for 14 lengths')
if __name__=='__main__':
    inputcheck(Path(sys.argv[1]))
    testdot()
    patch()
