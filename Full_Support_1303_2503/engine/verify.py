"""Fast exact box-contraction verifier for parity-symmetric dyadic centers.
The stock checker ../verify_exact.py is a separate implementation and accepts any center. No Python -O.
"""
import time
start=time.perf_counter()
import json,sys,math,os,subprocess,tempfile,argparse
from pathlib import Path
from fractions import Fraction as Q
from concurrent.futures import ThreadPoolExecutor
import ctypes as ct
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))          # exactV.py and representatives.py of this folder
os.environ['OPENBLAS_NUM_THREADS']='3'
os.environ['MKL_NUM_THREADS']='3'
import numpy as np
from exactV import has_ifma,moduli
from representatives import reps

def need(ok,msg):
    if not ok:raise ValueError(msg)
def event(**v):
    print(json.dumps(dict(elapsed=round(time.perf_counter()-start,4),**v)),flush=True)
def validate(cert):
    need(__debug__,'run without -O')
    p,K,X,act=[cert[k] for k in ('p','K','X','active')]
    need(type(p) is int and 7<=p<=16381 and p%6==1 and all(p%d for d in range(2,math.isqrt(p)+1)),'invalid prime')
    need(type(K) is int and 1<=K<=60,'K out of range')
    need(len(X)==p and all(len(v)==2 and all(type(y) is int and abs(y)<2**62 for y in v) for v in X),'center')
    need(all(X[t]==X[-t] for t in range(1,p)),'center must be even, use the stock verifier for a general center')
    S=reps(p);n=len(S)
    need(n==(p+5)//6 and len(act)==n and all(type(j) is int and 0<=j<2*p for j in act) and act==sorted(set(act)),'active coordinates')
    need(all(a or b for a,b in X),'full support required')
    return p,K,X,act,S
def kernels(temp):
    need(has_ifma() and sys.byteorder=='little' and np.dtype('L').itemsize==8,'requires x86-64 Linux AVX-512 IFMA, use the original verifier on other CPUs')
    opt=['gcc','-O3','-march=native']
    path=Path(temp)
    subprocess.run(opt+[str(here/'symmetric.c'),'-o',str(path/'symmetric')],check=True)
    subprocess.run(opt+['-fopenmp','-shared','-fPIC',str(here/'dot.c'),'-o',str(path/'dot.so')],check=True)
    return path/'symmetric',ct.CDLL(str(path/'dot.so'))
def compute(exe,p,S,X,act,workers):
    n=len(S)
    pos=sorted({a%p for a in act}); d=len(pos)
    mx=max(abs(a)+abs(b) for a,b in X)
    sv=2*p**4*mx**6+1;sb=6*p**3*mx**5+1
    # Same ordered moduli as exactV.py. Minimum prefix with a unique signed lift.
    ms=[];M=1;cb=0
    for m in moduli(p,12):
        ms.append(m);M*=m[0]
        if M>sb and not cb:cb=len(ms)
        if M>sv and cb:break
    need(M>sv and cb>0,'insufficient CRT range')
    Mb=math.prod(a[0] for a in ms[:cb]);need(Mb>sb,'derivative range')
    header=' '.join(map(str,[n,*S]))+' '
    pts=' '.join(str(v) for pair in X for v in pair)+'\n'
    y=' '.join(map(str,[d,*pos]))+' '
    def job(i):
        t=time.perf_counter()
        q,w,I,r,L=ms[i]
        payload=' '.join(map(str,[p,q,w,I,r,L]))+' '+header+(y if i<cb else '0 ')+pts
        data=subprocess.run([str(exe)],input=payload.encode(),stdout=subprocess.PIPE,check=True).stdout
        z=np.frombuffer(data,dtype='<u8')
        need(len(z)==n+(2*n*d if i<cb else 0) and np.max(z)<q,'kernel output length or range')
        event(modulus=i+1,derivative=i<cb,kernel_sec=round(time.perf_counter()-t,4))
        return z
    event(stage='modular jobs',moduli=len(ms),derivative_moduli=cb,workers=workers)
    with ThreadPoolExecutor(max_workers=workers) as pool:results=list(pool.map(job,range(len(ms))))
    def coef(m,q):return (m//q)*pow(m//q,-1,q)
    val=[0]*n
    for z,(q,*_) in zip(results,ms):
        cf=coef(M,q)
        val=[(v+cf*int(t))%M for v,t in zip(val,z[:n])]
    val=[v-M if 2*v>M else v for v in val]
    need(all(v%p==0 and abs(v)<=sv//2 for v in val),'value lift')
    # Lift the requested REAL derivative numerator directly. For X real part it
    # is B(+I)+B(-I), and for imaginary part I*(B(+I)-B(-I)). Lift B first
    # (half the raw numerator) to keep exactly the original magnitude bound.
    col={x:i for i,x in enumerate(pos)}
    j=np.array([col[k%p] for k in act]);imag=np.array(act)>=p
    num=np.zeros((n,n),dtype=object)
    for z,(q,w,I,_,_) in zip(results[:cb],ms):
        P,Qm=z[n:].reshape(2,n,d)
        part=np.where(imag,P[:,j].astype('int64')-Qm[:,j].astype('int64'),P[:,j].astype("int64")+Qm[:,j].astype("int64")).astype(np.int64)
        m=pow(2,-1,q);mi=(-pow(2*I,-1,q))%q
        factors=np.where(imag,mi,m).astype(object)
        num+=(part.astype(object)*factors%q)*coef(Mb,q)
    num%=Mb
    num[num>Mb//2]-=Mb
    need(max(abs(num.min()),abs(num.max()))<=sb//2,'Jacobian lift')
    return val,num,len(ms)
def dot_exact(C,J,lib,threads):
    n=C.shape[0];width=60
    need(np.max(np.abs(C.astype(object)).sum(1))<2**(127-width),'integer dot bound')
    fun=lib.product
    fun.argtypes=[ct.c_int,ct.c_int,ct.c_void_p,ct.c_void_p,ct.c_void_p];fun.restype=None
    z=np.zeros((n,n),dtype=object)
    nbits=max(abs(int(J.min())),abs(int(J.max()))).bit_length()
    raw=np.empty((n,n,2),dtype=np.uint64)
    for k in range(nbits//width,-1,-1):
        chunk=J.T>>(width*k)
        if k!=nbits//width:chunk&=(1<<width)-1
        D=np.ascontiguousarray(chunk,dtype=np.int64)
        fun(n,threads,C.ctypes.data,D.ctypes.data,raw.ctypes.data)
        z=(z<<width)+(raw[:,:,1].view(np.int64).astype(object)<<64)+raw[:,:,0].astype(object)
    return z
def check(cert,workers):
    p,K,X,act,S=validate(cert);n=len(S)
    with tempfile.TemporaryDirectory() as folder:
        exe,lib=kernels(folder)
        vals,B,count=compute(exe,p,S,X,act,workers)
        N2=sum(a*a+b*b for a,b in X)
        Fi=[(p+2)*v-3*p*N2**3 for v in vals]
        J=2*(p+2)*B-18*p*N2**2*np.array([X[j%p][j//p] for j in act],dtype=object)
        scale=(p+2)<<(5*K)
        # Correctly rounded float proposals match the stock Fraction conversion.
        inv=np.linalg.inv(np.asarray(J/scale,dtype=np.float64))
        need(np.isfinite(inv).all() and np.abs(inv).max()<4096,'ill-conditioned proposal')
        Ci=np.ascontiguousarray(np.rint(inv*2**50),dtype=np.int64)
        A=Q(int(max(abs(Ci.astype(object)@np.asarray(Fi,dtype=object)))),(p+2)<<(6*K+50))
        cn=Q(int(abs(Ci.astype(object)).sum(1).max()),1<<50)
        event(stage='lifted values and Jacobian',motion=float(A),inverse_norm=float(cn))
        D=dot_exact(Ci,J,lib,workers)
        D[np.diag_indices(n)]-=scale<<50
        defect=Q(int(np.abs(D).sum(1).max()),scale<<50)
    rho=max(4*A*Q(1001,1000),Q(1,2**(K+4)))
    M=Q(max(math.isqrt(a*a+b*b)+1 for a,b in X),2**K)+2*rho
    N=Q(math.isqrt(N2)+1,2**K)+2*n*rho
    H=120*p**4*M**4+180*p*N**4
    variation=cn*H*rho
    margin=Q(1,2)-defect-variation
    full=all(Q(a*a+b*b,4**K)>4*rho**2 for a,b in X)
    need(4*A<=rho and margin>0 and full,'contraction or full support failed')
    event(p=p,PASS=True,margin=float(margin),motion=float(A),defect=float(defect),variation=float(variation),radius=float(rho),equations=n,full_support=full,moduli=count)
if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('certificate',type=Path);ap.add_argument('--workers',type=int,default=min(os.cpu_count() or 2,8))
    args=ap.parse_args()
    need(1<=args.workers<=128,'workers')
    check(json.loads(args.certificate.read_text()),args.workers)
