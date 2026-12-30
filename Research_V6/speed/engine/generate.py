"""Generate an even, full-support dyadic candidate. Check with verify.py or verify_exact.py."""
import time
start=time.perf_counter()
import os,sys,subprocess,json,math,ctypes as ct
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'original'))
from representatives import reps
os.environ['OPENBLAS_NUM_THREADS']='3'
os.environ['MKL_NUM_THREADS']='3'
import numpy as np
import scipy.linalg as la
from scipy.fft import ifft,fft
def event(**kwargs):
    print(json.dumps(dict(elapsed=round(time.perf_counter()-start,4),**kwargs)),flush=True)
def make(p,c,K,workers):
    if not (p>=7 and p%6==1 and all(p%k for k in range(2,math.isqrt(p)+1)) and 0<c<p and 40<=K<=60):raise ValueError('invalid input')
    S=reps(p);n=len(S);m=p-1;h=m//2
    x=np.arange(p,dtype=np.int64)
    for t in range(2,p):
        E=np.array([pow(t,k,p) for k in range(m)])
        if np.unique(E).size==m:break
    log=np.zeros(p,dtype=np.int64);log[E]=np.arange(m)
    j4=x*x%p;j4=j4*j4%p
    w=np.exp((-2j*np.pi/p)*(c*j4%p))/np.sqrt(p)
    # Horizontal derivative. Cubic fiber-count Fourier formula from PhaseDesigns, Part II.
    a=m*ifft(np.exp((2j*np.pi/p)*(E*pow(6,-1,p)%p)))
    ag=a**3/p
    freq=log[(2*pow(3*c,-1,p)*j4[1:])%p]
    J=np.empty((n,2*m))
    for i,s in enumerate(S):
        U=(1+s+s*s)%p
        V=-s*(1+s)%p
        M=np.bincount((1+(x**3-U*x)*pow(V,-1,p))%p,minlength=p)
        coeff=ag*fft(M[E])
        coeff[0]=2-p*(3-M[0])
        B=fft(coeff)[freq]/m
        J[i,:m]=B.real*6/p; J[i,m:]=-B.imag*6/p
    # ± frequencies give identical columns.
    Z=np.ascontiguousarray(np.c_[J[:,:h],J[:,m:m+h]])
    R=la.cho_factor(2*(Z@Z.T))
    G=np.zeros((n,p),np.complex128)
    G[:,1:]=J[:,:m]+1j*J[:,m:]
    del J
    mat=w*(p*ifft(G,axis=1,workers=workers))
    del G
    pick=np.r_[np.arange(h+1),np.arange(h+1)+p]
    real=np.asfortranarray(np.c_[mat[:,:h+1].real,mat[:,:h+1].imag])
    del mat
    _,_,pv=la.qr(real,mode='economic',pivoting=True)
    act=sorted(pick[pv[:n]].tolist())
    C=la.inv(real[:,np.searchsorted(pick,act)])
    Cn=float(np.abs(C).sum(1).max())
    event(stage='closed derivative and single pivoted QR',p=p,c=c,Cn=Cn)
    # Cache-local reduction across projective lines. Origin treated analytically.
    u=np.ascontiguousarray(log[S]%h,np.int32);v=np.ascontiguousarray(log[m-np.array(S)]%h,np.int32)
    out=np.empty((p+1,n))
    A=np.empty((p+1,m))
    with TemporaryDirectory() as temp:
        so=temp+'/reduce.so'
        subprocess.run(['gcc','-O3','-fPIC','-shared','-march=native','-fopenmp','-ffp-contract=fast',str(here/'reduce.c'),'-o',so],check=True)
        lib=ct.CDLL(so)
    sums=lib.sums;sums.restype=None;sums.argtypes=[ct.c_int]*2+[ct.c_void_p]*4+[ct.c_int]
    def residual(z):
        # f(-a,-b)=f(a,b) is real for even z. Compute only half the shifts.
        A[p,:h]=ifft(np.abs(z)**2).real[E[:h]]*p
        for i in range(0,h,256):
            ids=E[i:min(h,i+256),None];d=ids*((p+1)//2)%p
            F=ifft(z[(x-d)%p]*z[(x+d)%p].conj(),axis=1,workers=workers).real*p
            A[:p,i:i+len(ids)]=np.take_along_axis(F,x*ids%p,axis=1).T
        A[:,h:]=A[:,:h]
        sums(p,n,u.ctypes.data,v.ctypes.data,A.ctypes.data,out.ctypes.data,workers)
        N2=(z.real.astype(np.longdouble)**2+z.imag.astype(np.longdouble)**2).sum()
        return np.asarray(2*out.sum(axis=0,dtype=np.longdouble)-np.longdouble(2*(p-1))/(p+2)*N2**3,np.float64)
    y=w.copy()
    f=np.full(n,4*(p-1)/(p*(p+2)))
    for it in range(1,15):
        delta=-Z.T@la.cho_solve(R,f)
        z=delta[:h]+1j*delta[h:]
        y+=w*(p*ifft(np.r_[0j,z,z[::-1]]))
        y[h+1:]=y[1:h+1][::-1]
        X=np.rint(np.c_[y.real,y.imag]*2**K).astype(np.int64)
        f=residual((X[:,0]+1j*X[:,1])/2**K)
        movement=float(np.abs(C@f).max())
        Mx=float(np.max(np.hypot(X[:,0],X[:,1]))/2**K)
        est=Cn*(120*p**4*Mx**4+180*p)*4.004*movement
        event(iteration=it,norm=float(la.norm(f)),est_variation=est,motion=movement)
        if est<.20:
            return dict(p=p,K=K,X=X.tolist(),active=act,c=c)
        if la.norm(f)>.1:break
    raise ValueError("no converged proposal for this class")
if __name__=='__main__':
    arg=argparse.ArgumentParser()
    arg.add_argument('p',type=int);arg.add_argument('--phase',type=int,default=1)
    arg.add_argument('--bits',type=int,default=52);arg.add_argument('--threads',type=int,default=min(os.cpu_count() or 2,8))
    arg.add_argument('--out',type=Path,default=Path('.'))
    a=arg.parse_args()
    dest=a.out/f'cert_{a.p}.json'
    if dest.exists():raise FileExistsError(dest)
    cert=make(a.p,a.phase,a.bits,a.threads)
    with dest.open('x') as file:json.dump(cert,file,separators=(',',':'))
    event(candidate=dest.name,requires_exact_verification=True)
