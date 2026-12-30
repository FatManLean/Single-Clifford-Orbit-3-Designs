"""Numerical directional diagnostics adapted from the enclosed MIT toolkit."""
import time
start=time.perf_counter()
import os,sys,subprocess,json,math,ctypes as ct
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
here=Path(__file__).resolve().parents[3]/'Full_Support_1303_2503'/'engine'
sys.path.insert(0,str(here.parent))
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
    for it in range(1,4):
        delta=-Z.T@la.cho_solve(R,f)
        z=delta[:h]+1j*delta[h:]
        old=y.copy();prev=f.copy();y+=w*(p*ifft(np.r_[0j,z,z[::-1]]))
        y[h+1:]=y[1:h+1][::-1]

        f=residual(y)
        dh=y-old
        N=np.linalg.norm
        a=N(dh)/N(prev)

        omega=next(i for i in range(2,p) if (i*i+i+1)%p==0)
        def res(z):
            U=fft(z/w)/p;U[0]=0
            ret=[]
            for v in [[1,1,-2],[1,omega,-1-omega]]:
                V=int(v[1]*v[2])%p
                # count a(a-6q)(a+6q) by projective rays q/a
                # shift sign absorbed by symmetry
                A=(3*c*V*(1-36*(x*x%p)))%p
                A=A[A!=0]
                B=np.bincount(log[A]%3,minlength=3)
                count=3*B[log%3];count[0]=0
                if v[1]==1: value=3*(U*U.conj()*count[2*x%p]).sum().real/p
                else: value=6*(U*U[-omega*x%p]*count[(1-omega)*x%p]).sum().real/p
                ret.append(value)
            return np.array(ret)
        scale=np.sqrt(p)/N(prev)
        print(p,it,'amp d',a,np.sqrt(p)*N(y-w),'res',scale*(res(y-w)-res(old-w)),'actual rows',scale*f[[S.index(1),S.index(min(omega,p-1-omega))]],'total',scale*N(f),flush=True)
        def diag(y):
            g=p*abs(y)**2
            b=ifft(g); b[0]=0
            D=np.array([(b*b[(x*s)%p]*b[(x*(-1-s))%p]).sum().real for s in S])
            C=(6/(p+2))*g.mean()**3-2/p*(g**3).mean()
            return 3*D+C,3*D,C
        d,D,C=map(lambda a,b:a-b,diag(y),diag(old))
        scale=np.sqrt(p)/N(prev)
        print(p,it,'amp d rinf',a,np.sqrt(p)*N(y-w),np.sqrt(p)*max(abs(y-w)),'total,diag,triple,scalar,off',*[scale*N(t) for t in [f,d,D,C*np.ones(n),f-d]],'max b',max(abs(ifft(abs(y)**2*p)[1:]))*p,flush=True)
        if '--split' in sys.argv:
            def parts(q):
                zz=q-w
                U=fft(zz/w)[1:]/p
                j=J@np.r_[U.real,U.imag]
                V0=4*(p-1)/(p*(p+2))
                def two(t):
                    a=residual(w+t*zz)
                    b=residual(w-t*zz)
                    return [(a+b)/2-V0,(a-b)/2-t*j]
                q1,q2=two(1);r1,r2=two(2);s1,_=two(3)
                e6=(s1-6*r1+15*q1)/360
                e4=(r1-4*q1-60*e6)/12
                e5=(r2-8*q2)/24
                return np.array([q1-e4-e6,q2-e5,e4,e5,e6])
            now=parts(y)
            diff=now if it==1 else now-last
            last=now
            print('deg2-6',N(diff,axis=1)*scale,'sanity',N(diff.sum(0)-f)*scale,flush=True)
for p in sys.argv[1:]:
    if p.isdigit():make(int(p),1,52,8)
