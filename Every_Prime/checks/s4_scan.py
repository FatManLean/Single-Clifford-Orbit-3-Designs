"""The probe of code/core_transfer/probe80.py, run at any prime: the change in the derivative at the lambda = 4/5
state, in Frobenius, fourth-power (S4) and operator norm. The derivative checks are skipped. Floating point, not a proof.
usage: python3 -B s4_scan.py 499 1039 2011 3019 4051 5023"""
import sys
from pathlib import Path as _P
_H=_P(__file__).resolve().parents
sys.path.insert(0,str(_H[1]/'code'/'phase_averages'));sys.path.insert(0,str(_H[1]/'code'/'explicit_correction'))

from mean import setup,optimum
"""Numerical directional diagnostics adapted from the enclosed MIT toolkit."""
import time
start=time.perf_counter()
import os,sys,subprocess,json,math,ctypes as ct
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
here=_H[2]/'Full_Support_1303_2503'/'engine'
sys.path.insert(0,str(here.parent))
from representatives import reps
os.environ['OPENBLAS_NUM_THREADS']='3'
os.environ['MKL_NUM_THREADS']='3'
import numpy as np
import scipy.linalg as la
from scipy.fft import ifft,fft
def event(**kwargs):
    print(json.dumps(dict(elapsed=round(time.perf_counter()-start,4),**kwargs)),flush=True)
def make(p,c,K,workers,steps):
    if not (p>=7 and p%6==1 and all(p%k for k in range(2,math.isqrt(p)+1)) and 0<c<p and 40<=K<=60):raise ValueError('invalid input')
    assert p%24 in (7,19)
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

    assert S[0]==1
    ag[0]=0
    b=fft(ag)[(freq+log[2])%m].conj()/m
    delta=4*m/(p*(p+2))
    N=np.linalg.norm
    f0=delta*np.sqrt(n)
    scale=np.sqrt(p)/f0
    z=-delta*m/(12*p)*b
    K=J[0,:m]+1j*J[0,m:]
    g=N(K)**2
    assert abs(g-36/p*(p-4-1/m+(p-2)**2/(p*m)))<1e-8
    def lift(z):return w*(p*ifft(np.r_[0j,z]))
    def apply(z):return J@np.r_[z.real,z.imag]
    assert N(apply(z)+delta*(1-np.eye(1,n)[0]/2))<1e-9
    assert abs(N(z)**2-(delta*m/(12*p))**2*p*(p-2)/m)<1e-10
    for name,q in [('lambda=4/5',z-0.8*delta/(2*g)*K)]:
        step=lift(q)
        y=w+step
        from construct import candidate
        w2,h2=candidate(p,c,0.8)
        assert N(y-w2-h2)<1e-10
        f=residual(y)
        lin=apply(q)+delta
        print(p,name,*['%.9g'%k for k in (N(step)*np.sqrt(p),scale*N(lin),scale*N(f-lin),scale*N(f),scale*f[0],scale*N(f[1:]),p*N(f))],flush=True)
    pass
    steps=1
    D=jac(y,w,S,p,x,workers)
    H=D-J
    U=H@H.T
    print('change_fro',N(H),'change_S4',N(U)**.5,'change_op',np.sqrt(la.eigvalsh(U)[-1]),flush=True)
    G=D@D.T
    R0=J@J.T
    B=D@J.T
    T=la.solve(R0,B.T,assume_a="pos").T-np.eye(n)
    print('p',p,'sigma0',np.sqrt(la.eigvalsh(R0)[0]),'sigma'+str(steps),np.sqrt(la.eigvalsh(G)[0]),'scaled_sigma'+str(steps),np.sqrt(p*la.eigvalsh(G)[0]),flush=True)
    print('defect op',N(T,2),'fro',N(T),'s4',N(T@T.T)**.5,'sym_min',la.eigvalsh((T+T.T)*.5)[0],'full_change',N(D-J,2),'d'+str(steps),N(y-w)*np.sqrt(p),'e'+str(steps),p**1.5*N(f),flush=True)
    return
    rng=np.random.default_rng(289)
    for _ in range(2):
        z=rng.normal(size=2*m)
        z[:m]=(z[:m]+z[:m][::-1])/2;z[m:]=(z[m:]+z[m:][::-1])/2
        z/=N(z)
        direction=w*(p*ifft(np.r_[0j,z[:m]+1j*z[m:]]))
        t=1e-3
        def slope(t):return (residual(y+t*direction)-residual(y-t*direction))/(2*t)
        diff=N((4*slope(t/2)-slope(t))/3-D@z)
        print('derivative check',diff,flush=True)
        assert diff<1e-6
    if p<200:assert N(jac(w,w,S,p,x,workers)-J)<1e-8
def jac(y,w,S,p,x,workers):
    import ctypes as ct
    F=np.empty((p,p))
    for a in range(0,p,128):
        d=x[a:a+128,None]*((p+1)//2)%p
        F[a:a+128]=p*ifft(y[(x-d)%p]*y[(x+d)%p].conj(),axis=1,workers=workers).real
    H=np.array([k for k in range(1,p) if pow(k,4,p)==1],dtype=np.int32)
    assert max(abs(y-y[x*h%p]).max() for h in H)<1e-11
    A=np.ascontiguousarray(np.unique(np.min([h*x%p for h in H],axis=0)),np.int32)
    mul=[]
    for s in S:
        t=p-s-1;si=pow(s,-1,p);ti=pow(t,-1,p)
        mul.append([s,t,si,si*t%p,ti,ti*s%p])
    mul=np.array(mul,dtype=np.int32);B=np.zeros((len(S),p),complex)
    y=np.ascontiguousarray(y)
    with TemporaryDirectory() as temp:
        so=temp+'/jac.so'
        subprocess.run(['g++','-O3','-march=native','-fopenmp','-shared','-fPIC',str(_H[1]/'code'/'joint_residuals'/'deriv.cpp'),'-l:libfftw3.so.3','-o',so],check=True)
        jacfun=ct.CDLL(so).jac
        jacfun.argtypes=[ct.c_int]*5+[ct.c_void_p]*6
        jacfun.restype=None
        jacfun(p,len(S),len(A),len(H),workers,*[X.ctypes.data for X in (A,H,mul,F,y,B)])
    B-=18*p/(p+2)*np.vdot(y,y).real**2*y.conj()
    C=p*ifft(B*w,axis=1,workers=workers)[:,1:]
    return np.c_[C.real,-C.imag]
print("p mode distance linear nonlinear R repeated other p_norm",flush=True)
for p in sys.argv[1:]:make(int(p),1,52,8,int(os.environ.get("STEPS","3")))
