"""Optional numerical path proposal. Never used to decide a proof bound."""
import os
os.environ["OPENBLAS_NUM_THREADS"]="1"
from math import isqrt,sqrt
from itertools import permutations
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor,as_completed
import numpy as np, json,sys
def primes(a,b):
    return [p for p in range(a,b+1) if p%3==1 and all(p%d for d in range(2,isqrt(p)+1))]
def reps(p):
    seen=set()
    for s in range(1,p-1):
        if s in seen:continue
        yield s
        seen.update(b*pow(a,-1,p)%p for a,b,c in permutations((1,s,-1-s)))
class Reduced:
    def __init__(self,p):
        self.p=p
        self.s=list(reps(p))
        x=np.arange(p,dtype=np.int64)
        self.x=x
        self.values,self.sh,self.id,self.count=np.unique(x**4%p,return_index=True,return_inverse=True,return_counts=True)
        self.norm=np.sqrt(self.count)
        self.h=len(self.sh)
        a=self.sh[:,None]; b=x[None,:]
        self.idx=self.id[(a+b)%p]
        self.phase=np.exp((2j*np.pi/p)*(a*b*((p+1)//2)%p))
        # f(r*a,b)=f(a,r*b) for r^4=1. At a=0 simply use b itself.
        inv=np.array([pow(int(t),-1,p) if t else 0 for t in self.sh])
        self.mul=np.empty((p,self.h),dtype=np.int32)
        self.ridx=np.empty((p,self.h),dtype=np.int32)
        for t in range(1,p):
            col=self.sh*t%p
            i=self.id[col]
            self.ridx[t]=i
            self.mul[t]=t*(col*inv[i]%p)%p
            self.mul[t,0]=t
        self.lookup=((x[:,None]*x[None,:])%p).astype(np.int32)
    def system(self,z):
        p=self.p
        acc=z.conj()[self.idx]
        f=((p*np.fft.ifft(z[self.id][None,:]*acc,axis=1))*self.phase).real
        a=np.arange(self.h)
        def scaled(s):
            return f[self.ridx[s,:,None],self.lookup[self.mul[s]]]
        R=[];G=[]
        terms=f*self.count[:,None]/3
        for s in self.s:
            t=p-1-s; u=pow(s,-1,p); v=pow(t,-1,p)
            g=scaled(s)*scaled(t)+scaled(u)*scaled(t*u%p)+scaled(v)*scaled(s*v%p)
            R.append(np.einsum('ij,ij->',terms,g))
            q=2*p*np.fft.ifft(g*self.phase,axis=1)
            v=np.einsum('i,ij,ij->j',self.count,q,acc)
            G.append((np.bincount(self.id,v.real)+1j*np.bincount(self.id,v.imag))/self.norm)
        n=np.sum(self.count*abs(z)**2)
        G=np.asarray(G)-6*(3*p/(p+2))*n**2*z.conj()*self.norm
        return np.array(R)-3*p/(p+2)*n**3,np.column_stack((G.real,-G.imag))
def findpath(p):
 m=Reduced(p); h=m.h
 z=np.exp(-2j*np.pi/p*m.values)*m.norm/sqrt(p)
 w=np.r_[z.real,z.imag]
 delta=4*(p-1)/(p*(p+2))
 def ev(x,t):
    f,J=m.system((x[:h]+1j*x[h:])/m.norm)
    n=x@x;c=delta*(1-t)
    return f-c*n**3,J-(6*c*n**2*x)[None,:]
 f,G=ev(w,0)
 B=G.T@np.linalg.inv(G@G.T)
 init=lambda t:w-(B@np.ones(len(f)))*t*delta
 d=5
 xs=(1-np.cos(np.pi*np.arange(d+1)/d))/2
 res=[None]*(d+1);res[0]=w
 mins=np.linalg.svd(G,compute_uv=False)[-1];dev=0;ss=[]
 for i in [5,2,4,1,3]:
    t=xs[i]
    ix=[j for j,v in enumerate(res) if v is not None]
    if len(ix)==1:x=init(t)
    else:
        x=0
        for j in ix:x=x+res[j]*np.prod([(t-xs[k])/(xs[j]-xs[k]) for k in ix if k!=j])
    for k in range(5):
        f,J=ev(x,t)
        if np.linalg.norm(f)<1.e-11:break
        x=x-B@np.linalg.solve(J@B,f)
    ss.append(k)
    dev=max(dev,np.linalg.svd((J-G)@B,compute_uv=False)[0])
    mins=min(mins,np.linalg.svd(J,compute_uv=False)[-1])
    res[i]=x
 P=np.polynomial.chebyshev.chebfit(xs*2-1,np.array(res)-w,d)
 from matrix import D
 a=P[1:]/np.tile(m.norm,2)
 return dict(p=p,a=[[int(round(v*D)) for v in row] for row in a])
if __name__=='__main__':
    p=int(sys.argv[1])
    if p not in primes(7,1099):raise ValueError(p)
    print(json.dumps(findpath(p)))
