"""Numerical exploration of Section 12. This script is not a proof."""
import os
os.environ['OPENBLAS_NUM_THREADS']='1'
import sys,time
from itertools import permutations
import numpy as np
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

def stats(p,c,steps=3):
 m=Reduced(p);h=m.h;n=len(m.s)
 z=np.exp((-2j*np.pi/p)*((c*m.values)%p))/np.sqrt(p)
 w=np.r_[z.real,z.imag]*np.tile(m.norm,2);y=w.copy()
 for k in range(steps+1):
    f,D=m.system((y[:h]+1j*y[h:])/m.norm)
    B=np.linalg.inv(D@D.T+np.eye(n)/p**2)
    a=f@B@f
    S=1.25*p*np.dot(y-w,y-w)+40*p*a+(4.*p**-4+268.**4*p**3*a*a)*np.sum(B*B)
    if k>=2:print(p,c,k,'S',S,'dist',np.linalg.norm(y-w)*np.sqrt(p),'a',a,'trace',np.sum(B*B),flush=True)
    y-=D.T@(B@f)
 return S
if __name__=='__main__':
 p=int(sys.argv[1]) if len(sys.argv)>1 else 1213
 if p<7 or p%6!=1 or any(p%i==0 for i in range(2,int(np.sqrt(p))+1)):
    raise ValueError('Use a prime congruent to 1 modulo 6.')
 # Support the diagnostic range only. The unrestricted argument is in the paper.
 if p>4096: raise ValueError('Numerical script limited to 4096.')
 H={sgn*pow(a,4,p)%p for sgn in [1,-1] for a in range(1,p)}
 seen=set()
 values=[]
 for c in range(1,p):
    if c in seen:continue
    seen.update(c*a%p for a in H)
    values.append(stats(p,c))
 print('M (floating point only)',np.mean([(1-s)/(1+s)**3 for s in values]))
