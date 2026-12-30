"""Optional discovery only, NumPy. Exploit fourth-power symmetry of z."""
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
def find(p,folder):
    P=Reduced(p)
    w=np.exp((-2j*np.pi/p)*P.values)/sqrt(p)
    z=w.copy()
    path=[]; stats=[]
    for k in range(4):
        F,G=P.system(z); h,_,rank,sv=np.linalg.lstsq(G,-F,rcond=1e-9)
        if rank<len(F):raise ValueError((p,k,'rank'))
        if k==0:assert abs(F-4*(p-1)/(p*(p+2))).max()<1e-10
        path.append([int(round(t*2**60)) for t in np.r_[z.real,z.imag]])
        stats.append([float(np.linalg.norm(F)),float(np.linalg.norm(h)),float(sv[-1]),float(np.linalg.norm((z-w)*P.norm)*sqrt(p))])
        z+=(h[:P.h]+1j*h[P.h:])/P.norm
        z/=np.linalg.norm(z*P.norm)
    from matrix import initial,layout
    path[0]=initial(p,layout(p)[0])
    rec=dict(p=p,path=path[:3])
    Path(folder,f'{p}.json').write_text(json.dumps(rec)+'\n')
    return p,stats[2][1]*224*p/stats[2][2],stats[2][3],stats[3][0]
if __name__=='__main__':
    folder=Path(sys.argv[1])
    folder.mkdir(exist_ok=True)
    with ProcessPoolExecutor(int(sys.argv[2])) as pool:
        todo=[pool.submit(find,p,folder) for p in primes(int(sys.argv[3]),int(sys.argv[4])) if not (folder/f'{p}.json').exists()]
        for job in as_completed(todo):print(*job.result(),flush=True)
    records=[json.loads((folder/f'{p}.json').read_text()) for p in primes(int(sys.argv[3]),int(sys.argv[4]))]
    (folder/'inputs.json').write_text(json.dumps(records)+'\n')
