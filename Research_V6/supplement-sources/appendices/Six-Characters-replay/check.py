"""Finite independent checks for the modular minor and the enlarged rational Gram matrix."""
from math import isqrt,comb
from collections import Counter
import numpy as np
import sys
def check(ok):
    if not ok: raise ArithmeticError('comparison failed')
def setup(p):
    check(7<=p<=12000 and p%6==1 and all(p%i for i in range(2,isqrt(p)+1)))
    r=(p-1)//6
    T=sorted({pow(s*s+s+1,3,p)*pow(s*(1+s),-2,p)%p for s in range(1,p-1)}-{0})
    check(len(T)==r and 27*pow(4,-1,p)%p in T)
    g=np.full(p,-1,dtype=np.int64)
    eta=np.full(p,-1,dtype=np.int64)
    for i in range(p):
        g[i*(i-1)**2%p]+=1
        if i:eta[i*i%p]=1
    eta[0]=0
    check(min(g)>=-1 and max(g)<=2)
    check(set(T)=={t for t in range(1,p) if g[pow(t,-1,p)]==2 or (4*t-27)%p==0})
    return r,T,g,eta
def minor(p):
    r,T,g,eta=setup(p)
    a=np.arange(1,p)[eta[1:]==1]
    R=g[(np.array([pow(t,-1,p) for t in T])[:,None]*a)%p]
    U=np.array([[pow(int(x),-k,p) for x in a] for k in range(r+1,2*r+1)],dtype=np.int64)
    X=(U@R.T)*pow(3*r,-1,p)%p
    expected=np.array([[(comb(3*k,k)*pow(t,-k,p))%p for t in T] for k in range(r+1,2*r+1)])
    check(np.array_equal(X,expected))
    iso=np.array([(pow(int(x),2*r,p)+pow(int(x),4*r,p))%p for x in a])
    check(np.array_equal((U@iso)*pow(3*r,-1,p)%p,np.eye(r,dtype=int)[-1]))
def verify(p):
    r,T,g,eta=setup(p)
    counts=Counter(pow(t,r,p) for t in T)
    h=max(counts.values())
    k=np.zeros(p,dtype=np.int64)
    Y=np.arange(1,p,dtype=np.int64)
    for x in range(1,p):
        k[x]=np.sum((eta[1:]*g[1:])*g[(Y*x)%p],dtype=np.int64)
    T0=np.array(T,dtype=np.int64)
    Ti=np.array([pow(t,-1,p) for t in T],dtype=np.int64)
    H=k[(T0[:,None]*Ti)%p]*eta[T0,None]
    H+=p*np.eye(r,dtype=np.int64)
    check(np.array_equal(H,H.T))
    B=25*H-6*p*np.eye(r,dtype=np.int64)
    scale=2**21
    R=np.linalg.cholesky(B/(25.*p))*scale
    check(np.all(np.isfinite(R)) and np.max(np.abs(R))<2**26)
    R=np.rint(R).astype(np.int64)
    check(all(sum(int(x)**2 for x in a)<3*scale**2 for a in R))
    Q=R@R.T
    check(4*25*p*scale**2 < 2**63 and np.max(np.abs(B))<=3*25*p)
    E=B*scale**2-(25*p)*Q
    disc=max(sum(abs(int(x)) for x in a) for a in E)
    check(disc*1000 < 25*p*scale**2)
    for i in sorted({0,1,r//2,r-1,T.index(27*pow(4,-1,p)%p)}):
        if i>=r:continue
        test=eta[1:]*g[(Y*Ti[i])%p]
        for j in range(r):
            check(test@g[(Y*Ti[j])%p]==H[i,j]-p*(i==j))
    print(p,r,h,disc,25*p*scale**2,"PASS",flush=True)
if __name__=='__main__':
    for p in range(7,601,6):
        if all(p%i for i in range(2,isqrt(p)+1)):minor(p)
    print("Modular identities checked through 600.",flush=True)
    for p in map(int,sys.argv[1:] or (1303,2539,4297,4327,4339,4357,4441,7759,9973)):verify(p)
