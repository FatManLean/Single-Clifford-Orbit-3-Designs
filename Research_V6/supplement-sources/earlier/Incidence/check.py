"""Integer certificates for real even amplitudes. Run with Python 3.10+, NumPy and g++."""
import os
os.environ['OPENBLAS_NUM_THREADS']='1'
import numpy as np
from math import isqrt
from pathlib import Path
from fractions import Fraction as Q
import tempfile,json,subprocess,sys
from itertools import permutations
from functools import lru_cache
HERE=Path(__file__).resolve().parent
D=1<<60
P=10**40
def require(test,what):
    if not test:raise ValueError(what)
def ratios(p):
    return [s for s in range(1,p-1) if all(s<=b*pow(a,-1,p)%p for a,b,_ in permutations((1,s,-1-s)))]
def prime(p):
    return p>1 and all(p%k for k in range(2,isqrt(p)+1))
@lru_cache(None)
def roots(p):
    atan=lambda m:sum(((-1)**k*P)//((2*k+1)*m**(2*k+1)) for k in range(40))
    tau=32*atan(5)-8*atan(239)
    table=[]
    for j in range(p):
        t=tau*(j if 2*j<p else j-p)
        a,b=P,0
        for k in range(70,0,-1):
            a,b=P+(-b*t)//(k*p*P),a*t//(k*p*P)
        table.append(((a*D+P//2)//P,(b*D+P//2)//P))
    return table
def sq(z):return (z*z).sum()
def verify(p,rec,exe):
    require(541<=p<=1201 and p%6==1 and prime(p),'dimension')
    g,k,x=rec
    require(k in (2,4) and (p-1)%k==0,"subgroup")
    h=(p-1)//k+1
    require({pow(g,j,p) for j in range(p-1)}==set(range(1,p)),'generator')
    n=p//6+1
    require(len(x)==h and all(type(i) is int and 0<abs(i)<D//2 for i in x),'chart')
    w=[1]+[k]*(h-1)
    N=sum(v*b*b for v,b in zip(w,x))
    require(abs(N-D*D)*10**6<D*D,'norm')
    m=x.copy()
    m=[a*a for a in m]
    require(p*sum(a*a*b for a,b in zip(m,w))<5*D**4,'fourth powers')
    ids=[0]*p
    for j in range(p-1):ids[pow(g,j,p)]=1+j%(h-1)
    r=ratios(p)
    require(len(r)==n,'rows')
    data=[p,h,n,1,*ids,*r]
    for tbl in [roots(p),roots(1<<(2*p-2).bit_length())]:
        for a,b in tbl:data.extend((a,b))
    for i in range(h):data.extend((x[i],0))
    out=subprocess.run([str(exe)],text=True,input=' '.join(map(str,data))+'\n',capture_output=True,check=True)
    V=np.array([list(map(int,q.split())) for q in out.stdout.splitlines()],dtype=object)
    require(V.shape==(n,2*h+1),'output shape')
    # Homogeneous sextics, value denominator a, derivative denominator b
    a=3*(p+2)*D**6
    L=V[:,0]*((p+2)*(D**6>>55))-9*p*N**3
    b=(p+2)*D**5
    J=V[:,1:h+1]*((p+2)*(D**5>>48))-np.array([18*p*N*N*v*t for t,v in zip(x,w)],dtype=object)
    # Work in unscaled class coordinates, lift has norm sqrt(k).
    unit=10**11
    B=np.rint(np.linalg.pinv((J/b).astype(float))*unit).astype('int64').astype(object)
    I=np.eye(n,dtype=int).astype(object)
    Z=I*unit*b-J@B
    # upper bounds for the inverse norm, right-inverse defect and residual
    def rootup(v,d,m):
        return Q(isqrt(int(v)*m*m//(d*d))+1,m)
    beta=rootup(sq(B),unit,100)
    eta=rootup(sq(Z),unit*b,10**8)+beta*Q(1,10**6)
    E=rootup(sq(L),a,10**14)+Q(1,10**11)
    H=540000
    # residual space correction v with parameter increment Bv
    R0=2*E
    contraction=eta+H*beta**2*R0
    require(contraction<Q(1,2),'contraction '+str(float(contraction)))
    require(beta*R0<Q(1,10**6) and beta*R0*D<min(map(abs,x)),'displacement')
    print('PASS',p,n,'|B|',float(beta),'E',float(E),'contraction',float(contraction),'parameter radius',float(beta*R0),flush=True)
if __name__=='__main__':
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'count'
        subprocess.run(['g++','-std=c++20','-O3',str(HERE/'count.cpp'),'-o',str(exe)],check=True)
        for p,data in json.loads((HERE/'centers.json').read_text()).items():
            if len(sys.argv)==1 or p in sys.argv[1:]:verify(int(p),data,exe)
