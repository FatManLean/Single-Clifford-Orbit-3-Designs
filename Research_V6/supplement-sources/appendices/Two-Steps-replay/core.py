"""Integer replay for the two-step experiment. Python 3.10+, NumPy, g++."""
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
def evaluate(exe,p,prefix):
    require(prime(p) and 1300<=p<=1500 and p%6==1,'prime')
    X=json.loads((HERE/(prefix+'%d.json'%p)).read_text())
    f4=[pow(j,4,p) for j in range(p)]
    u=sorted(set(f4));h=len(u)
    ids=[u.index(v) for v in f4]
    w=[ids.count(j) for j in range(h)]
    require(w[0]==1 and set(w[1:]) in ({2},{4}),'classes')
    require(len(X)==2*h and all(type(t) is int and abs(t)*20<D for t in X),'format')
    m=[X[i]**2+X[h+i]**2 for i in range(h)]
    N=sum(t*k for t,k in zip(m,w))
    require(99*D*D<100*N<=100*D*D,'norm')
    require(p*sum(t*t*k for t,k in zip(m,w))<5*D**4,'fourth powers')
    r=ratios(p);n=len(r)
    require(n==(p+5)//6,'row count')
    data=[p,h,n,1,*ids,*r]
    for tbl in [roots(p),roots(4096)]:
        for a,b in tbl:data.extend((a,b))
    for i in range(h):data.extend((X[i],X[i+h]))
    print(p,prefix,'integer evaluation',flush=True)
    out=subprocess.run([str(exe)],text=True,input=' '.join(map(str,data))+'\n',stdout=subprocess.PIPE,check=True)
    V=np.array([list(map(int,q.split())) for q in out.stdout.splitlines()],dtype=object)
    require(V.shape==(n,2*h+1),'output shape')
    a=3*(p+2)*D**6
    L=V[:,0]*((p+2)*(D**6>>55))-9*p*N**3
    b=2*(p+2)*D**5
    J=(V[:,1:]*((p+2)*(D**5>>48))-np.array([18*p*N*N*v*t for t,v in zip(X,w*2)],dtype=object))*np.array([2 if k==1 else 1 for k in w*2],dtype=object)
    M=10**11
    J=(J*M+b//2)//b
    V0=10**15
    L=(L*V0+a//2)//a
    if prefix=="y":return J,L
    G=J@J.T
    I=np.eye(n,dtype=int).astype(object)
    T=np.linalg.inv(np.linalg.cholesky((G/(M*M)).astype(float)))
    q=10**9
    C=np.array([[int(round(t*q)) for t in row] for row in T],dtype=object)
    Z=C@G@C.T-I*(q*M)**2
    require(10**8*sq(Z)<(q*M)**4,'congruence')
    require(sq(C)<100*q*q,'C norm')
    # The inverse of the true full Gram is bounded above by C^t C / 0.94.
    def up(v):
        return Q(isqrt(v.numerator*10**40//v.denominator)+1,10**20)
    U=up(Q(int(sq(C.T@C)),q**4))/Q('0.94')
    e=up(Q(int(sq(C@L)),(q*V0)**2))+Q(5,10**9)
    E2=e**2/Q('0.94')
    R=4*(31*(p+3))**2*n*E2*U
    print(p,'U,E,score,raw',*(float(t) for t in (U,up(E2),R,up(Q(int(sq(L)),V0**2)))),flush=True)
    require(R<Q(2,3),'Newton comparison')
    import moment
    moment.check(p,U,up(E2))
    print(p,'PASS',flush=True)
    return J,L
