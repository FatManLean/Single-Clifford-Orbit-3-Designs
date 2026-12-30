"""Integer certificates for the sign at p=1213. Run with Python 3.10+, NumPy and g++."""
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
def verify(exe,second=False):
    p=1213
    require(prime(p),'prime')
    X=json.loads((HERE/('second.json' if second else 'center.json')).read_text())
    f4=[pow(j,4,p) for j in range(p)]
    u=sorted(set(f4));h=len(u)
    ids=[u.index(v) for v in f4]
    w=[ids.count(j) for j in range(h)]
    require(h==304 and w==[1]+[4]*303,'classes')
    require(len(X)==2*h and all(type(t) is int and abs(t)*20<D for t in X),'format')
    m=[X[i]**2+X[h+i]**2 for i in range(h)]
    N=sum(t*k for t,k in zip(m,w))
    require(abs(N-D*D)*10**10<D*D,'norm')
    require(p*sum(t*t*k for t,k in zip(m,w))<5*D**4,'fourth powers')
    tab=roots(p);scale=isqrt(P*P//p)
    start=[(tab[(-v)%p][j]*scale+P//2)//P for j in (0,1) for v in u]
    dist=p*sum(k*(a-b)**2 for a,b,k in zip(X,start,w*2))
    require(10**6*dist<(318 if second else 317)**2*D**2,'distance')
    r=ratios(p);n=len(r)
    require(n==203,'row count')
    data=[p,h,n,1,*ids,*r]
    for tbl in [tab,roots(4096)]:
        for a,b in tbl:data.extend((a,b))
    for i in range(h):data.extend((X[i],X[i+h]))
    out=subprocess.run([str(exe)],text=True,input=' '.join(map(str,data))+'\n',capture_output=True,check=True)
    V=np.array([list(map(int,q.split())) for q in out.stdout.splitlines()],dtype=object)
    require(V.shape==(n,2*h+1),'output shape')
    a=3*(p+2)*D**6
    L=V[:,0]*((p+2)*(D**6>>55))-9*p*N**3
    b=2*(p+2)*D**5
    J=(V[:,1:]*((p+2)*(D**5>>48))-np.array([18*p*N*N*v*t for t,v in zip(X,w*2)],dtype=object))*np.array([2//isqrt(k) for k in w*2],dtype=object)
    require(10**6*sq(L)<a*a and sq(J)<10**4*b*b,'norm bounds')
    # Round to a common denominator to shorten the exact matrix products.
    M=10**15
    J=(J*M+b//2)//b
    L=(L*M+a//2)//a
    require(10**6*sq(L)<M*M and sq(J)<10**4*M*M,"rounded norms")
    G=J@J.T
    I=np.eye(n,dtype=int).astype(object)
    def pd(H,q):
        # H/q positive definite by an exact congruence near the identity
        T=np.linalg.inv(np.linalg.cholesky((H/q).astype(float)))
        C=np.array([[int(round(t*10**9)) for t in row] for row in T],dtype=object)
        Z=C@H@C.T-I*(q*10**18)
        require(10**8*sq(Z)<(q*10**18)**2,'positive definite')
        print('congruence defect <',str(1+isqrt(int(sq(Z))*10**24)//(q*10**18)),'* 10^-12')
    if second:
        pd(10*G-41*I*M*M,10*M*M)
        require(10**12*sq(L)<M*M,'second residual')
        require(30*15*(1213+3)*Q(10001,10000)**4<550000,'coarse Hessian')
        print('PASS   second center   sigma > 2   residual < 0.00000101')
        return J,L
    pd(100*G-611*I*M*M,100*M*M)
    pd((1000*G-I*M*M)*109**2-10**15*np.outer(L,L),1000*M*M*109**2)
    require(2*Q(542,10)*207*Q(109,10**6)<Q(247,100) and p**3<207**4,'sign bound')
    require(Q(318,1000)+2*35*Q(109,10**6)<Q(33,100),'inside ball')
    print('PASS   p = 1213   n = 203   sigma > 2.47   E < 0.000109')
    return J,L
if __name__=='__main__':
    with tempfile.TemporaryDirectory() as work:
        exe=Path(work)/'integer'
        subprocess.run(['g++','-std=c++20','-O3','-fsanitize=undefined','-fno-sanitize-recover=all',str(HERE/'count.cpp'),'-o',str(exe)],check=True)
        verify(exe)
        verify(exe,True)
