"""Validation by bounds on all Chebyshev coefficients. The linear solve
only proposes a fixed matrix. All acceptance inequalities are rational."""
import os
os.environ['OPENBLAS_NUM_THREADS']='1'
os.environ['MKL_NUM_THREADS']='1'
import numpy as np
from fractions import Fraction as Q
from centers import *
L=1<<26
def up(x,places=16):
    x=Q(x)
    return Q(isqrt((x.numerator*10**(2*places))//x.denominator)+1,10**places)
def rnd(a,b):
    return (a+b//2)//b
def grid(p,X,T,rows,w):
    # pR - rho ||X||^6, and its full geometry Jacobian in Q26
    N=n2(X,w)
    rho=Q(3*p,p+2)+Q(2*(p-1)*(D-T),D*p*(p+2))
    rad=rho*Q(N**2,D**4)
    target=rad*Q(N,D**2)
    A=rad.numerator*6
    B=rad.denominator*D
    J=[];q=[]
    adj=[rnd(A*x*L,B) for x in X]
    for row in rows:
        require(len(row)==len(w)+1,'width')
        q.append(Q(row[0],3*(1<<55))-target)
        J.append([rnd(v,m<<22)-a for v,m,a in zip(row[1:],w,adj,strict=True)])
    require(all(n2(r,w)<(32*L)**2 for r in J),'row bound')
    return np.asarray(J,dtype=np.int64),q
def inverse(mats,w):
    J=np.mean(np.array(mats,dtype=float),axis=0)/L
    b=np.linalg.solve((J*w)@J.T,J)
    rows=[[round(float(x)*L) for x in row] for row in b]
    require(all(n2(r,w)<(3*L)**2 for r in rows),'inverse row bound')
    BT=np.asarray(rows,dtype=np.int64)
    W=BT*np.array(w)
    gram=W@BT.T
    b2=up(Q(sum(int(t)**2 for t in gram.flat),L**4))
    return W,up(b2)
def conv(x,y):
    z=[Q(0)]*(len(x)+len(y)-1)
    for i,a in enumerate(x):
        for j,b in enumerate(y):
            z[i+j]+=a*b
    return z
def envelope(p,n,M,coeffs,w):
    v=[up(Q(n2(row,w),D**2)) for row in coeffs]
    v[0]+=Q('1e-16')
    t=sum(v[1:])*2
    require(t<Q('0.25'),'coefficient size')
    x=[Q(1)]
    for i in range(5):x=conv(x,v)
    b=[p+Q(3*p,p+2)+Q(2*(p-1),p*(p+2)),Q(2*(p-1),p*(p+2))]
    u=conv(x,b)
    return t,up(n)*sum(conv(u,v)[M:]),6*up(n)*sum(u[M:])
def boundF(Y,T):
    M=len(T)
    # Exact cosine transform of Q60 values using Q60 cosines
    U=[[rnd(q.numerator*D,q.denominator) for q in row] for row in Y]
    s=Q(0)
    for j in range(M):
        sq=sum(sum(x*row[j] for x,row in zip(col,T,strict=True))**2 for col in zip(*U,strict=True))
        s+=(1 if j==0 else 2)*up(Q(sq,(D*D*M)**2))
    return s+2*M*Q('1e-10')
def boundJ(Z,T,b,h,n,p):
    M=len(T)
    # Scale matrix entries to Q30 and cosines to Q24 for int64 products
    require(all(max(-int(A.min()),int(A.max()))<16*L**2 for A in Z),'defect scale')
    V=((np.asarray(Z,dtype=np.int64)+(1<<21))>>22).reshape((M,-1))
    C=np.array([[rnd(a,1<<36) for a in row[:M]] for row in T],dtype=np.int64)
    P=C.T@V
    cost=Q(0)
    for j,row in enumerate(P):
        cost+=(1 if j==0 else 2)*up(Q(sum(int(t)**2 for t in row),(M<<54)**2))
    # Grid rounding, cosine rounding and Jacobian evaluation error.
    err=Q(n,1<<31)+Q(16*n,1<<24)+(up(2*p*n)/L+Q('1e-7'))*b
    return cost+2*M*err
def inspect(rec,raw=None):
    p=rec['p']; n=len(ratios(p))
    path,co,T,w=centers(rec)
    M=len(path)
    require(n==p//6+1 and M<=32,'size')
    if raw is None:raw=compute(p,path)
    data=[list(map(int,r.split())) for r in raw.splitlines()]
    require(len(data)==n*M,'height')
    mats=[];Y=[]
    for i,x in enumerate(path):
        A,f=grid(p,x,T[i][1],data[i*n:(i+1)*n],w)
        mats.append(A);Y.append(f)
    W,b=inverse(mats,w)
    Z=[A@W.T-(L*L)*np.eye(n,dtype=np.int64) for A in mats]
    dist,ef,ej=envelope(p,n,M,co,w)
    E=boundF(Y,T)+2*ef
    d=boundJ(Z,T,b,len(w),n,p)+2*b*ej
    H=30*up(n)*(p*(4*up(p)/p+Q(1,p))*(1+up(p)/p)**2+2*(1+up(p)/p)**4)
    H=H.numerator//H.denominator+1
    valid=d<1 and 4*H*b*b*E<(1-d)**2
    R=2*E/(1-d) if d<1 else 1
    dist=up(p)*(dist+b*R)
    valid=valid and dist<Q('0.6')
    margin=(1-d-H*b*b*R)/b
    valid=valid and margin>Q('0.2')
    if p==1033:valid=valid and dist<Q('0.5') and margin>Q('0.45')
    return valid, (p,n,M,b,d,E,ef,ej,H,dist,margin)
def fmt(result):
    ok,r=result
    p,n,m,*a=r
    return ('PASS' if ok else 'FAIL')+' '+str(p)+' '+str(n)+' '+str(m)+' '+' '.join('%.6g'%float(x) for x in a)
