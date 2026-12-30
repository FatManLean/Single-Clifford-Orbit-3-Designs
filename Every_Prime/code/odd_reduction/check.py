"""Part M. Every pass/fail decision is made over integers or rationals."""
import ctypes, json, math, os, subprocess, sys, tempfile
from pathlib import Path
from fractions import Fraction as R
from math import comb
import numpy as np
HERE=Path(__file__).resolve().parent
DY=2**20
DT=2**32
T=10**16
def require(test,what):
    if not test: raise ArithmeticError(what)
def sqrtup(x):
    x=R(x)
    return R(math.isqrt(x.numerator*T*T//x.denominator)+1,T)
def ceilq(x):
    return R(math.ceil(x*T),T)
def sq(A):
    return sum(x*x for x in A.flat)
def fro(A):
    return sqrtup(sq(A))
def op(A):
    # induced 2-norm via the infinity norm of the smaller Gram matrix
    H=A.T@A if A.shape[0]>=A.shape[1] else A@A.T
    return sqrtup(max(sum(abs(a) for a in r) for r in H))
def eye(n):return np.eye(n,dtype=object)
def inv(A):
    m=len(A)
    B=np.c_[A,eye(m)]
    for i in range(m):
        j=next(h for h in range(i,m) if B[h,i]!=0)
        B[[j,i]]=B[[i,j]]
        B[i]*=R(1,B[i,i])
        for j in range(m):
            if i!=j:B[j]-=B[j,i]*B[i]
    return B[:,m:]
def reps(p):
    from itertools import permutations
    return [s for s in range(1,p-1) if s==min(b*pow(a,-1,p)%p for a,b,c in permutations((1,s,p-1-s)))]
def build(folder):
    lib=Path(folder)/'grad.so'
    subprocess.run(['g++','-O3','-std=c++17','-fPIC','-fopenmp','-shared',str(HERE/'grad.cpp'),'-o',str(lib)],check=True)
    obj=ctypes.CDLL(str(lib))
    g=obj.gradient
    g.h=obj.hessian
    g.argtypes=[ctypes.c_int,ctypes.c_int]+[ctypes.c_void_p]*3
    g.restype=None
    g.h.argtypes=g.argtypes;g.h.restype=None
    return g
def gradient(p,S,x,g):
    # x is an integer vector with implicit divisor DY
    b=max(abs(x[i])+abs(x[p+i]) for i in range(p))
    require(b<2**30 and 6*p*p*b**5 < 2**127,'integer size')
    n=len(S)
    a=np.array(S,dtype=np.int64);u=np.array(x,dtype=np.int64)
    out=np.empty((n,2*p,2),dtype=np.uint64)
    g(p,n,a.ctypes.data,u.ctypes.data,out.ctypes.data)
    lo,hi=out[:,:,0].astype(object),out[:,:,1].view(np.int64).astype(object)
    un=lo+hi*2**64
    return (p+2)*p*un-18*p*sq(x)**2*x  # divisor (p+2) DY^5
def even_bound(p,S,y,E,J0,grad):
    b=max(abs(y[i])+abs(y[p+i]) for i in range(p))
    require(b<2**30 and 30*p**3*b**4<2**127,'Hessian size')
    n=len(S)
    a=np.array(S,dtype=np.int64);u=np.array(y,dtype=np.int64)
    out=np.empty((n,2*p,2*p,2),dtype=np.uint64)
    grad.h(p,n,a.ctypes.data,u.ctypes.data,out.ctypes.data)
    H=out[:,:,:,0].astype(object)+out[:,:,:,1].view(np.int64).astype(object)*2**64
    s=sq(y)
    H=(p+2)*p*H-18*p*s*(s*eye(2*p)+4*np.outer(y,y))
    require((H@y==5*J0).all(),'Euler Hessian')
    return fro(E.T@H@E)/(2*(p+2)*DY**4*DT**2)
def coefficients(vals,grid):
    d=len(grid)-1
    M=inv(np.array([[a**(d-i)*b**i for i in range(d+1)] for a,b in grid],dtype=object))
    return [sum(c*v for c,v in zip(row,vals)) for row in M]
def tensor(C):
    d=len(C)-1
    return sqrtup(sum(sq(x)*R(1,comb(d,i)) for i,x in enumerate(C)))
def check(data,grad,details=False):
    p=data['p']
    require(19<=p<=251 and p%3==1 and all(p%i for i in range(2,math.isqrt(p)+1)),'prime')
    S=reps(p);n=len(S);m=n-2
    require(6*n==p+5,'row count')
    y,Z,E,G,L=[np.array(data[k],dtype=object) for k in ('y','Z','E','G','L')]
    for A,shape in zip([y,Z,E,G,L],[(2*p,),(2*p,6),(2*p,m),(m,n),(2,n)]):
        require(A.shape==shape and all(type(x) is int for x in A.flat),'format')
    P=[base+(-i)%p for base in (0,p) for i in range(p)]
    require((y[P]==y).all() and (E[P]==E).all() and (Z[P]==-Z).all(),'parity')
    # Full output change must be nonsingular. Prove via modular row reduction.
    C=np.vstack((G,L))%1000000007
    for i in range(n):
        j=next(j for j in range(i,n) if C[j,i])
        C[[i,j]]=C[[j,i]]
        C[i]=(C[i]*pow(C[i,i],-1,1000000007))%1000000007
        for j in range(i+1,n):C[j]=(C[j]-C[j,i]*C[i])%1000000007
    G=G*R(1,DT);L=L*R(1,DT)
    def J(x):return gradient(p,S,x,grad)
    J0=J(y);den=(p+2)*DY**5
    F=(J0@y)*R(1,6*den*DY)
    D=(J0@E)*R(1,den*DT)
    grid=[(1,0),(0,1),(1,1),(1,-1),(1,2)]
    sixgrid=grid+[(2,1),(1,-2)]
    F6=[(J(v)@v)*R(1,6*den*DY) for v in [Z[:,:2]@np.array(t,dtype=object) for t in sixgrid]]
    F6=coefficients(F6,sixgrid)
    hcols=[];F2=[];F4=[];D2=[];D4=[]
    for i in range(9):
        v=Z[:,i] if i<6 else Z[:,:2]@np.array(grid[i-4],dtype=object)
        j1=J(y+v);j2=J(y+2*v)
        if i<6:
            j5=J(v)
            hcols.append(((8*j1-j2+24*j5)@Z)*R(1,6*den*DY))
        if 2<=i<6:continue
        # Restrict even gradients to y or E. Odd terms vanish there.
        a=16*j1-j2-15*J0;b=j2-4*j1+3*J0
        F4.append((b@y)*R(1,24*den*DY))
        D4.append((b@E)*R(1,12*den*DT))
        if len(F2)<3:
            F2.append((a@y)*R(1,48*den*DY))
            D2.append((a@E)*R(1,12*den*DT))
    F2=coefficients(F2,grid[:3]);F4=coefficients(F4,grid)
    D2=coefficients(D2,grid[:3]);D4=coefficients(D4,grid)
    H=np.stack(hcols,axis=1)
    require((H==H.transpose(0,2,1)).all(),'mixed partials')
    require((H[:,0,0]==2*F2[0]).all() and (H[:,0,1]==F2[1]).all() and (H[:,1,1]==2*F2[2]).all(),'Euler extraction')
    target=np.array([[1,0],[0,2],[-1,0]],dtype=object)
    model=np.stack([np.kron(eye(3),B) for B in [np.diag([1,-1]).astype(object),np.array([[0,1],[1,0]],dtype=object)]])
    qerr=fro((L@H.reshape(n,36)).reshape(2,6,6)*R(1,2)-model)
    Y=fro(y)/DY;A=op(E)/DT;Z2=op(Z[:,:2])/DY;Z6=op(Z)/DY
    K=(p+3)*sqrtup(n);g=op(G);l=op(L)
    a=fro(G@F);e=fro(L@F)
    d=op(G@D-eye(m));f=op(L@D)
    def terms(U,weak):
        C=[U@c for c in F2]
        if weak:C=[x-v for x,v in zip(C,target)]
        return [tensor(C)]+[tensor([U@c for c in t]) for t in [F4,D2,D4,F6]]
    gc=terms(G,False);lc=terms(L,True)
    # Contraction to an exact strong center and transport of the Hessian.
    rho=2*a
    h=30*K*(Y+A*rho)**4
    kap=d+g*h*A*A*rho
    require(kap<R(1,2),'center')
    dl=(f+l*h*A*A*rho)*g/(1-kap)
    loss=qerr+dl*fro(H)*R(1,2)+(l+dl)*60*K*(Y+A*rho)**3*A*rho*Z6**2
    margin=2*(1-loss)/Z6**2
    require(loss<1,'Schur curvature')
    require(sq(L@F)>(f*rho+l*h*A*A*rho**2/2)**2,'nonzero weak residual after strong solve')
    # Product of a strong ball and a two-dimensional odd disk. t=r^2.
    even=even_bound(p,S,y,E,J0,grad) if p in (37,61,73) else None
    def cost(U,c,dr,t,b):
        raw=K*(15*(sqrtup(Y*Y+Z2*Z2*t)+A*b)**4*A*A*b*b)
        if even is not None:
            zsq=Z2*Z2*t;v=Y+A*b
            raw=b*b*(even+15*K*A*A*(v**4-Y**4+6*v*v*zsq+zsq*zsq))
        return c[0]*t+c[1]*t*t+c[4]*t**3+(dr+c[2]*t+c[3]*t*t)*b+U*raw
    if details: print(p,'e a d f loss m',*[float(x) for x in (e,a,d,f,loss,margin)],'g l',float(g),float(l),'coeff',*[float(x) for x in gc+lc])
    for j in (125,110,105,102,101,1005):
        t=ceilq(e*R(j,100 if j<1000 else 1000))
        b=ceilq((a+cost(g,gc,d,t,0))*R(3,2))
        for _ in range(10):
            alpha=a+cost(g,gc,d,t,b);beta=e+cost(l,lc,f,t,b)
            if details and j in (125,105):print("trial",p,j,float(b),float(alpha/b),float(beta/t))
            if alpha<b and beta<t and sq(y)>DY**2*(A*b)**2:
                print('%3d  %.7g  %.7g  %.7g  %.6f  %.6f  %.6f  %.6f  PASS'%(p,e,t,b,alpha/b,beta/t,loss,margin),flush=True)
                return
            if beta>=t or alpha>=b*3:break
            b=ceilq(R(11,10)*alpha)
    raise ArithmeticError('winding bounds')
if __name__=='__main__':
    with tempfile.TemporaryDirectory() as tmp:
        grad=build(tmp)
        for p in map(int,sys.argv[1:] or sorted(int(f.stem) for f in (HERE/'data').glob('*.json'))):
            data=json.loads((HERE/'data'/('%d.json'%p)).read_text())
            require(p==data['p'],'filename')
            check(data,grad,os.getenv('DETAILS'))
