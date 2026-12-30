"""Exact finite checks for the reduction. Integer arrays and SymPy rational arithmetic.
The only floating operation affecting any witness is a Cholesky proposal. An integer
residual test decides acceptance independently. Run with assertions enabled.
"""
import sys,math
import numpy as np
import sympy as sp
from itertools import permutations
from sympy import Matrix as Mat, Rational as Q
if not __debug__:raise RuntimeError("run without -O")
def pos(M):
    """Sylvester criterion via symmetric Gaussian elimination."""
    assert M==M.T
    while M.rows:
        if M[0,0]<=0:return False
        M=M[1:,1:]-M[1:,0]*M[0,1:]/M[0,0]
    return True
def matmul(a,b):
    assert a.dtype==b.dtype==np.int64
    assert int(abs(a).max())*int(abs(b).max())*a.shape[1]<2**63
    return a@b
def check_lower(A,p):
    # A = p*core. Target 11/50, shift 1/100 for a diagonal-dominance witness.
    n=len(A);s=2**22
    L=np.rint(s*np.linalg.cholesky(A/p-.23*np.eye(n))).astype(np.int64)
    B=matmul(L,L.T)
    gap=min(int(A[i,i])*50*s*s-11*p*s*s-50*p*int(B[i,i])-
          sum(abs(int(x)*50*s*s-50*p*int(y)) for j,(x,y) in enumerate(zip(A[i],B[i])) if i!=j)
          for i in range(n))
    assert gap>0
    return gap*10**6//(50*p*s*s)
def build(p):
    assert 7<=p<=6000 and p%6==1 and all(p%i for i in range(2,math.isqrt(p)+1))
    X=np.arange(p,dtype=np.int64);m=p-1
    e=next(i for i in range(2,p) if len({pow(i,j,p) for j in range(m)})==m)
    E=np.array([pow(e,j,p) for j in range(m)])
    log=np.zeros(p,int);log[E]=np.arange(m)
    N=np.bincount(X*(X-1)**2%p,minlength=p)
    g=N[E]-1;eta=(-1)**np.arange(m)
    # Adjacent windows are cyclic shifts. Products bounded by 4*m.
    k=np.correlate(np.r_[g,g[:-1]],eta*g,'valid')
    assert len(k)==m and np.array_equal(k,eta*k[(-np.arange(m))%m])
    assert k[0]==-2-eta[log[3]]
    S=set(range(1,p-1));labels=[]
    while S:
        s=min(S)
        orbit={b*pow(a,-1,p)%p for a,b in permutations((1,s,-1-s),2)}
        labels.append((len(orbit),s));S-=orbit
    labels.sort(reverse=True)
    M=[];T=[]
    for _,s in labels:
        v=(-s*(1+s))%p;u=(1-v)%p;iv=pow(v,-1,p)
        T.append(pow(u,3,p)*iv**2%p)
        M.append(np.bincount((1+((X**3-u*X)%p)*iv)%p,minlength=p))
    assert set(T[:-2])=={pow(i,-1,p) for i in range(1,p) if N[i]==3}
    assert T[-2:]==[27*pow(4,-1,p)%p,0]
    # independent count version of p^2 * G. int16 is safe by 4*p < 32768.
    R=np.array(M,dtype=np.int16)-1
    assert abs(R).max()<=2 and 4*p<32768
    r=R[:,0].astype(np.int64);b=2-p*(2-r)
    h=np.outer(b,b)-p*p*np.outer(r,r)
    assert (h%m==0).all()
    G=p*(R@R.T).astype(np.int64)+h//m
    L=log[T[:-2]]; n=len(L)
    core=p*np.eye(n,dtype=np.int64)+eta[L,None]*k[(L[:,None]-L)%m]
    U=np.stack([np.ones(n,dtype=np.int64),eta[L],np.array([2,-1,-1])[L%3],np.array([0,1,-1])[L%3]],axis=1)
    C=np.array([[-8*p-8,2*p,0,0],[2*p,0,0,0],[0,0,-p,0],[0,0,0,-3*p]],dtype=np.int64)
    assert np.array_equal(2*(G[:-2,:-2]-p*core),U@C@U.T)
    if p>=5023:assert len(set(L%6))==6
    # Independent affine and infinity counts in the curve identity.
    f=X*(X*X-1)%p; freq=np.bincount(f,minlength=p)
    for i in (range(1,m) if p<200 else [1,2,3,4,m//2,m-1]):
        r=int(E[i]);pts=int(freq[(r*X**3-X)%p].sum())+(3 if i%3==0 else 0)
        assert k[i]==pts-p-2-eta[i]
    return core,G,U,C
def transfer(p,core,G,U,C):
    # W=[U, p^2 B], so the second block of the Schur coefficient scales by p^-4.
    X=np.column_stack((U,G[:-2,-2:]))
    Y=matmul(core,X);Z=matmul(core,Y)
    L=[Mat(q.tolist())/p**i for i,q in enumerate([X,Y,Z])]
    M=[L[j//2].T*L[(j+1)//2] for j in range(5)]
    assert M[2]==L[0].T*L[2]
    def test(a,b,k):
        D=Mat(G[-2:,-2:].tolist())/p**2-b*sp.eye(2)
        assert pos(D)
        K=sp.diag(Mat(C.tolist())/(2*p*p),-D.inv()/p**4)
        F=Mat.vstack(*[M[i+1]-a*M[i] for i in range(k)])
        R=Mat.vstack(*[Mat.hstack(*[M[i+j+2]-(a+b)*M[i+j+1]+a*b*M[i+j] for j in range(k)]) for i in range(k)])
        assert pos(R)
        H=(M[0]-F.T*R.inv()*F)/(a-b)
        assert pos(H)
        # Lower bound in hundredths for min eigenvalue of I + H^(1/2) K H^(1/2)
        P=H.inv()
        lo,hi=-100,100
        assert pos(2*P+K)
        while hi-lo>1:
            mid=(lo+hi)//2
            if pos((1-Q(mid,100))*P+K):lo=mid
            else:hi=mid
        return lo
    return test(Q(22,100),Q(16,100),1),test(Q(18,100),Q(16,100),2)
if __name__=='__main__':
    for p in range(7,500,6):
        if all(p%i for i in range(2,math.isqrt(p)+1)):build(p)
    print('small split primes below 500 passed')
    print('p core_slack_ppm margin2_percent margin4_percent')
    for p in map(int,sys.argv[1:]):
        assert p%24 in (7,19)
        core,G,U,C=build(p)
        gap=check_lower(core,p)
        m1,m2=transfer(p,core,G,U,C)
        assert m1>0 and m2>0
        print(p,gap,m1,m2,flush=True)
