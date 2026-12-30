"""Signed degree on cube boundaries in dimensions 7, 13 and 19."""
from itertools import permutations, product
from math import comb
import numpy as np
from pathlib import Path
import json
def require(ok,msg):
    if not ok:raise ArithmeticError(msg)
def sextics():
    p=19
    g=2
    ids=[0]*p
    require(len(set(pow(g,i,p) for i in range(18)))==18,'generator')
    for i in range(18):ids[pow(g,i,p)]=1+i%3
    ratios=[s for s in range(1,18) if all(s<=j*pow(i,-1,p)%p for i,j,_ in permutations((1,s,-1-s)))]
    A=np.zeros((4,7,7,7,7),dtype=object)
    for u,s in enumerate(ratios):
        for i,j,a in product(range(p),repeat=3):
            l=(i+s*j+(1+s+s*s)*a)*pow(1+s,-1,p)%p
            I=[ids[q%p] for q in (i,j,l,i+a,j+s*a,l-(s+1)*a)]
            A[(u,)+tuple(I.count(k) for k in range(4))]+=21
        for I in product(range(4),repeat=3):
            A[(u,)+tuple(2*I.count(k) for k in range(4))]-=3*6**(3-I.count(0))
    return A
# Multiply by 60, the lcm of the binomial coefficients of order 6.
def bernstein():
    return np.array([[sum((-1)**(k-j)*2**j*comb(k,j)*comb(i,j)*(60//comb(6,j))
                   for j in range(min(k,i)+1)) for k in range(7)] for i in range(7)],dtype=object)
LEFT=np.array([[2**(6-i)*comb(i,j) for j in range(7)] for i in range(7)],dtype=object)
RIGHT=LEFT[::-1,::-1]
def apply(a,b,i):
    return np.moveaxis(np.tensordot(b,a,axes=(1,i)),0,i)
def faces(a):
    for i in range(1,a.ndim):
        for sign in [-1,1]:
            yield sign*(-1)**(i-1),np.take(a,0 if sign<0 else -1,axis=i)
def delta(a,level=0):
    n=len(a)
    stats[n,0]+=1;stats[n,1]=max(stats[n,1],level)
    require(a.ndim==n,'shape')
    if n==1:
        require(a[0]!=0,'zero on vertex')
        return int(a[0]>0)
    if (a[0]<0).all() or any((v>0).all() or (v<0).all() for v in a[1:]):return 0
    if (a[0]>0).all():
        return sum(s*delta(b,0) for s,b in faces(a[1:]))
    if level>=60:raise ArithmeticError(('unresolved face',n,level))
    return sum(delta(apply(a,M,1+level%(n-1)),level+1) for M in [LEFT,RIGHT])
stats=np.zeros((5,2),dtype=int)
def poly(p,A):
 n=A.shape[1]
 rr=[s for s in range(1,p-1) if all(s<=j*pow(i,-1,p)%p for i,j,_ in permutations((1,s,-1-s)))]
 v=[];ix={}
 from itertools import combinations_with_replacement as cmb
 for i,u in enumerate(cmb(range(n),3)):
    t=tuple(u.count(k) for k in range(n));v.append(t);ix[t]=i
 m=len(v)
 b=np.zeros((p,p,p,m),dtype=np.int64)
 for i,j,k in product(range(n),repeat=3):
    t=tuple((i,j,k).count(l) for l in range(n))
    b[:,:,:,ix[t]]+=np.einsum('a,b,c->abc',A[:,i],A[:,j],A[:,k])
 i,j,a=np.indices((p,p,p)).reshape(3,-1)
 M=b.reshape(-1,m)
 P=np.zeros((n,)+(7,)*n,dtype=object)
 for e,s in enumerate(rr):
    l=(i+s*j+(1+s+s*s)*a)*pow(1+s,-1,p)%p
    H=(p+2)*b[i,j,l].T@b[(i+a)%p,(j+s*a)%p,(l-(1+s)*a)%p]-3*M.T@M
    for k,t in enumerate(v):
        for l,u in enumerate(v):
            P[(e,)+tuple(x+y for x,y in zip(t,u))]+=int(H[k,l])
 return P
def determinant(B):
    if len(B)==1:return int(B[0,0])
    return sum((-1)**i*int(B[0,i])*determinant(np.delete(B[1:],i,1)) for i in range(len(B)))
def compute(P,B):
    n=len(B)
    stats[:]=0
    a=apply(P,B.astype(object),0)
    T=bernstein()
    for i in range(1,n+1):a=apply(a,T,i)
    deg=[s*delta(b) for s,b in faces(a)]
    det=determinant(B)
    require(det!=0,'output change of basis')
    d=sum(deg)*int(np.sign(det))
    q=sum(deg[1::2])%2
    print('face counts',deg,'original degree',d,'projective parity',q,'total visits',stats[:,0].sum(),flush=True)
    return d,q
def independent(P,A,p):
    # Check every homogeneous coefficient by interpolation at the
    # integer simplex via a separate midpoint enumeration.
    n=len(P)
    h,b,a=np.indices((p,p,p)).reshape(3,-1)
    ss=[s for s in range(1,p-1) if all(s<=j*pow(i,-1,p)%p for i,j,_ in permutations((1,s,-1-s)))]
    src=[]
    for s in ss:
        v=np.array([1,s,-1-s])[:,None];w=np.roll(v,-1,axis=0)-np.roll(v,1,axis=0)
        src.append(np.vstack([h+b*w-a*v*((p+1)//2),h+b*w+a*v*((p+1)//2)])%p)
    for z in product(range(7),repeat=n):
        if sum(z)!=6:continue
        x=A@z
        B=P
        for t in reversed(z):B=B@np.array([t**j for j in range(7)],dtype=object)
        for k,I in enumerate(src):
            val=(p+2)*int(np.prod(x[I],axis=0).sum())-3*int(x@x)**3
            require(val==B[k],'midpoint check')
def allchecks():
    A=np.eye(4,dtype=int)[[0]+[1+next(j for j in range(18) if pow(2,j,19)==i)%3 for i in range(1,19)]]
    P=sextics()
    independent(P,A,19)
    require((P==poly(19,A)).all(),'second expansion')
    print('Symmetric plane at 19',flush=True)
    for B in [[[-1,0,0,0],[-1,1,0,0],[-1,0,1,0],[-1,0,0,1]],[[1,2,-3,1],[1,-1,1,2],[1,2,-1,3],[-1,3,2,-1]]]:
        require(compute(P,np.array(B))==(-12,0),'symmetric degree')
    cases=json.loads(Path(__file__).with_name('slices.json').read_text())
    require(set(cases)=={'7','13','19'},'inventory')
    for p,(A,B) in cases.items():
        p=int(p);A=np.array(A);B=np.array(B);n=p//6+1
        require(A.shape==(p,n) and (abs(A)<=1).all() and B.shape==(n,n),'plane')
        P=poly(p,A)
        independent(P,A,p)
        print('Asymmetric plane at',p,flush=True)
        require(compute(P,B)[1]==1,'odd projective degree')
if __name__=='__main__':allchecks()
