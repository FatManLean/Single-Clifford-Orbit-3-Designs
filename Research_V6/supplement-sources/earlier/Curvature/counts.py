"""Symmetry and integer tensors for the line sums at p=73."""
import os
os.environ['OPENBLAS_NUM_THREADS']='1'
os.environ['MKL_NUM_THREADS']='1'
from itertools import combinations_with_replacement as cmb,permutations
from functools import lru_cache
import numpy as np
p=73
R=[s for s in range(1,p-1) if all(s<=j*pow(i,-1,p)%p for i,j,_ in permutations((1,s,-1-s)))]
assert len(R)==13
def need(test,where):
    if not test:raise ArithmeticError(where)
def classes(m):
    # Group nonzero labels by the exponent of 5 modulo m.
    g=np.zeros(p,dtype=int)
    need(len({pow(5,i,p) for i in range(72)})==72,'generator')
    for i in range(72):g[pow(5,i,p)]=1+i%m
    return g
def make_index(m):
    ids=np.empty((m,)*3,dtype=np.int32)
    triples=np.array(list(cmb(range(m),3)),dtype=np.int32)
    for a,b,c in permutations(triples.T):
        ids[a,b,c]=np.arange(len(a))
    return triples,ids
@lru_cache(None)
def tensor(cls):
    # cls = number of nonzero groups. Each entry counts ordered line
    # pairs by the sorted multisets of input and output classes.
    g=classes(cls)
    T,ids=make_index(cls+1)
    h=len(T)
    a,i,j=np.indices((p,p,p),dtype=np.int32).reshape(3,-1)
    v=[]
    for s in R:
        k=(i+s*j+(1+s+s*s)*a)*pow(s+1,-1,p)%p
        I=ids[g[i],g[j],g[k]]
        O=ids[g[(i+a)%p],g[(j+s*a)%p],g[(k-(1+s)*a)%p]]
        C=np.bincount(I*h+O,minlength=h*h).reshape(h,h)
        need((C.T==C).all() and C.sum()==p**3,'tensor')
        v.append(C)
    return np.array(v),T
def masks(cls):
    P=(classes(cls)[:,None]==np.arange(cls+1)).astype(int)
    return np.kron(np.eye(2,dtype=int),P)
def gauss(a,b):
    x,y=a;v,w=b
    return x*v-y*w,x*w+y*v
def conj(a):return a[0],-a[1]
def arr(x):return np.asarray(x,dtype=object)
def split(x):return x[:len(x)//2],x[len(x)//2:]
def cubic(T,x,H=None):
    # Raw triples, their first and second directional derivative tensors.
    a,b,c=T.T
    z=split(x)
    def at(X,k):return X[0][k],X[1][k]
    def times(X,Y,Z):return gauss(gauss(X,Y),Z)
    t=times(at(z,a),at(z,b),at(z,c))
    if H is None:return t
    L=split(H)
    b1=lambda X:(X[0][:,None],X[1][:,None])
    dt=[times(b1(at(z,i)),b1(at(z,j)),at(L,k)) for i,j,k in [(a,b,c),(a,c,b),(b,c,a)]]
    dt=tuple(sum(v) for v in zip(*dt))
    return t,dt
def linejets(x,H):
    # x holds the numerator of a point in the K12 subspace, H encodes
    # perturbations in that same subspace. Return values and derivatives
    # of 75*pR_s before normalization. All products are integer.
    C,T=tensor(6)
    t,dt=cubic(T,x,H)
    M=np.zeros((13,len(T)),dtype=object)
    f=arr([0]*13);J=arr(np.zeros((13,H.shape[1]),dtype=np.int64))
    D2=arr(np.zeros((13,H.shape[1],H.shape[1]),dtype=np.int64))
    z=split(x);u=split(H)
    a,b,c=T.T
    for k in range(2):
        M=C@t[k]
        f+=M@t[k];J+=2*(M@dt[k])
        D2+=2*(dt[k].T@(C@dt[k]))
        # Differentiate two distinct slots on a single side.
        def at(X,i):return X[0][i],X[1][i]
        for i,j,l in [(a,b,c),(b,c,a),(c,a,b)]:
            L=at(u,j)
            V=gauss(tuple(t[:,None] for t in at(z,i)),at(u,l))
            pairs=[(L[0],V[0],1),(L[1],V[1],-1)] if k==0 else [(L[0],V[1],1),(L[1],V[0],1)]
            for U,W,sign in pairs:
                B=(U.T@(M[:,:,None]*W))*int(2*sign)
                D2+=B+B.transpose(0,2,1)
    return 75*73*f,75*73*J,75*73*D2
