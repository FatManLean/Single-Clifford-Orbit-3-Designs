"""Exact obstruction in the stated degree-two SOS space, p=499."""
from math import isqrt
import sympy as s
import numpy as np
p=499;m=p-1
assert all(p%i for i in range(2,isqrt(p)+1))
q=next(d for d in range(2,p) if len({pow(d,a,p) for a in range(m)})==m)
E=np.array([pow(q,a,p) for a in range(m)])
N=np.bincount(np.array([x*(x-1)**2%p for x in range(p)]),minlength=p)
g=N[E]-1;idx=np.arange(m);C=g[(idx[:,None]-idx)%m];S=idx[g[-idx]==2];n=len(S)
P=np.eye(m,dtype=np.int64)[:,S]
def mul(a,b):
    assert a.dtype==b.dtype==np.int64
    assert int(abs(a).max())*int(abs(b).max())*a.shape[1]<2**63
    return a@b
def layer(X):
    return [mul(C,X),mul(C.T,X),((-1)**idx)[:,None]*X,g[:,None]*X,g[-idx,None]*X]
one=layer(P)
X=[P]+one+[z for v in one for z in layer(v)]
Y=np.loadtxt('dual-candidate.txt',dtype=np.int64)
assert Y.shape==(n,n) and np.array_equal(Y,Y.T)
W=C[::2,:][:,S]
T=40*mul(W.T,W)-3*p*np.eye(n,dtype=np.int64)
def dot(Y,T):
    assert int(abs(Y).max())*int(abs(T).max())*Y.size<2**63
    return int((Y*T).sum())
gap=-s.Rational(dot(Y,T),20*p)
assert gap>0
M=s.Matrix([[dot(Y,mul(a.T,b)) for a in X] for b in X])
assert M==M.T
rank=0
while M.rows:
    if M[0,0]==0:
        assert M[0,:].is_zero_matrix
        M=M[1:,1:]
    else:
        assert M[0,0]>0
        M=M[1:,1:]-M[1:,0]*M[0,1:]/M[0,0]
        rank+=1
print('p n words rank',p,n,len(X),rank)
print('negative pairing magnitude',gap,'norm Y squared',dot(Y,Y))
print('error op norm lower bound in millionths',isqrt(int((gap*10**6)**2/(n*dot(Y,Y)))))
