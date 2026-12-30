"""SPDX-License-Identifier: Apache-2.0. Exact inequalities for Transfer V."""
import os
os.environ["OPENBLAS_NUM_THREADS"]="3"
os.environ["MKL_NUM_THREADS"]="3"
from itertools import permutations
from math import isqrt
from fractions import Fraction as F
import numpy as np
import sympy as sp
import sys
assert __debug__
def prime(p):return p>1 and all(p%i for i in range(2,isqrt(p)+1))
primes=[p for p in range(5011,5780) if p%24 in (7,19) and prime(p)]
def constants():
    assert len(primes)==24
    assert len([p for p in range(7,5023,6) if prime(p)])==331
    t=F('.022');H=83;q=F('70.87')
    assert q*q<5023
    assert F('.4')**2+(F('.38')*F('1.637')/(q*t))**2<F('.32')
    assert F('.4')**4==F(16,625)
    assert F('.566')**2>F('.32') and 2*F('.32')==F('.8')**2
    assert H*t==F('1.826')<F('1.834')==F('2.4')-F('.566')
    a=F('.8')+H*t/2
    b=F('1.225')*F('1.637')/(q*t)
    c=F('1.287')
    assert a==F('1.713') and b<c
    assert F('5.76')-a*a==F('2.825631')>F('1.583631')==F('3.24')-c*c
    assert (a+c)**2==F('5.76')+F('3.24')
    assert F(1,3)+t<F('.49') and F('1.225')**2>F(6,4)
    print('intercept and unrounded slope',a,b,flush=True)
def dot(x,y):
    assert x.dtype==y.dtype==np.int64
    assert x.shape[1]*int(abs(x).max())*int(abs(y).max())<2**53
    return (x.astype(float)@y.astype(float)).astype(np.int64)
def positive(a,d):
    # Certify a/d positive definite by a dyadic factor with integer residual.
    k=len(a);r=1<<20
    L=np.rint(np.linalg.cholesky(a/d-.004*np.eye(k))*r).astype(np.int64)
    assert int(abs(L).max())<3*r and k<1000
    h=L//1024;l=L%1024
    w=dot(h,l.T)
    C=dot(h,h.T)*1024**2+(w+w.T)*1024+dot(l,l.T)
    # Use Python integers to avoid overflowing a common denominator.
    def gap(i):
        row=[int(x)*r*r-int(y)*d for x,y in zip(a[i],C[i])]
        return 2*row[i]-sum(map(abs,row))
    m=min(map(gap,range(k)))
    assert m>0
    return m*10**6//(r*r*d)
def pd(M):
    assert M==M.T
    for i in range(M.rows):
        assert M[0,0]>0
        M=M[1:,1:]-M[1:,0]*M[0,1:]/M[0,0]
def run(p):
    assert p in primes
    z=np.arange(p,dtype=np.int64)
    V=[]
    for s in range(1,p-1):
        r={b*pow(a,-1,p)%p for a,b,_ in permutations((1,s,-1-s))}
        if min(r)==s:V.append((len(r),s))
    V.sort(reverse=True)
    assert [k for k,s in V]==[6]*((p-7)//6)+[3,2]
    rows=[];chars=[]
    theta=next(a for a in range(2,p) if a**3%p==1)
    for size,s in V:
        v=-s*(s+1)%p;u=(1-v)%p
        rows.append(np.bincount((1+((z**3-u*z)%p)*pow(v,-1,p))%p,minlength=p)-1)
        if size==6:
            T=u**3*pow(v,-2,p)%p
            eta=pow(T,p//2,p)
            j=[1,theta,theta*theta%p].index(pow(T,p//3,p))
            chars.append((1,1 if eta==1 else -1,[2,-1,-1][j],[0,1,-1][j]))
    Z=np.array(rows,dtype=np.int64)
    g=p*dot(Z,Z.T)-4*(p+1)
    g[-2,:]+=2*p;g[:,-2]+=2*p
    # Direct comparison and an independent small Schur test.
    n=len(g);A=100*g-16*p*p*np.eye(n,dtype=np.int64)
    A[-2,-2]-=9*p*p
    gap=positive(A,100*p*p)
    U=np.array(chars,dtype=np.int64)
    C=np.diag([-8*p-8,0,-p,-3*p]).astype(np.int64)
    C[0,1]=C[1,0]=2*p
    L=2*g[:-2,:-2]-U@C@U.T
    assert not (L%(2*p)).any()
    L=L//(2*p)
    core=positive(50*L-11*p*np.eye(n-2,dtype=np.int64),50*p)
    W=np.column_stack([U,g[:-2,-2:]])
    assert int(abs(W).max())*int(abs(L).max())*(n-2)<2**62
    Y=L@W
    # Exact moment products in arbitrary precision.
    X=W.astype(object);Y=Y.astype(object)
    M0=sp.Matrix((X.T@X).tolist())
    M1=sp.Matrix((X.T@Y).tolist())/p
    M2=sp.Matrix((Y.T@Y).tolist())/(p*p)
    a=sp.Rational(22,100);b=sp.Rational(16,100)
    D=sp.Matrix(A[-2:,-2:].tolist())/(100*p*p)
    S=M2-(a+b)*M1+a*b*M0
    T=M1-a*M0
    pd(D);pd(S)
    H=(M0-T.T*S.inv()*T)/(a-b)
    pd(H)
    K=sp.diag(sp.Matrix(C.tolist())/(2*p*p),-D.inv()/p**4)
    pd(H.inv()+K)
    print(p,gap,core,'PASS',flush=True)
if __name__=='__main__':
    constants()
    print('prime direct_slack_ppm core_slack_ppm modified_K5')
    for p in list(map(int,sys.argv[1:])) or primes:run(p)
