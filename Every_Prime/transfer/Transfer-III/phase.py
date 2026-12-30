"""SPDX-License-Identifier: Apache-2.0
Finite phase tests. Only bounded integer operations are used in acceptance.
See the accompanying proof for error budgets. Use standard IEEE binary64 BLAS.
"""
import os
os.environ['OPENBLAS_NUM_THREADS']='3'
os.environ['MKL_NUM_THREADS']='3'
import numpy as np
from fractions import Fraction as Q
from math import isqrt
import sys
assert __debug__
def primes():
    return [p for p in range(5023,5551) if p%24 in (1,13) and all(p%i for i in range(2,isqrt(p)+1))]
def rows(p):
    left=set(range(1,p-1))
    while left:
        s=min(left);t=p-1-s
        left-={b*pow(a,-1,p)%p for a,b in ((1,s),(1,t),(s,1),(s,t),(t,1),(t,s))}
        yield s
def maxabs(x):
    return int(abs(x).max())
def dot(a,b):
    # products and every subset sum are exactly representable doubles
    assert a.dtype==b.dtype==np.int64
    assert a.shape[1]*maxabs(a)*maxabs(b)<2**53
    return (a.astype(float)@b.astype(float)).astype(np.int64)
def roots(p):
    # fixed point at 100 fractional bits; positive arguments < 2*pi
    D=1<<100
    def at(x):
        return sum((-1)**k*(D//((2*k+1)*x**(2*k+1))) for k in range(28))
    pi=16*at(5)-4*at(239)
    assert 3*D<pi<22*D//7
    pair=[]
    for i in range(p):
        t=(2*i*pi)//p
        b=[0,0];v=D
        for j in range(60):
            b[j%2]+=(-1)**(j//2)*v
            v=(v*t)//((j+1)*D)
        pair.append([z//(1<<56) for z in b])
    return np.array(pair,dtype=np.int64)
def kernel(p):
    assert p<5600
    x=np.arange(1,p,dtype=np.int64)
    inv=np.array([pow(int(a),-1,p) for a in x])
    root=roots(p)
    values=np.zeros((p,2),dtype=np.int64)
    assigned=set()
    six=pow(6,-1,p)
    # K times 2^32. Each row of H is a histogram with the constant p removed.
    for t in range(1,p):
        if t in assigned:continue
        hist=np.zeros(p,dtype=np.int64)
        for i in range(0,p-1,128):
            z=t*inv[i:i+128,None]*inv[None,:]%p
            f=(x[i:i+128,None]+x[None,:]+z)*six%p
            hist+=np.bincount(f.ravel(),minlength=p)
        assert int(hist.sum())==(p-1)**2
        hist-=p
        assert int(abs(hist).sum())*(1+(1<<44))<2**63
        assert maxabs(root)<=1+(1<<44)
        for i in range(0,p-1,128):
            b=x[i:i+128]
            mat=hist[(inv[i:i+128,None]*np.arange(p))%p]
            u=mat@root
            idx=t*b**3%p
            tmp=u//(p*(1<<12))
            for j,k in enumerate(idx):
                if k in assigned:assert np.array_equal(values[k],tmp[j])
                assigned.add(int(k));values[k]=tmp[j]
    assert len(assigned)==p-1
    # Store only p^-1 times the triple sum, omitting 1/(pm).
    return values
def check(p,upper=False):
    assert p in primes()
    m=p-1;n=(p+5)//6
    x=np.arange(p,dtype=np.int64)
    M=[]
    for s in rows(p):
        V=-s*(1+s)%p;U=1-V
        M.append(np.bincount((1+(x**3-U*x)*pow(V,-1,p))%p,minlength=p)[1:])
    M=np.array(M)
    assert M.shape==(n,m) and maxabs(M)<=3 and maxabs(M.sum(1))<=p
    b=np.full(n,2,dtype=np.int64);b[0]-=p
    k=kernel(p)
    # B times 2^12, floor after adding the omitted rational correction.
    a=1<<12
    vals=[]
    for j in (0,1):
        r=k[:,j]
        assert maxabs(r)<2**42
        blocks=[]
        for left in range(1,p,700):
            mat=r[(x[1:,None]*x[None,left:left+700])%p]
            z=dot(M,mat//65536)*65536+dot(M,mat%65536)
            if j==0:
                add=b*p+M.sum(1)
                # floor separately at 32 bits, with at most one guard unit lost
                z+=((add*(1<<32))//(p*m))[:,None]
            blocks.append(z//(1<<20))
        vals.append(np.hstack(blocks))
    # verify the selected cosets partition all labels up to sign
    seen=set();count=0
    for c in range(1,p):
        S={2*pow(3*c,-1,p)*pow(int(i),4,p)%p for i in x[1:]}
        U=S|{p-s for s in S}
        if U<=seen:continue
        assert not (seen & U)
        seen.update(U);count+=1
        ids=np.array(sorted(t for t in U if t<p-t))-1
        mult=m//len(ids)
        assert mult*len(ids)==m
        # Dot by splitting into low and high digits if needed
        den=(a*p)**2
        def prod(T):
            assert maxabs(T)**2*len(ids)*mult*2<2**62
            if maxabs(T)**2*len(ids)<2**53:return dot(T,T.T)
            hi=T//1024;lo=T%1024
            v=dot(hi,lo.T)
            return dot(hi,hi.T)*1024**2+(v+v.T)*1024+dot(lo,lo.T)
        W=mult*sum(prod(v[:,ids]) for v in vals)
        # integer lower approximation to Gram at scale 2^40
        scale=1<<40
        assert maxabs(W)<2**57
        A=W//(p*p)
        A=A*(1<<16)+(W%(p*p))*(1<<16)//(p*p)
        I=np.eye(n,dtype=np.int64)
        # propose a lower bound, certify by integer row sums
        if upper:
            vec=np.linalg.eigh(A/scale)[1][:,0]
            v=np.rint(vec*10**6).astype(np.int64)
            norm2=sum(int(i)**2 for i in v)
            assert norm2>0
            # Integer quadratic form using arbitrary-precision scalar products
            top=sum(int(x)*sum(int(y)*int(z) for y,z in zip(row,v)) for row,x in zip(A,v))
            upper2=Q(top+n*norm2,scale*norm2)
            h=isqrt(upper2.numerator*10**6//upper2.denominator)+2
            print(p,c,norm2,top,h,h*h,flush=True)
            continue
        l=np.linalg.eigvalsh(A/scale)[0]
        ell=int(l*1000)-2
        assert ell>0
        L=np.rint((1<<20)*np.linalg.cholesky(A/scale-ell/1000*I)).astype(np.int64)
        J=A-dot(L,L.T)
        low=int(np.min(2*np.diag(J)-abs(J).sum(1)))-n
        # sqrt of lower bound truncated downward to thousandths, then subtract perturbation
        t=isqrt(low*10**6//scale)
        error2=Q(2*n*m*4,(a*p)**2)
        assert error2<Q(1,1000)**2
        assert t>=2
        print(p,c,len(ids),low,t,(t-1)**2,flush=True)
    assert count==(4 if p%24==1 else 2) and len(seen)==m
if __name__=='__main__':
    print('p c paired_columns lower_numerator sqrt_floor_milli G_lower_millionths',flush=True)
    for p in (list(map(int,sys.argv[1:])) or primes()):check(p)
