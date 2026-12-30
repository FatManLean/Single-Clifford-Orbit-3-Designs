"""SPDX-License-Identifier: Apache-2.0. Exact finite bridge for the repeated column, with two count formulas."""
from math import isqrt
import numpy as np
def primes():
    return [p for p in range(5011,7225) if p%24 in (7,19) and all(p%i for i in range(2,isqrt(p)+1))]
def rows(p):
    unseen=set(range(1,p-1))
    while unseen:
        s=min(unseen)
        t=p-1-s
        orbit={b*pow(a,-1,p)%p for a,b in ((1,s),(s,1),(1,t),(t,1),(s,t),(t,s))}
        unseen-=orbit
        yield s,len(orbit)
def run(p):
    assert 5011<=p<7225
    x=np.arange(p,dtype=np.int64)
    g=np.bincount(x*(x-1)**2%p,minlength=p)-1
    def counts(U,V):
        return np.bincount((1+(x*x*x-U*x)*pow(V,-1,p))%p,minlength=p)
    rep=counts(3,p-2);r=rep-1
    z=(x-1)**2%p
    diag=p*p-3*p-4
    norm=moment=parameter=classes=0
    cubes=np.bincount(x**3%p,minlength=p)
    for s,size in rows(p):
        classes+=1
        V=(-s*(s+1))%p; U=(1-V)%p
        m=counts(U,V)
        assert m[0]==m[2]==(2 if s==1 else 3)
        if U:
            inv=V*V*pow(U,-3,p)%p
            other=g[z*inv%p].copy()
            other[1]=1+(1 if pow(U,(p-1)//2,p)==1 else -1)
            assert np.array_equal(m-1,other)
        else:
            assert np.array_equal(m,cubes[(x-1)*V%p])
        dot=int((m-1)@r)
        # independent evaluation of p^2 G via centered rows of I2
        prod=int(((p-1)*m[1:]-(p-int(m[0])))@((p-1)*rep[1:]-(p-2)))
        numer=p*prod+(p-1)*(2-p)*(2-p*(s==1))
        assert numer == (p-1)**2*(diag if s==1 else p*(dot-2)-4)
        if s==1:continue
        trace=1-dot-int(cubes[V*pow(-2,-1,p)%p])
        moment+=trace**2
        parameter+=size*trace**2
        norm+=(p*(dot-2)-4)**2
    assert 6*classes==p+5
    num=p*(diag**2+16*norm);den=100*classes*diag**2
    assert 10000*num<=52**2*den
    print(p,classes,norm,diag,moment,parameter,isqrt(10**12*num//den)+1,flush=True)
if __name__=='__main__':
    assert __debug__
    print('p n p4_offdiag_sq p2_G_RR sum_rep_trace_sq sum_s_trace_sq linear_upper_millionths')
    for p in primes():run(p)
