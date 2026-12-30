"""Independent finite-field tests. All constants and point counts use integers or fractions."""
from fractions import Fraction as Q
from itertools import permutations
from math import isqrt,sqrt
import numpy as np
assert __debug__
def constants():
    p=5011
    assert Q(p-3,p)-Q(4,p*p)>Q(999,1000)
    assert Q(7078,100)**2<p
    assert Q(p+5,6*p)<Q(409,1000)**2
    assert Q(1,6)<Q(40825,100000)**2
    assert (1+Q(12,70)+Q(11,4900))/6<Q(44229,100000)**2
    c=(Q(44229,100000)+(4+Q(4,4900))*Q(40825,7000000))*1000/999
    assert Q(3,2)*c*c<Q(571,1000)**2
    assert Q(3,2)*(Q(1,25)+Q(16,25)*c*c)<Q(52,100)**2
    assert 3*Q(1000,999)<4
    u=Q(355,1000);t=Q(21,1000)
    assert Q(1,3)+t<u
    K=Q(662,10)+Q(409,1000)*(192*u+372*u*u/70+120*u**3/70+60*u**4/4900)
    assert K<95 and 95*t<2
    assert 16*Q(p+5,6*p)<Q(1637,1000)**2
    assert Q(1637,1000)*Q(905,1000)/Q(7078,100)<2*t-95*t*t/2
    assert Q(571,1000)+Q(1,3)<Q(905,1000)
    assert Q(52,100)+Q(38,100)<Q(905,1000)
    print('rational constants passed')
def reps(p):
    S=set(range(1,p-1));R=[]
    while S:
        s=min(S)
        V={b*pow(a,-1,p)%p for a,b in permutations((1,s,-1-s),2)}
        R.append((s,len(V)));S-=V
    return R
def counts(p):
    S=reps(p);n=len(S);x=np.arange(p,dtype=np.int64)
    assert n==(p+5)//6
    V=np.array([(-s*(s+1))%p for s,m in S])
    U=(1-V)%p
    M=np.array([np.bincount((1+(x**3-u*x)*pow(int(v),-1,p))%p,minlength=p) for u,v in zip(U,V)])
    C=M@M.T;D=(p-1)*M[:,1:]-(p-M[:,0,None])
    b=2-p*(3-M[:,0])
    G=p*(D@D.T)+(p-1)*np.outer(b,b) # p^2 (p-1)^2 Gbar
    cubes=np.bincount(x**3%p,minlength=p)
    mult=np.array([l for s,l in S])
    for j,(s,k) in enumerate(S):
        if k==2: diag=2*p-6
        elif k==3: diag=p-3
        else: diag=p-6-(1 if pow(3*int(U[j]),(p-1)//2,p)==1 else -1)
        assert G[j,j]==(p*diag-4)*(p-1)**2,(p,s,k,G[j,j]/p/(p-1)**2,diag-4/p,C[j,j],M[j,0])
        nu=cubes[(V*pow(int(V[j]),-1,p))%p]
        tr=p+1-C[j]-nu
        I=np.arange(n)!=j
        assert np.all(tr[I]**2<=4*p)
        d=np.where((mult==3)|(k==3),1,3)
        assert np.array_equal(G[j,I],(-p*(tr[I]+nu[I]+d[I])-4)*(p-1)**2)
        if k!=2:
            err=int((tr[I]**2-p)@mult[I])
            assert err**2<=(3*(k+1))**2*p**3
        else:
            err=int((tr[I]**2-2*p)@mult[I])
            assert err**2<=(2*sqrt(p)+4)**2*p**2+1
    g=sum(int(y)**2 for y in G[0,1:]);diag=int(G[0,0])
    if p>=5011:
        assert 1000000*p*g<4*n*571**2*diag**2
    return n, sqrt(p*g/(4*n*diag**2))
if __name__=='__main__':
    constants()
    primes=[p for p in range(7,601,6) if all(p%i for i in range(2,isqrt(p)+1))]
    for p in primes:counts(p)
    print('all columns checked for',len(primes),'split primes through 600')
    for p in [1039,1291,2011,3019,5023,5059,5077,5113]:
        n,r=counts(p);print(p,n,'scaled R-column error %.9f'%r,flush=True)
