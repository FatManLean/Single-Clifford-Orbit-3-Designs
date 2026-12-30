"""Explicit six-slot extraction of the quadratic coefficient, summed over c.
This code is independent of the generator and of the cubic-curve calculation.
Also check all the real character blocks at selected larger primes.
"""
import numpy as np
from mean import rows,setup,optimum
from fractions import Fraction as F
assert __debug__
rng=np.random.default_rng(1024)
def direct(p,S,Z):
    a,q,h=np.indices((p,p,p),dtype=np.int64).reshape(3,-1)
    data=[]
    for s in S:
        v=np.array([1,s,p-1-s])
        A=(h[None,:]+(np.roll(v,-1)-np.roll(v,1))[:,None]*q-((p+1)//2)*v[:,None]*a)%p
        B=(A+v[:,None]*a)%p
        phase=(B**4-A**4).sum(axis=0)%p
        part=np.zeros((p,p),complex)
        for j in range(0,len(a),32768):
            J=slice(j,j+32768)
            U=Z[:,A[:,J]]
            V=Z[:,B[:,J]].conj()
            L=np.concatenate((U,V),axis=1)
            coeff=(L.sum(axis=1)**2-(L**2).sum(axis=1))/2
            for i,r in enumerate(coeff):
                part[i,:]+=np.bincount(phase[J],weights=r.real,minlength=p)+1j*np.bincount(phase[J],weights=r.imag,minlength=p)
        M=np.exp(2j*np.pi*(np.outer(np.arange(1,p),np.arange(p))%p)/p)
        F=part[:len(Z)]@M.T/p**2-(9*p/(p+2))*np.mean(abs(Z)**2,axis=1)[:,None]
        assert abs(F.imag).max()<1e-10
        data.append(F.real.mean(axis=1))
    return np.array(data).T
for p in (7,13,19,31,37,73):
    S=rows(p);j=np.arange(p)
    mu=setup(p,S)
    Z=rng.normal(size=(4,p))+1j*rng.normal(size=(4,p))
    Z=(Z+Z[:,(-j)%p])/2
    Z-=Z.mean(axis=1,keepdims=True)
    Z=np.vstack([Z,Z[0]+Z[1],(p*(j==0)-1)/np.sqrt(p-1),1j*(p*(j==0)-1)/np.sqrt(p-1)])
    err=np.max(abs(direct(p,S,Z)-np.array([mu(z) for z in Z])))
    assert err<1e-10
    print(p,len(S),'direct error',err,flush=True)

# Rational checks using p >= 5011.
n=5011
assert 12-F(36,n+2)-F(6,n-1)>F(1199,100)
assert 12+F(36,n+2)+F(30,n-1)<F(1202,100)
assert 36*F(n,n-1)+F(1202,100)<49
assert -612+F(18**2+42**2,n)+F(49**2,6)<0
assert (6+F(61,n))**2+F(55**2,6*n)<45
assert 45+F(78,n)+F(386,n*n)<F(671,100)**2

for p in (5011,5113,5209,9973):
    S=rows(p); n=len(S)
    w=next(i for i in range(2,p) if pow(i,3,p)==1)
    g=next(i for i in range(2,p) if len({pow(i,k,p) for k in range(p-1)})==p-1)
    log=np.zeros(p,dtype=int)
    log[[pow(g,k,p) for k in range(p-1)]]=np.arange(p-1)
    mu=setup(p,S)
    best=0
    for k in range(0,p-1,2):
        if k:
            z=np.cos(2*np.pi*((k*log)%(p-1))/(p-1))
            z[0]=0;z/=np.sqrt(np.mean(z*z))
        else:
            z=-np.ones(p);z[0]=p-1;z/=np.sqrt(p-1)
        for u in [z,1j*z]:
            b=np.linalg.norm(mu(u))
            best=max(best,b)
    assert abs(best-optimum(p))<1e-10
    # Check polarization between distinct real character blocks.
    for k in range(2,10,2):
        z=np.cos(2*np.pi*k*log/(p-1)); z[0]=0
        h=np.sin(2*np.pi*(k+2)*log/(p-1));h[0]=0
        assert max(abs(mu(z+h)-mu(z)-mu(h)))<1e-10
    print(p,'largest block',best,'formula',optimum(p),flush=True)
