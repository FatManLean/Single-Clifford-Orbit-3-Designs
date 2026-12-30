"""Direct exact line-sum audit. Requires NumPy. No root-of-unity rounding.
Checks all projective ratios up to permutation, for primes from 5 to 83.
The phase is computed on ordered input/output triples, without using the
binary cubic factorization. A polynomial in a primitive pth root is zero
iff all p bins of its reduced coefficient vector agree.
"""
from itertools import permutations
from math import comb,isqrt
import numpy as np

def representatives(p):
    left=set(range(1,p-1))
    while left:
        s=min(left)
        yield s
        left -= {b*pow(a,-1,p)%p for a,b,_ in permutations((1,s,p-1-s))}

def require(test,what):
    if not test:
        raise ValueError(what)

def direct(p,s):
    a,i,j=np.indices((p,p,p),dtype=np.int64)
    k=((i+s*j+(1+s+s*s)*a)*pow(1+s,-1,p))%p
    A=(i,j,k)
    B=((i+a)%p,(j+s*a)%p,(k-(1+s)*a)%p)
    d3=(sum(v**3 for v in B)-sum(v**3 for v in A))%p
    d4=(sum(v**4 for v in B)-sum(v**4 for v in A))%p
    quartic=np.bincount(d4.ravel(),minlength=p)
    require(np.all(quartic[1:]==quartic[1]) and quartic[0]-quartic[1]==3*p*p-2*p,'quartic')
    nA=sum((v==0).astype(int) for v in A)
    nB=sum((v==0).astype(int) for v in B)
    bins=np.bincount(((nA*4+nB)*p+d3).ravel(),minlength=16*p).reshape(4,4,p)
    coeff={}
    for j in range(4):
        for k in range(4):
            coeff[j,k]=sum(comb(r,j)*comb(t,k)*bins[r,t] for r in range(j,4) for t in range(k,4))
    V=(-s*(s+1))%p
    x,y=np.indices((p,p),dtype=np.int64)
    T=np.bincount((3*V*pow(8,-1,p)*x*y*(x+y)%p).ravel(),minlength=p)
    G=np.bincount((3*V*V*np.arange(p,dtype=np.int64)**3)%p,minlength=p)
    one=np.zeros(p,dtype=np.int64); one[0]=1
    for (j,k),counts in coeff.items():
        v=one
        if j+k==0: v=p*T
        if j+k==1: v=3*T
        if j+k==2: v=9*p*one if j==k else 3*G
        if j+k==3 and j*k==0 and (s*s+s+1)%p==0: v=G
        if j+k>=3 and v is one: v=comb(3,j)*comb(3,k)*one
        require(np.array_equal(counts,v),(p,s,j,k))
    # Average over the cubic cosets. For p = 2 mod 3 there is one coset.
    H={t**3%p for t in range(1,p)}
    classes={}
    for c in range(1,p):
        classes.setdefault(min((c*h)%p for h in H),c)
    reps=list(classes.values())
    require(len(reps)==(1 if p%3==2 else 3),'cosets')
    for degree,target in enumerate([2*p*p,0,9*p,0,3,0,1]):
        # u = i t. The contributions with j+k odd cancel by sign symmetry.
        v=sum(
              (1,0,-1,0)[(j-k)%4]*counts for (j,k),counts in coeff.items() if j+k==degree)
        total=sum(v[(np.arange(p)*pow(c,-1,p))%p] for c in reps)
        require(np.all(total[1:]==total[1]) and total[0]-total[1]==len(reps)*target,'cubic average')
        if degree%2:
            imag=sum((0,1,0,-1)[(j-k)%4]*counts for (j,k),counts in coeff.items() if j+k==degree)
            require(not imag.any(),'imaginary cancellation')
    if p%3==2:
        for degree,target in enumerate([2*p*p,12*p,9*p,20,15,6,1]):
            v=sum(v for (j,k),v in coeff.items() if j+k==degree)
            require(np.all(v[1:]==v[1]) and v[0]-v[1]==target,'real perturbation')

if __name__=='__main__':
    total=0
    for p in range(5,84):
        if all(p%d for d in range(2,isqrt(p)+1)):
            for s in representatives(p):
                direct(p,s)
                total+=1
            print('PASS',p,flush=True)
    print('Ratio classes checked:',total)
