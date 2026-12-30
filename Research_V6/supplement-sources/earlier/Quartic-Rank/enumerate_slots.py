"""Independent integer histogram check of the phase identities.
Enumerate ordered triples directly before averaging the cubic coefficient.
"""
from slots import check,counts,prime,require
from itertools import permutations
import numpy as np
def line(p,s):
    a,i,j=np.indices((p,p,p),dtype=np.int64)
    k=(i+s*j+(1+s+s*s)*a)*pow(1+s,-1,p)%p
    source=[i,j,k]
    target=[(i+a)%p,(j+s*a)%p,(k-a-s*a)%p]
    deg=sum((x==0).astype(int) for x in source)-sum((x==0).astype(int) for x in target)
    def delta(t):return (sum(x**t for x in target)-sum(x**t for x in source))%p
    U=np.bincount(delta(4).ravel(),minlength=p)
    require((U[1:]==U[1]).all() and U[0]-U[1]==3*p*p-2*p,(p,s,'quartic'))
    v=p*(delta(3)==0).astype(int)-1
    # Twice the real parts of powers 0,1,2,3 of each phase at zero.
    table=[[2,2,2,2],[2,1,-1,-2],[2,0,-2,0],[2,-1,-1,2],[2,-2,2,-2]]
    iso=int((s*s+s+1)%p==0)
    S,*N,Q=counts(p)
    total=S*p**3+Q*(3*p*p-2*p)
    for r,coef in enumerate(table):
        hist=[int(v[deg==k].sum()) for k in range(-3,4)]
        require(hist==hist[::-1],(p,s,'conjugation'))
        num=sum(coef[abs(k)]*hist[k+3] for k in range(-3,4))
        target=2*p*p+3*r*p-3*r*r+iso*r*r*(r-3)
        require(num==2*(p-1)*target,(p,s,r,num,target))
        total+=N[r]*(num//(2*(p-1)))
    require(total*(p+2)==check(p)*3*p**3,(p,s,'average'))
if __name__=='__main__':
    count=0
    for p in range(5,84):
        if not prime(p):continue
        for s in range(1,p-1):
            if all(s<=b*pow(a,-1,p)%p for a,b,c in permutations((1,s,-1-s))):
                line(p,s); count+=1
        print('PASS',p,flush=True)
    print('PASS',count,'ratio classes')
