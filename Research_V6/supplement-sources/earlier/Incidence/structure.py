"""Independent checks of the characteristic-two divided derivative.

For each row a bit at column j represents the coefficient linear in e in
the indicated power of h.  Position j uses the label pair +/- j.
"""
from itertools import permutations
from math import isqrt
import numpy as np

def require(ok,msg):
    if not ok:raise ArithmeticError(msg)

def primes(m):
    return [p for p in range(7,m+1,6) if all(p%d for d in range(2,isqrt(p)+1))]

def ratios(p):
    seen=set()
    for s in range(1,p-1):
        if s in seen:continue
        R={b*pow(a,-1,p)%p for a,b,_ in permutations([1,s,-1-s])}
        seen.update(R)
        yield s,R
    require(len(seen)==p-2,'ratio coverage')

def formula(p,s):
    """Formula from section 6. Use ordered positions even if values repeat."""
    t=-1-s
    U=(1-s*t)%p
    def label(a):return min(a%p,-a%p)
    if not U:return (1<<label(s))^(1<<label(t))
    v=[1,s,t]
    mask=0
    for a,b,_ in permutations(v):
        j=label(a*pow(b,-1,p))
        if j!=1:mask^=1<<j
    E=[U,s*t,s,t]
    for i,d in enumerate(E):
        # two unmarked factors use label 1, the remaining one contributes e
        rest=E[:i]+E[i+1:]
        for j in {label(d*pow(b,-1,p)) for b in rest}:
            h=sum(label(j*b*pow(d,-1,p))==1 for b in rest)
            if h==2:mask^=1<<j
    return mask

def differences(p,s,R):
    l=p//2
    if s==1:vertices={l-1}
    else:
        vertices={min(q,p-1-q) for q in R}
        for i in R:
            if i<=l and (i*i+1)%p==0:
                vertices.remove(i)
                vertices.remove(i-1)
    require(vertices and min(vertices)>0 and max(vertices)<l,'vertex range')
    f=sum(1<<i for i in vertices)
    return (f^(f<<1)) & ~3

def brute(p,s):
    """Enumerate pairs in the line relation. Never use the collision rules."""
    l=p//2
    v=np.array([1,s,-1-s],dtype=np.int64)
    U=(1+s+s*s)%p
    col=np.zeros(p,dtype=np.int64)
    other=np.zeros((6,6,p),dtype=np.int64)
    if U:
        A=np.indices((p,p,p),dtype=np.int64).reshape(3,-1).T
        mult=((A@v)%p)*pow(U,-1,p)%p
    else:
        i,j=np.indices((p,p),dtype=np.int64).reshape(2,-1)
        k=(i+s*j)*pow(1+s,-1,p)%p
        A=np.tile(np.stack((i,j,k),axis=1),(p,1))
        mult=np.repeat(np.arange(p),p*p)
    B=(mult[:,None]*v-A)%p
    # Count the marked derivative, first grouping by the powers of h and e
    # in the product with the marked slot deleted.
    for mark in range(3):
        slots=np.column_stack([A,B[:,(mark+1)%3],B[:,(mark+2)%3]])
        h=(slots==0).sum(axis=1)
        e=((slots>1)&(slots<p-1)).sum(axis=1)
        expected=2 if U else 3
        ok=(h==expected)&(e==1)
        col+=np.bincount(B[ok,mark],minlength=p)
        code=(h*6+e)*p+B[:,mark]
        other+=np.bincount(code,minlength=36*p).reshape(6,6,p)
    require(not (other[expected+1:,:,1:]%2).any(),'higher powers of h')
    require(not (other[expected,0,1:]%2).any(),'constant coefficient')
    require(np.array_equal(col[1:l+1]%2,col[:l:-1]%2),'even labels')
    return sum(int(a%2)<<j for j,a in enumerate(col[:l+1]) if j)

def rank(rows):
    piv={}
    for x in rows:
        while x:
            j=x.bit_length()-1
            if j not in piv:
                piv[j]=x
                break
            x^=piv[j]
    return len(piv)

def main():
    ntests=ndirect=0
    L=primes(1201)
    for p in L:
        if p<37:continue
        rows=[]
        for s,R in ratios(p):
            a=formula(p,s)
            require(a==differences(p,s,R),('difference',p,s))
            if p<=79:
                require(a==brute(p,s),('direct',p,s))
                ndirect+=1
            rows.append(a)
        require(len(rows)==p//6+1 and rank(rows)==len(rows),('rank',p))
        ntests+=len(rows)
    print('Split primes through 1201:',len(L))
    require(sum(p%12==7 for p in L)==50,'odd r')
    print('Primes equal to 7 modulo 12 through 1201:',sum(p%12==7 for p in L))
    print('Direct marked-triple comparisons, 37 through 79:',ndirect)
    print('Coefficient and difference rows, 37 through 1201:',ntests)
    print('Full row rank confirmed at',len([p for p in L if p>=37]),'primes')

if __name__=='__main__':main()
