"""Check the analytic rank argument and the paired leading coefficients.
For exceptions, reduce the cubic-curve matrix over an auxiliary prime.
All proof decisions are made by integer arithmetic.
"""
from itertools import permutations
from math import isqrt
import numpy as np

def test(ok,subject):
    if not ok:raise ArithmeticError(subject)

def prime(n):
    return n>=2 and all(n%k for k in range(2,isqrt(n)+1))

def reps(p):
    for s in range(1,p-1):
        if all(s<=b*pow(a,-1,p)%p for a,b,_ in permutations((1,s,-1-s))):yield s

def coefficients(p):
    # Return the leading pairs, up to nonzero factors common to each
    # block and a common scaling of the two columns within a pair.
    r=(p-1)//6
    F=[1]
    for j in range(1,p): F.append(F[-1]*j%p)
    I=[pow(x,-1,p) for x in F]
    def pair(l,k):
        f=p-1-l-k*2*r
        A=B=0
        for q in (p-1-3*l//2,(p-1)//2-3*l//2):
            if 0<=q<=f:
                t=(-1 if q%2 else 1)*F[f]*I[q]*I[f-q]%p
                A+=t
                B+=t*q
        return A%p,B*pow(f*(3*l+1)*(3*l+2),-1,p)%p
    return pair

def condition(p):
    a=(p-1)//12
    test(p%24==1,'class')
    pair=coefficients(p)
    failed=[]
    for j in range(3*a//2):
        x,y=pair(2*j,0)
        z,t=pair(2*j+(2*a if 2*j<a else -a),1)
        if (x*t-y*z)%p==0:failed.append(j)
    return failed

def field_rank(M,l):
    A=M.copy()%l
    test(l*l<2**62,'product range')
    k=0
    for j in range(A.shape[1]):
        piv=np.flatnonzero(A[k:,j])
        if not len(piv):continue
        i=k+piv[0]
        A[[i,k]]=A[[k,i]]
        y=pow(int(A[k,j]),-1,l)
        A[k,j:]=A[k,j:]*y%l
        A[k+1:,j:]=(A[k+1:,j:]-A[k+1:,j,None]*A[k,j:])%l
        k+=1
        if k==len(A):break
    return k

def direct(p):
    # Sum over every ordered pair (x,y) with z=-x-y, grouping by V*x*y*z.
    # Each bin holds the value of the curve column with q=3*V*x*y*z/2.
    test(prime(p) and 7<=p<=3000 and p%3==1,p)
    l=2*p+1
    while not prime(l):l+=2*p
    g=next(t for t in range(2,l) if pow(t,(l-1)//p,l)!=1)
    g=pow(g,(l-1)//p,l)
    test(g!=1 and pow(g,p,l)==1,'root')
    test(max(p**3,l*l,p*p*l)<2**62,'size')
    e=np.array([pow(g,t,l) for t in range(p)],np.int64)
    H=sorted({eps*pow(t,4,p)%p for t in range(1,p) for eps in (-1,1)})
    # Nonzero x, slope y/x=d. Split into common radial cosets.
    # For each slope d not 0,-1 use x so that x^3 C(1,d) has the
    # prescribed cube class. All other x are then obtained by scaling.
    cube={}
    for x in range(1,p):cube.setdefault(pow(x,3,p),[]).append(x)
    gen=next(t for t in range(1,p) if t not in cube)
    cs=[1,gen,gen*gen%p]
    idx={(c*t)%p:(j,cube[t][0]) for j,c in enumerate(cs) for t in cube}
    # Build three curves C=c, and scale the frequencies of their projections.
    curves=[[] for c in cs]
    for d in range(1,p-1):
        a=(-d*(1+d))%p
        i,m=idx[a]
        for x in cube[pow(m,-3,p)]:
            curves[i].append((x,(d*x)%p))
    test(sum(map(len,curves))==3*(p-2),'point count')
    data=[np.array(T,dtype=np.int64).T for T in curves]
    # Each projected histogram times the additive character table gives
    # every nonzero radial sum. Restrict the radial set to H as required.
    M=[]
    for s in reps(p):
        V=(-s*(1+s))%p
        b=2*pow(3*V,-1,p)%p
        bins=[[] for _ in cs]
        for j,q in enumerate(H):
            k,t=idx[b*q%p]
            bins[k].append((j,t))
        row=np.zeros(len(H),np.int64)
        for (x,y),L in zip(data,bins,strict=True):
            if not L:continue
            j,t=np.array(L,dtype=np.int64).T
            a=((2+s)*x+(1+2*s)*y)*pow(6,-1,p)%p
            row[j]=e[t[:,None]*a%p].sum(axis=1)%l
        M.append(row)
    rank=field_rank(np.array(M),l)
    test(rank==len(M)==p//6+1,'rank')
    return l,g,rank

if __name__=='__main__':
    ps=[p for p in range(7,2049,6) if prime(p)]
    checks=0
    for p in ps:
        r=(p-1)//6
        pair=coefficients(p)
        test(all(pair(2*j,0)!=(0,0) and pair(2*j,1)[0] for j in range(r)),p)
        if p%24==1:
            failed=condition(p)
            if failed:print('direct',p,failed,*direct(p),flush=True)
            else:checks+=1
    print('PASS',len(ps),'split primes through 2048,',checks,'by the paired test in class 1')
