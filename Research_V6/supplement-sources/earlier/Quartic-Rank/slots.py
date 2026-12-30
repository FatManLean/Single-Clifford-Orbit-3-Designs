"""Exact schedule for every prime >=5. No numerical library is needed.
The output lists distinct preparations and their integer multiplicities.
Use a uniform slot, then a fresh uniform projective Clifford.
"""
from math import isqrt
from itertools import product
import sys
# base p -> S, n0, n1, n2, n3, n4, Q followed by the increment per +54
RULES={
13:((3,51,6,9,3,3,15),   (0,24,102,9,12,15,162)),
19:((3,54,0,12,21,3,12), (0,45,30,9,72,6,108)),
25:((3,51,24,0,42,3,66), (0,0,60,18,72,12,216)),
31:((2,51,6,9,21,3,73),  (0,27,30,9,36,6,162)),
37:((2,60,24,12,6,6,163),(0,15,72,0,12,9,270)),
43:((3,60,42,15,30,9,21),(0,33,72,0,48,9,54)),
49:((2,45,48,12,6,9,82), (0,15,72,0,12,9,108)),
55:((4,72,132,6,24,18,29),(0,30,144,0,24,18,54)),
61:((5,57,78,9,210,12,70),(0,0,60,18,180,12,108)),
}
def prime(p):return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
def require(b,k):
    if not b:raise ValueError(k)
def counts(p):
    if p==5:return (1,20,0,0,0,0,0)
    if p==7:return (2,39,12,6,0,3,1)
    if p%3==2:return (1,20,1,p-7,3,0,2*p-12)
    base=13+((p-13)%54)
    a,b=RULES[base]
    return tuple(x+(p-base)//54*y for x,y in zip(a,b))
def check(p):
    weights=counts(p)
    S,*N,Q=weights
    K=sum(weights)
    require(0<K<=7*(p+2) and min(weights)>=0,p)
    if p%3==1:
        require(all(t%3==0 for t in N),p)
        require(sum(t*j*j*(j-3) for j,t in enumerate(N))==0,p)
    value=S*p**3+Q*(3*p**2-2*p)
    value+=sum(t*(2*p**2+3*j*p-3*j*j) for j,t in enumerate(N))
    require((p+2)*value==3*p**3*K,p)
    return K
def settings(p):
    require(prime(p) and p>=5,'expect a prime at least 5')
    K=check(p)
    S,*N,Q=counts(p)
    if p%3==2:reps=[1]
    else:
        g=next(r for r in range(2,p) if pow(r,(p-1)//3,p)!=1)
        reps=[1,g,g*g%p]
    out=[('basis ray |0>',S)]
    for j,m in enumerate(N):
        for c in reps:
            if m:out.append((f'cubic c={c}, j={j}',m//len(reps)))
    if Q:out.append(('quartic c=1',Q))
    require(sum(v for _,v in out)==K and len(out)<=17,p)
    return out
def prove_rules():
    # After clearing denominators, the target identity has degree <=4
    # in the progression parameter. Five different arguments prove it.
    for base,(a,b) in RULES.items():
        require(min(a+b)>=0 and all(t%3==0 for t in a[1:6]+b[1:6]),base)
        l=sum(a)//(base+2)
        require(sum(a)==l*(base+2) and sum(b)==54*l and 1<=l<=7,base)
        for k in range(5):check(base+54*k)
    for k in range(5):check(11+6*k)
    check(5);check(7)
    print('PASS polynomial identities, counts and divisibilities')
if __name__=='__main__':
    prove_rules()
    if len(sys.argv)>1:
        p=int(sys.argv[1])
        out=settings(p)
        print('prime',p,'slots',sum(k for _,k in out))
        for form,n in out:print(n,form)
    else:
        ps=[p for p in range(5,10001) if prime(p)]
        for p in ps:settings(p)
        print('PASS',len(ps),'prime schedules up to 10000')
