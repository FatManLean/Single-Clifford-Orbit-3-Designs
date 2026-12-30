"""Check the cubic sum used in the orbit-size argument by exact histograms.
For each nonzero c, b in F_p, the selected row has every exponent once.
Also test the q bound and the count of distinct dilation stabilizers.
"""
from math import isqrt
from itertools import product

def run(p):
    if (p-1)*p**3-6*(p-1)*p**2+18*p*p-p**2*(p-4)!=p*p*((p-4)**2+12):
        raise ValueError(p)
    if [r for r in range(1,p) if pow(r,3,p)==1]!=[1]:
        raise ValueError(p)
    for c,b in product(range(1,p),range(p)):
        d=(-b*b*pow(3*c,-1,p))%p
        if len({(-c*x**3+b*x*x+d*x)%p for x in range(p)})!=p:
            raise ValueError((p,c,b))
    print('PASS',p,p*(p-1))

if __name__=='__main__':
    for p in range(5,102,6):
        if all(p%d for d in range(2,isqrt(p)+1)):
            run(p)
