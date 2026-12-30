"""Exact separation of the quartic ray from other symplectic images.
Includes the small-prime range in Theorem 5. Each phase is rounded
from a proven Q60 table to Q16. Integer matrix products do not overflow.
"""
from matrix import roots,prime,require
from math import isqrt
import numpy as np
D=1<<16
def separated(p):
    require(7<=p<=79 and p%3==1 and prime(p),'range')
    e=((np.array(roots(p),np.int64)+(1<<43))>>44)
    def parts(u):
        z=e[u%p]
        return z[...,0].copy(),z[...,1].copy()
    x=np.arange(p,dtype=np.int64)
    t=x[:,None]*x
    # (a*x^2 + x^4) and (c*y^2 - y^4)
    u,v=parts(t*x+x**4)
    f,g=parts(t*x-x**4)
    br,bi=parts(t)
    # T[c,k] approximates the y sum with linear term k*y
    R=f@br-g@bi
    I=f@bi+g@br
    def maximum(r,i):return max(int(a)**2+int(b)**2 for a,b in zip(r.flat,i.flat))
    best=0
    for b in range(1,p):
        r=R[:,(b*x)%p].copy().T
        i=I[:,(b*x)%p].copy().T
        best=max(best,maximum(u@r-v@i,u@i+v@r))
    # Monomial: the allowed dilations have (r^4-1)=0, a=0.
    mono=0
    for r in range(1,p):
        z=(pow(r,4,p)-1)%p
        re,im=parts(t*x+z*x**4)
        j=int(z==0)
        mono=max(mono,maximum(re[j:].sum(1),im[j:].sum(1)))
    # Unnormalized upper bounds with ceiling on the square root.
    B=isqrt(best)+1+4*p*p*D**2
    M=isqrt(mono)+1+p
    require((25*B)**2 < (25*p-18)**2*p*D**6,'flat')
    require(25*M < (25*p-18)*D,'monomial')
    return p,M,B
if __name__=='__main__':
    print('p monomial_Q16 flat_Q48 (before normalization)')
    for p in range(7,83,6):
        if prime(p):print(*separated(p))
    print('PASS')
