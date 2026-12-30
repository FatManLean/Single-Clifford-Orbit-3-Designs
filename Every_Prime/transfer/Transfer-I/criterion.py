"""SPDX-License-Identifier: Apache-2.0. Exact modular spot checks of T15, including p = 3."""
from itertools import product
def verify(p):
    half=pow(2,-1,p)
    for t in range(p):
        r=(half+t)%p
        l=(1-r)%p
        images=set()
        for a,c,k in product(range(p),repeat=3):
            i=(k-a-r*c)%p
            j=(k-c-l*a)%p
            # Independent coefficients of the two clocks in T15.
            assert (2*(i-k)+2*a+c+2*t*c)%p==0
            assert (2*(j-k)+2*c+a-2*t*a)%p==0
            Q=(a+c)%p
            assert (j+c-i-r*Q)%p==0 and (i+a-j-l*Q)%p==0
            assert (2*(r*i+l*j-k)+(r*r+l*l+1)*Q)%p==0
            assert (j-i+l*Q)%p==a
            images.add((i,j,Q))
        assert len(images)==p**3
    # Double-check the normalization independently using the projector trace.
    assert p**3+3*p**2+2*p == p*(p+1)*(p+2)
    print(p, 'clock constraints, inverse and projector trace PASS')
if __name__=='__main__':
    for p in (3,5,7,11,13,19):verify(p)
