"""SPDX-License-Identifier: Apache-2.0. Exact checks for the inequalities."""
from fractions import Fraction as F
from math import factorial
assert __debug__
q=70;p=q*q;k=836
# Auxiliary polynomial, m=floor(sqrt(p)) at least 70.
# A<=3m(m+1)/4+1, B=m+2
assert F(3,4)*(1+F(1,q))+F(2,p)<1
assert F(2)*(1+F(1,q))+F(3,4)*(1+F(1,q))+F(1,p)+F(3,q)<F('2.85')
e=F('11.4')/q+F(70,p)
lower=(1-e)*(1-F(8,p-1)-F(9,p*p))/6
upper=(1+e)/(6*(1-F(7,p)))+F(9,p*p)
print('L mean square bounds', lower,upper)
assert lower>F('.13') and upper<F('.197')
r=F('.197')/(F('.197')+(F('.84')-F(3,p))**2)
assert r+F(6,k)<F('.227')
print('fraction below target at most',r+F(6,k))
assert F(36,35)>(F(5,4)+F(4,5))/2 and F(5,4)**4>2
# phase test
assert F(16,57*5**57)+F(4,57*239**57)<F(1,2**100)
assert 20*28+1<600 and F(7**60,factorial(60))<F(1,2**100)
assert 60*3**7+1201+1<2**56
assert F(2*5600*2,2**12)+1<7
assert F(7*5600+1,2**20)<1
assert F(2*935*5600*4,(2**12*5000)**2)<F(1,10**6)
# examples using the free constants. H is an input
def contract(q0,s,r,t,ell,nu):
    H=F('69.4')
    assert H*t<s-r and (ell+nu)*F('1.637')<=q0*((s-r)*t-H*t*t/2)
    assert t+F(1,3)<q0
    print('margin',q0*((s-r)*t-H*t*t/2)-(ell+nu)*F('1.637'))
contract(70,F(2),0,F('.0284'),0,F('1.218'))
contract(85,F('2.4'),F('.42'),F('.0284'),F('1.04'),F('.425'))
assert F('2.85')+(2+2+2+F('4.001'))/70<3
assert 1-F(8,p)-3*F('.27')>F('.16')
assert F('2.85')*4==F('11.4')
assert 7+2+16+4+36<70
assert 1+F(2,1)+F(2,1)**2/2+F(2,1)**3/6+F(2,1)**4/24*F(5,3)<9
print("PASS")
from pathlib import Path
from math import isqrt
L=Path(__file__).with_name('upper.log').read_text().splitlines()[1:]
assert len(L)==6
for row in L:
    p,c,norm2,top,h,u=map(int,row.split())
    assert h==isqrt(10**6*(top+((p+5)//6)*norm2)//(norm2*2**40))+2
    assert u==h*h and u<160000
    assert u<=(157609 if p==5077 else 34225)
assert F(36*34225,10**6)==F('1.11')**2
assert 5113<72**2
assert 72*F('1.11')**2/(2*F('69.4')*F('1.637'))<F('.391')
print('Upper tests and residual ceiling PASS')
