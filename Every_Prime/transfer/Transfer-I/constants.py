"""SPDX-License-Identifier: Apache-2.0. Rational inequalities for the accompanying research note."""
from fractions import Fraction as F
from math import isqrt
def up(x):
    return F(isqrt(x.numerator*10**18//x.denominator)+1,10**9)
def q(x):return F(str(x))
p=5011
a=q(.409);u=q(.363);t=q(.0287)
assert (p+5)*F(1,6*p)<a*a and 4*a<q(1.637)
assert (1-F(3,p)-F(4,p*p))>q(.999)
assert F(56,25)/q(.999)<3
g=q(.999)
pure=6*up(1+F(9,p)+q(3.01)/6+(up(F(2))+F(1,70))**2)
mix=up(F(82))
assert 3+F(13,p)<q(3.01)
assert 1+F(5,p)<q(1.001)
assert 81+81*q(1.001)*(F(1,120)+F(1,p))<82
assert 27+81*q(1.001)*(F(1,6)+F(40,p))+54*q(1.001)/p<82
assert 54+36*q(1.001)/p<81
Q=pure+mix+F(36,1)*a/(p*(p+2))
assert Q<q(20.38)
c3=8*up(F(2))+6*up(F(8))*up(up(F(2)))
assert c3<q(31.5)
assert F(9,70)<1
assert F(1,3)+t<u
H=2*q(20.38)+a*(189*u+372*u**2/70+120*u**3/70+60*u**4/4900)
assert H<q(69.4)
print('Q, cubic, Hessian upper bounds:',*[float(x) for x in (Q,c3,H)])
def check(h,t,sigma,f,qmin):
    assert h*t<sigma and q(1.637)*f/qmin < sigma*t-h*t*t/2
    print('t, Lipschitz, scaled cost, allowance:',*[float(x) for x in (t,h*t/sigma,q(1.637)*f/qmin,sigma*t-h*t*t/2)])
check(q(95),q(.021),q(2),q(.90),q(70))
check(q(69.4),t,q(2),q(1.46),q(85))
check(q(69.4),t,q(2),q(1.24),q(70.78))
check(q(69.4),q(.024),q(1.71),q(.9),q(70.78))
assert q(70.78)**2<p
b=(1+q(6.001)*up(F(1,6))/70+F(2,70)+q(4.001)/4900)/g
assert F(3,2)*(1+16*b*b)/25<q(1.08)**2
b2=(2+q(4.001)/q(70.78))*up(F(1,6))/g
assert F(3,2)*(1+16*b2*b2)/25<q(.86)**2
print('off-diagonal/g, elementary and Hasse:',float(b),float(b2))
# norm scaled by sqrt(p)/||F(w)||. Per-row contribution in degree j.
r=F(p+2,4*(p-1))
assert r<q(.25015)
tails=[q(.25015)*x for x in [F(31,81),F(6,243),F(2,729*70)]]
assert sum(tails)<q(.102)
assert sum(tails[1:])<q(.0062)
# Frobenius bounds for terms Delta_j, j the degree of F
eps=[a*x for x in [F(124,27*70),F(30,81*70),F(12,243*4900)]]
assert sum(eps)<q(.0291)
assert sum(eps[1:])<q(.0022)
print('residual tails',list(map(float,tails)),'derivative tails',list(map(float,eps)))
assert q(.798)+q(.102)==q(.9)
assert q(2.4)*(1-q(.15))-q(.0291)>2
assert q(2.4)-q(.69)==q(1.71)
assert q(2.03)-q(.0291)>2
assert q(.37)+q(.0291)<q(.4)
assert q(.38)+q(1.08)==q(1.46)
assert q(.38)+q(.86)==q(1.24)
assert q(.0287)+F(1,3)<q(.363)
assert 2*F(1,3)**5/70**2*6*a<q(.000005)
assert q(31.5)*r/27<q(.292)
assert 2-F(6,p)-F(4,p*p)>q(1.998)
assert F(2,70)+q(4.001)/4900<q(.030)
beta_sq=((1+q(6.001)*up(F(1,6))/85)**2+(F(2,85)+q(4.001)/85**2)**2)/g**2
assert F(3,50)*(1+16*beta_sq)<q(1.04)**2
assert q(2.4)-q(.42)==q(1.98)
assert q(2.01)-q(.0291)>q(1.98)
assert q(.425)+q(1.04)==q(1.465)
assert q(1.118)+q(.102)==q(1.22)
check(q(69.4),q(.0284),q(1.98),q(1.465),q(85))
check(q(69.4),q(.0284),q(1.98),q(1.22),q(70.78))
assert q(1.98)*q(.0284)-q(69.4)*q(.0284)**2/2==q(.028244368)
assert q(69.4)*q(.0284)/q(1.98)<q(.996)
print("ALL EXACT CONSTANT CHECKS PASS")
