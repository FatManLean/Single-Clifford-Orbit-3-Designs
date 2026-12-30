"""SPDX-License-Identifier: Apache-2.0. Scalar bounds for V1 through V10."""
from fractions import Fraction as Q
from math import isqrt,factorial
assert __debug__
def up(x):
    x=Q(x)
    return Q(1+isqrt(x.numerator*10**40//x.denominator),10**20)
q=70;p=q*q;t=Q(1,2);b=Q('1.001')/p
assert Q(p+5,6*p)<Q('.409')**2
assert 3+Q(13,p)<Q('3.01') and 1+Q(5,5023)<Q('1.001')
assert 27+54*b+81*b*(Q(p,6)+40)<82
assert 54+36*b+81*b*(Q(p,120)+1)<82
assert 81+81*b*(Q(p,120)+1)<82
assert Q(36,p*(p+2))<Q('.00001')
for d,cap in [(1,83),(2,95),(4,113)]:
    C=6*up(d*(1+Q(9,p)+Q('3.01')/6)+(up(2)+Q(1,q))**2)
    cost=(1+Q('.49')/q)**4*(2*(C+up(82*d)+Q('.00001'))+Q('.409')*(189*t+(372*t*t+120*t**3)/q+60*t**4/p))
    print('d',d,'H upper in millionths',int(cost*10**6)+1,'cap',cap,flush=True)
    assert cost<cap
assert Q(8*113**2,1600*64)==Q(12769,12800)<1
assert 2*14**2<400 and Q(1,14*70)<Q('.02')
D=1<<60;p=5113;n=853
assert Q(32,73*5**73)+Q(8,73*239**73)<Q(1,2**128)
assert 36*40+1<1500
assert Q(4**71,factorial(71))<Q(1,2**128)
assert (1501+2*70*3**4)*2<2**68
assert Q(p+5,D)<Q(5,10**15)
e=Q(5,10**15)
assert Q(1001,1000)*up(p)+p*e<72
assert 3*Q('1.01')*72<219
assert 6*e*72+Q(p,D)<Q(3,10**12)
val=3*e*72**2+Q(p*72+p*p+32,3*D)
assert val<Q(1,10**10)
assert 30*(val+Q(1,10**17))<Q(5,10**9)
u=Q(1,2**53)
assert (1+16*u)**14-1<Q('3e-14')
assert (1+Q('3e-14'))*(1+10*u)-1<Q('3.2e-14')
assert 128*102*Q('3.2e-14')<Q('5e-10')
assert (1+Q('3.2e-14'))**2*(1+10*u)*(10225+Q('5e-10'))-10225<Q('1.5e-9')
assert 219*Q('1.5e-9')+72*Q('3e-12')<Q('3.3e-7')
assert Q(20452)*u/(1-20452*u)<Q('2.3e-12')
assert 2*Q('1.01')*(Q('3.3e-7')+15800*(Q('2.3e-12')+20*u))+Q(51,2**41)<Q('2e-6')
assert 30*(Q('2e-6')+51*(Q(1,2**41)+Q(1,2**21)))<Q('.001')
assert Q('19.001')*Q('.44')/71+Q('.0006')<Q('.12')
assert (up(Q('1.1'))-Q('.001'))**2-2*Q('.12')**2>1+Q(1,100)
assert (1-Q('.001'))**2-2*Q('.12')**2>Q('.95')**2
assert n*Q(64,p)**2<Q(1,4)
print('PASS')
