"""Rational bounds. Square roots rounded up by at most 10^-24."""
from fractions import Fraction as R
from math import isqrt
def check(ok):
    if not ok: raise ArithmeticError("comparison failed")
def sq(x):
    v=R(x)*10**48
    return R(isqrt(v.numerator//v.denominator)+1,10**24)
def gamma(p):return R(1,6)+(4*sq(p)+11)/(3*(p-1))
p=4297
check(gamma(p)<R('.188'))
check(R('.22')-R('.188')*(1+sq(R(1,p)))>R('.029'))
cd=R(p-2,2*(p-1))*R('.029')/(1+R('.188')*R(p+1,2*(p-1))+R('.029')*R(p,2*(p-1)))
check(cd>R('.013'))
check(R(36)*R('.013')>R('.68')**2)
p=1213
g=gamma(p)
u=R(p-1,p)*g
check(2+(sq(u*u+8*g)-u)/2+R(1,p-1)<R('2.551'))
r=(p-1)//6
check(24+6*R((r-1)**2,r*(r+1))*R(p-1,p)>R('29.9'))
check(3+R(13,p)+R(9,34)<4)
check(R(4,p)<R('.01'))
check(R(36,p*(p+2))<R('.001'))
x=sq(R(p+5,6*p))
check(4*x<R('1.637'))
for d,C,goal in [(1,'34.2','.927'),(2,'42.5','.954'),(4,'42.5','.971')]:
    c=R(C)
    b=16 if d==1 else 40
    b2=R('8.01' if d==1 else '20.01')
    Q1=6*sq(1+R(b,6)+R(max(0,26-b),p))+9*sq(2+b2/6)+R('.001')
    Q2=6*(sq(2)+R(1,34))+9*sq(1+R(10,p))+R('.001')
    q=sq(Q1*Q1+Q2*Q2)
    check(q<R('33.1' if d==1 else '41.4'))
    t=R('.08')
    check(q+x*(32*t+4*t**2+6*t**3/34+2*t**4/p)<c)
    t=R(1,2)
    h=2*q+x*(6*32*t+12*4*t**2+20*6*t**3/34+30*2*t**4/p)
    check(h<128)
    L=36*R('2.551')*d
    E=R('1.637')
    eta=1/(L+2*c*E)
    check(E*sq(L)*eta<R('.08'))
    frac=1-R('29.9')*eta/2
    check(frac<R(goal))
    print("d",d,"quadratic",float(q),"Hessian",float(h),"fraction",float(frac),"PASS")
check(R('.90')**2*36*170*R('.013')>64)
check(R('.498')+R(1,16*34)<R('.5'))
print("All rational bounds passed.")
