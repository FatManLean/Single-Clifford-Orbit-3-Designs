"""Rational inequalities in Part L. No rounded decimal is used as a premise."""
from fractions import Fraction as F
from math import isqrt
def table(a,b,q=(2*10**7)):
    # M0, M1, M2 entry error => norm error, six columns
    D=F(6*10000,q)
    normS=D*(1+a+b+a*b)
    normT=D*(1+a)
    H=[];Sp=[];Tp=[]
    for i,d in enumerate([F(2,3),0,F(1,6),-F(1,6),0,0]):
        m=1+d
        t=m-a
        s=1+2*d+F(5,36)+F(i==0,3)-(a+b)*m+a*b
        Sp.append(s);Tp.append(t)
        H.append((1-t*t/s)/(a-b))
    # H true positive from resolvent. Bound H above via fixed trial S0^-1 T0
    r=max(t/s for t,s in zip(Tp,Sp))
    assert min(Sp)>normS and D<1
    eh=(D+2*r*normT+r*r*normS)/(a-b)
    k=[F(-2,3),0,-F(1,6),-F(1,6),-1/(3*(2-b)),-1/(6*(1-b))]
    I=[1/(h+eh)+x-F(100,q) for h,x in zip(H,k)]
    ok=min(I)>0 and I[0]*I[1]>F(1,36)
    print('a,b',a,b,'q',q,'H_error upper',int(100000*eh+1),'/100000','min diagonal lower',int(min(I)*100000),'/100000','minor lower',int((I[0]*I[1]-F(1,36))*100000),'/100000',ok)
    assert ok
for a,b in [(22,16),(18,12),(15,9),(10,5),(8,3)]:
    table(F(a,100),F(b,100))
print('local input and cutoff checks')
u=F(355,1000)
C=F('66.2')+F('.409')*(192*u+372*u*u/70+120*u**3/70+60*u**4/4900)
print(C); assert C<95
for b,z in [(16,24),(12,2078),(9,18),(5,1341),(3,1039)]:
    sig=F(z,10 if z<100 else 1000)
    assert sig**2<=36*F(b,100)
    assert 190*(F('.852')/(2*10**7)+F(1,60))<(sig-F(1,20))**2 or b<12
    print(b,'sigma >=',sig,'ray budget 1/100',190*(F('.852')/(2*10**7)+F(1,300))<(sig-F(1,100))**2)
    assert 190*(F('.852')/(2*10**7)+F(1,300))<(sig-F(1,100))**2
