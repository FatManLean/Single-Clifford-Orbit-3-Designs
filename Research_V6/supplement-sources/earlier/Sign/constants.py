"""Upper endpoints at p = 1213, using integer square roots and rational arithmetic."""
from fractions import Fraction as Q
from math import isqrt

def root(v):
    v=Q(v)
    d=10**18
    a=isqrt((v.numerator*d*d)//v.denominator)
    return Q(a,d),Q(a+1,d)
def hi(v):return root(v)[1]
def lo(v):return root(v)[0]
def bound(name,actual,limit):
    if not actual<Q(limit):
        raise ArithmeticError((name,actual,limit))
    print(name, ' < ',limit)

p=Q(1213)
r=p/6
n=(p+5)/6
u=lo(p)
v=lo(u)
w=hi(p)
K=Q('1.276')
L=Q('3.168')
bound('K',hi(hi(2))+2*hi(2)/u+1/(u*v),K)
bound('L',2*(hi(2)+1/v),L)
bound('order 3',hi(2)*L*L+6*L*K,'38.5')
b=[0,0,0,Q('38.5')*w,3*p+3*L**2*w+6,6*p,p+2]
rho=1/(2*u*v)
for h,cap in ((0,'3.972'),(1,'11.948')):
    bound('remainder '+str(h),hi(n*p)*sum(j**h*b[j]*rho**(j-1) for j in range(3,7)),cap)
s=Q(4,5)
bound('ball',(2/s+5*s/2)/v+4*s**2/u,1)
bound('derivative',5*s/v+12*s**2/u,1)
bound('mixed',(6*p+(p+1)*(3*w+1))/(p*u),4)
A=6*hi(9*p+27*r*w)+9*hi(4*p+4*r*w)+(36+18/(p+2))*hi(r)
H=hi(A*A+(30*w+30)**2)/(u*v)
bound('quadratic',H,'24.11')
for t,cap,total in [(Q(1),'9.171',67),(Q('0.33'),'2.909','54.2')]:
    d=t/u
    P=hi(n)*((60*d+90*d*d)*(2*w+3)+(60*d**3+15*d**4)*(p+3))/(u*v)
    bound('change',P,cap)
    bound('Hessian',2*(H+P),total)
bound('one phase',Q('0.45')+1/(10000*p)+4/p**3+Q(268**4,400000**2),'0.483')
e=Q('1.35e-16')
bound('pair error',p/2**63+Q('1.001')/2**60+Q(1,2**61),e)
bound('values',hi(n)*(3*35**2*e+p*35/(3*2**61)+p/(3*2**56)),'7.3e-12')
bound('gradient input',6*Q('2.24')*e+Q(35,2**61),'2e-15')
bound('kernel',2426*(Q(3,2**60)+Q(1,2**119))+Q(1,2**52),'7e-15')
bound('forward stage',hi(2)*(Q(970,2**60)+Q(46,2**57)),'2e-15')
bound('forward',64*Q('6e-16')+Q('2e-15')*63/(lo(2)-1),'4e-13')
bound('product',192*Q('4e-13')+970*Q('7e-15')+Q(64,2**48),'9e-11')
bound('inverse stage',Q(187000,2**60)+Q(64,2**48),'5e-13')
bound('shift',Q('9e-11')/64+Q('5e-13')/(1-1/lo(2))+Q(35,2**48)+Q(1100,2**60)+35*Q('2e-15'),'1e-11')
bound('Jacobian',hi(n)*(2*w*Q('1.001')*Q('1e-11')+hi(608)*(Q(1,2**49)+Q('5e-16'))),'1e-6')
