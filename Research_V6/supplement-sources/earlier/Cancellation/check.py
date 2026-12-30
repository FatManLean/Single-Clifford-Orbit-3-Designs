from math import sqrt
p=1213
Q=sqrt((6*sqrt(1+50/6)+9*sqrt(2+26/6)+(36+18/(p+2))/sqrt(6))**2+(30+30/sqrt(p))**2)
for t in [1,.5,.33]:
 u=t/sqrt(p)
 delta=sqrt((p+5)/(6*p))*((60*u+90*u*u)*(2*sqrt(p)+3)+(60*u**3+15*u**4)*(p+3))
 print(t,Q,delta,2*(Q+delta))
for d,h,b in [(1,25,4),(2,34,7),(4,50,11)]:
 q=.994**2/(d*(1+2.18**2/6)+b*.994)
 ll=b*(q-1/h)/(1-q)
 x=1/(6*h);r=.14
 A=6*sqrt(1+50*x)+sqrt(27*(1+78*x))+.002
 U=4*sqrt(x)/r+A*r+sqrt(x)*(32*r**2+4*r**3+6*r**4/34+2*r**5/1213)
 V=2*A*r+sqrt(x)*(96*r**2+16*r**3+30*r**4/34+12*r**5/1213)
 print(d,h,b,q,ll,6*sqrt(ll),U,V,A)
print(.45+40/(4e6*sqrt(p))+4/p**3+944**4/(4e6)**2)
