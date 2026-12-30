"""Verify the scalar implications and recompute simultaneous bounds.
The stored float64 energies are treated as exact dyadic numbers here.
Only the operations on those stored values are exact.
"""
from fractions import Fraction as F
from pathlib import Path
import numpy as np,math
assert __debug__
n=5011
c=F(1637,1000)
assert 16*F(n+5,6*n)<c*c
assert F(n+5,6*n)<F(409,1000)**2
b=F(33,5)
assert c*F(4,3)*(1+b/70+b*b/9800)<F(12,5)
assert (c*b**3/70)**2<27*F(13,10)**2
assert F(12,5)+F(26,5*n)<F(245,100)
u=F(245,100)
assert 103+F(409,1000)*(192*u+48*u**2+120*u**3/70+60*u**4/4900)<430
assert 2*430*F(26,5*n)<1
r=F(n,n-1)
for k,limit in [(3,F(41,10)),(F(7,5),F(32,10))]:
    assert (5*r)**2*F(409,1000)**2+4*k*r**2<limit**2
assert (2*F(41,10)+18*F(32,10))**2+32**2<75**2
assert F(6,70)+30<31
root=Path(__file__).resolve().parents[1]/'signed'
logs={(int(f[0]),int(f[1])):list(map(F,f[2:])) for f in (l.split() for l in (root/'lags.log').read_text().splitlines()[1:])}
print('p mean variance_allowance cap envelope combined AMGM e3_limit measured_e3')
for p in sorted(set(x[0] for x in logs)):
    a=[np.load(root/f'run_{p}_{i}.npz')['energy'] for i in [1,2,3]]
    m=p-1
    t=[sum(F.from_float(float(v)) for v in r) for r in zip(*a)]
    mu=sum(t)/m
    var=sum((v-mu)**2 for v in t)/m
    assert mu<36 and (m-1)*var<(36-mu)**2
    assert (max(t)-mu)**2<=(m-1)*var
    # Cross-check with a separate FFT calculation.
    r=np.fft.ifft(np.sum(a,axis=0))
    assert abs(r[0].real-float(mu))<1e-10 and abs(np.linalg.norm(r[1:])**2-float(var))<1e-10
    rows=[logs[p,i] for i in [1,2,3]]
    tail=sum((row[5]+row[6])**2 for row in rows)
    assert tail<F(9,25)
    beta=math.sqrt(float((m-1)*var));cap=float(mu)+beta
    e=math.sqrt(float(tail));b=math.sqrt(cap)+e
    q=math.prod(float(row[-1]) for row in rows)
    factor=4*(p-1)/(p*(p+2))*math.sqrt((p+5)//6)
    assert q<(b/math.sqrt(3))**3
    print(p,*['%.8f'%k for k in [float(mu),beta,cap,e,b,(b/math.sqrt(3))**3,factor*(b/math.sqrt(3))**3,factor*q]])
u=F(1,2)
assert 103+F(409,1000)*(192*u+48*u**2+120*u**3/70+60*u**4/4900)<148
a=F(472,1000)
assert F(2,9)<a*a
assert F(16,6)*F(n-1,n+2)**2>F(163,100)**2
assert F(409,1630)*(31*a**4+6*a**5+2*a**6/70)<F(422,1000)
t=F(13,1000)
assert a+t<u and 148*t<2 and c**2<15000*(2*t-74*t**2)**2
print('p first_U first_threshold first_R')
for p,i in sorted(logs):
    if i!=1 or p%24 not in [7,19] or p<n:continue
    z=np.load(root/f'run_{p}_1.npz')['energy']
    row=logs[p,1]
    f=[F.from_float(float(k)) for k in z]
    mu=sum(f)/len(f)
    var=sum((k-mu)**2 for k in f)/len(f)
    def ceil_sqrt(q):
        q=q*10**32
        return F(math.isqrt(q.numerator//q.denominator)+1,10**16)
    U=ceil_sqrt(mu+ceil_sqrt((p-2)*var))+row[5]+row[6]
    assert U**2<F(p,15000) and row[-1]<U
    assert abs(float(U)-(math.sqrt(z.mean()+math.sqrt(p-2)*z.std())+float(row[5]+row[6])))<1e-12
    print(p,*['%.8f'%k for k in [float(U),math.sqrt(p/15000),float(row[-1])]])
for k,v in [(8,2829),(3,1733),(2,1415)]:assert F(v,1000)**2>k
assert F(671,100)**2+2*F(n,n-1)*F(6*2829+3*1733+6*1415,1000)**2<44**2
assert (44*a**2+75*a**3)<11*F(163,100)
