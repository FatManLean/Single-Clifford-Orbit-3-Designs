assert __debug__
from fractions import Fraction as Q
import numpy as np
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[3]/'Full_Support_1303_2503'))
from representatives import reps
r=np.random.default_rng(99)
for p in [7,13,19,31,37,73,97]:
    N=0;err=0
    h,q,a=np.indices((p,p,p))
    x=r.normal(size=p)+1j*r.normal(size=p)
    x/=np.linalg.norm(x)
    g=p*abs(x)**2;b=np.fft.ifft(g);b[0]=0
    t=np.arange(p)
    for s in reps(p):
        v=np.array([1,s,-s-1]);d=np.roll(v,-1)-np.roll(v,1)
        m=(a*(a-6*q)*(a+6*q))%p==0
        A=np.array([(h[m]+q[m]*di-a[m]*vi*((p+1)//2))%p for di,vi in zip(d,v)])
        B=(A+a[m]*v[:,None])%p
        assert np.array_equal(np.sort(A,axis=0),np.sort(B,axis=0))
        direct=p*np.sum(np.prod(x[A]*x[B].conj(),axis=0))-3*p/(p+2)
        form=6/(p+2)-2*np.mean(g**3)/p+3*np.sum(b*b[s*t%p]*b[(-1-s)*t%p])
        err=max(err,abs(direct-form))
        assert abs(direct-form)<2e-13
        N+=1
    print(p,N,err)
p=5011
assert 3*Q(p,p+2)>Q(2998,1000)
assert 3*(1+Q(1,4*p))**2< Q(3001,1000)
assert sum(Q(3,2)**i for i in range(5))-Q(2998,1000)<Q(1019,100)
assert Q(p+5,6*p)<Q(409,1000)**2
assert Q(7072,10000)**2>Q(1,2)
print(float(9*Q(7072,10000)*Q(5,4)**2*3+6*Q(1019,100)*Q(409,1000)))
from fractions import Fraction as Q
for a,cap in [(Q(3,2),55),(Q(21,20),Q(81,4))]:
    L=sum(a**i for i in range(5))-Q(2998,1000)
    assert Q(3001,1000)-1/(1+a)<L
    v=9*Q(7072,10000)*((1+a)/2)**2*2*a+6*L*Q(409,1000)
    assert v<cap
    print('derivative bound',v,'<',cap)
