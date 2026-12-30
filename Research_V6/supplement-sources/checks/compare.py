"""Independent counts, exact moment obstruction and floating phase diagnostics.
Run with Python 3.10+ and NumPy. No network or project data required.
Floating spectral examples do not certify a zero. All polynomial signs
are computed by exact rational arithmetic. Run without -O.
"""
from fractions import Fraction as Q
from itertools import permutations
from math import isqrt, sqrt
import numpy as np
if not __debug__:raise ValueError("run without -O")
p=4297
r=(p-1)//6
n=r+1
sieve=bytearray([1])*4400
for j in range(2,67):
    for k in range(j*j,len(sieve),j):sieve[k]=0
prime=[j for j in range(5,4400) if sieve[j]]
assert prime==[j for j in range(5,4400) if all(j%k for k in range(2,isqrt(j)+1))]
print("primes from 4297", [j for j in prime if 4297<=j<=4327])
for u in (4296,4297,4326):
    a=[j for j in prime if j<=u]
    print("5 through",u,len(a),'split',sum(j%3==1 for j in a),'other',sum(j%3==2 for j in a))
rows=[s for s in range(1,p-1) if all(s<=b*pow(a,-1,p)%p for a,b,_ in permutations((1,s,-1-s)))]
iso=next(s for s in rows if (1+s+s*s)%p==0)
rows.remove(iso)
rows.append(iso)
x=np.arange(p,dtype=np.int64)
M=[];T=[]
for s in rows:
    u=(1+s+s*s)%p
    v=-s*(1+s)%p
    T.append(u**3*pow(v,-2,p)%p)
    M.append(np.bincount((1+(x**3-u*x)*pow(v,-1,p))%p,minlength=p))
assert len(set(T))==n==len(rows) and T[0]==27*pow(4,-1,p)%p
M=np.array(M);N=M[:,1:]
b=2-p*(3-M[:,0])
D=N-N.mean(1)[:,None]
av=(D@D.T+np.outer(b,b)/(p*(p-1)))/p
print("6 sqrt(lambda-min of average)",6*np.sqrt(np.linalg.eigvalsh(av)[0]))
# Exact computation. Every Gram entry and later dot product is bounded
# in absolute sum by 2^52. IEEE double products and sums are exact here.
def gram(X):
    assert max(sum(int(v)**2 for v in row) for row in X)<2**52
    Z=X.astype(np.float64)
    return (Z@Z.T).astype(np.int64)
t=N.sum(1)
L=p*((p-1)*gram(N)-np.outer(t,t))+np.outer(b,b)
assert not np.any(L%(p-1))
Z=L//(p-1)-p*p*np.eye(n,dtype=np.int64)
assert np.max(np.abs(Z/p**2+np.eye(n)-av))<1e-11
ZZ=gram(Z)
def dot(X,Y):return sum(int(a)*int(b) for a,b in zip(X.flat,Y.flat))
mom=[Q(int(Z.trace()),p**2),Q(int(ZZ.trace()),p**4),Q(dot(Z,ZZ),p**6),Q(dot(ZZ,ZZ),p**8)]
print('moments',*mom)
powers=[Q(0)]+[(z-1-(-1)**k)/178 for k,z in enumerate(mom,1)]
c=[Q(1)]
for j in range(1,5):
    c.append(-sum(c[j-k]*powers[k] for k in range(1,j+1))/j)
print("quartic coefficients",*c)
for k,t0 in enumerate([-58,-35,0,35,58]):
    z=Q(t0,100)
    value=sum(a*z**(4-i) for i,a in enumerate(c))
    print('Q at',t0,'/100',float(value))
    assert value*(-1)**k>0
assert .58+1/716 <38.18/sqrt(p)
# Character identity on the constant unit vector.
m=p-1
for gen in range(2,p):
    E=np.array([pow(gen,k,p) for k in range(m)])
    if len(set(E))==m:break
log=np.zeros(p,dtype=np.int64);log[E]=np.arange(m)
y=np.ones(r)/sqrt(r)
yy=np.zeros(p);yy[T[:-1]]=y
C=np.bincount(x*(x-1)**2%p,minlength=p)-1
lam=np.fft.fft(C[E])
alpha=np.fft.fft(yy[E])/sqrt(m)
def paired(v):return np.linalg.norm(v[:m//2]+v[m//2:])**2
corr1=((1+(-1)**log[T[:-1]])@y)**2/p
corr2=(2*y.sum()-y[0])**2/(p-1)
lhs=np.linalg.norm(D[:-1].T@y)**2/p
correct=paired(lam*alpha)/p+corr1-corr2
naive=paired(lam/abs(lam)*alpha)
print("direct, corrected, unit, z=1, centering", lhs,correct,naive,corr1,corr2)
assert abs(correct-lhs)<1e-10
# Fourier evaluation of B_v(q), independent of the C++ cubic-fiber sum.
a=m*np.fft.ifft(np.exp((2j*np.pi/p)*(E*pow(6,-1,p)%p)))
coeff=(a**3/p)*np.fft.fft(M[:,E],axis=1)
coeff[:,0]=b
B=np.fft.fft(coeff,axis=1)/m
avg=0
print("c, least singular, isotropic row norm, effective divisor, scaled step")
for phase in (1,5,11,25):
    f,wt=np.unique(log[(2*pow(3*phase,-1,p)*(x[1:]**4%p))%p],return_counts=True)
    U=B[:,f]*np.sqrt(wt)*6/p
    H=(U@U.conj().T).real
    avg=avg+H/(4*36)
    d=1/sqrt(np.linalg.inv(H)[-1,-1])
    assert abs(d**2-(H[-1,-1]-H[-1,:-1]@np.linalg.solve(H[:-1,:-1],H[:-1,-1])))<1e-9
    print(phase, sqrt(np.linalg.eigvalsh(H)[0]),sqrt(H[-1,-1]),d,sqrt(p*np.linalg.solve(H,np.ones(n)).sum())*(4*(p-1)/(p*(p+2))))
assert np.max(abs(avg-av))<1e-10
print("maximum difference between phase average and count formula",np.max(abs(avg-av)))
