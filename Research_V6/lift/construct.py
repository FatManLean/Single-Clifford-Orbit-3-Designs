"""Explicit candidate without a full derivative or a solve. Numerical, not certified."""
import math,sys
import numpy as np

def candidate(p,c=1,lam=1.0):
    if not (p>=7 and p%24 in (7,19) and 0<c<p and 0<=lam<=1
            and all(p%j for j in range(2,math.isqrt(p)+1))):
        raise ValueError("need prime p = 7 or 19 mod 24, 0<c<p, 0<=lam<=1")
    if p>10**7:
        raise ValueError("outside this implementation's array size limit")
    m=p-1
    factors=[];u=m
    for i in range(2,math.isqrt(m)+1):
        if u%i==0:
            factors.append(i)
            while u%i==0:u//=i
    if u>1:factors.append(u)
    gen=next(k for k in range(2,p) if all(pow(k,m//f,p)!=1 for f in factors))
    def powers():
        y=1
        for j in range(m):
            yield y
            y=y*gen%p
    E=np.fromiter(powers(),np.int64,count=m)
    log=np.zeros(p,np.int64);log[E]=np.arange(m)
    x=np.arange(p,dtype=np.int64)
    x2=x*x%p;x4=x2*x2%p
    root=np.exp((2j*np.pi/p)*x)
    w=root[-c*x4%p]/np.sqrt(p)
    a=(m*np.fft.ifft(root[E*pow(6,-1,p)%p]))**3/p
    a[0]=0
    l=log[x4[1:]*pow(3*c,-1,p)%p*2%p]
    kernel=np.fft.fft(a)/m
    delta=4*m/(p*(p+2))
    z=-delta*m/(12*p)*kernel[(l+log[2])%m].conj()
    counts=np.bincount((1+((x2*x-3*x)%p)*pow(-2,-1,p))%p,minlength=p)
    v=a*np.fft.fft(counts[E]);v[0]=2-p
    row=6*np.fft.fft(v)[l].conj()/(m*p)
    g=1-3/p-4/p**2
    z-=lam*delta/(72*g)*row
    h=w*(p*np.fft.ifft(np.r_[0j,z]))
    expect=m*m/(9*p*(p+2)**2)*(m*(p-2)/p+(2*lam+lam**2)/g)
    assert abs(p*np.vdot(h,h).real-expect)<1e-9 and abs(np.vdot(w,h))<1e-10
    return w,h
if __name__=='__main__':
    for p in map(int,sys.argv[1:]):
        w,h=candidate(p)
        print(p,'scaled distance %.10f'%(np.linalg.norm(h)*np.sqrt(p)))
