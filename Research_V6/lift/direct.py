"""Check the derivative without differentiating the cubic fiber counts.
Sum over h by additive orthogonality in the original six-slot formula.
"""
from check import reps
from construct import candidate
import numpy as np
assert __debug__
def run(p,c):
    rows=reps(p)
    x=np.arange(p,dtype=np.int64);m=p-1
    root=np.exp(2j*np.pi*x/p)
    gen=next(g for g in range(2,p) if len({pow(g,l,p) for l in range(m)})==m)
    E=np.array([pow(gen,j,p) for j in range(m)])
    log=np.zeros(p,int);log[E]=np.arange(m)
    ag=(m*np.fft.ifft(root[E*pow(6,-1,p)%p]))**3/p
    ag[0]=0
    freq=log[(2*pow(3*c,-1,p)*(x[1:]**4%p))%p]
    q,a=np.indices((p,p));J=[];err=0
    for s,mult in rows:
        v=np.array([1,s,-1-s]);d=np.roll(v,-1)-np.roll(v,1)
        P=3*c*v.prod()*a*(a*a-36*q*q)%p
        C=np.zeros(p,complex)
        for vi,di in zip(v,d):
            np.add.at(C,(-P%p).ravel(),root[((di*q-vi*((p+1)//2)*a)*(-P))%p].ravel())
        D=C[1:]*2/p
        J.append(np.r_[D.real,-D.imag])
        M=np.bincount((1+(x**3-(1+s+s*s)*x)*pow(int(v.prod()),-1,p))%p,minlength=p)
        coeff=ag*np.fft.fft(M[E]);coeff[0]=2-p*(mult==3)
        B=np.fft.fft(coeff)[freq]/m
        err=max(err,abs(D-6*B/p).max())
    J=np.array(J)
    assert err<1e-10
    if p%4!=3:return err
    b=np.fft.fft(ag)[(freq+log[2])%m].conj()/m
    delta=4*m/(p*(p+2));g=1-3/p-4/p**2
    z=-delta*m/(12*p)*np.r_[b.real,b.imag]
    f=np.full(len(rows),delta);e=np.eye(len(rows))[0]
    assert np.linalg.norm(f+J@z-delta*e/2)<1e-10
    for lam in (0,0.8,1):
        h=z-lam*delta/(72*g)*J[0]
        w,step=candidate(p,c,lam)
        fhat=np.fft.fft(step/w)[1:]/p
        assert np.linalg.norm(np.r_[fhat.real,fhat.imag]-h)<1e-10
        d2=m*m/(9*p*(p+2)**2)*(m*(p-2)/p+(2*lam+lam**2)/g)
        assert abs(p*(h@h)-d2)<1e-10
        assert np.linalg.norm(f+J@h-delta/2*(e-lam*(J@J[0])/(36*g)))<1e-10
    return err
for p in [7,13,19,31,37,43,61,67,73,79,97,103]:
    C=range(1,p) if p<=43 else [1,2,3,p-1]
    print(p,len(C),'max derivative error',max(run(p,c) for c in C))
