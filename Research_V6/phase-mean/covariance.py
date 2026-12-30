"""Check that phase Fourier components align when the input follows a dilation."""
import numpy as np
from mean import rows
rng=np.random.default_rng(65)
assert __debug__
for p in (7,13,19,31):
    a,q,h=np.indices((p,p,p)).reshape(3,-1)
    x=np.arange(p); g=next(i for i in range(2,p) if len({pow(i,j,p) for j in range(p-1)})==p-1)
    phases=np.array([pow(g,i,p) for i in range(p-1)])
    ep=np.exp(2j*np.pi*(np.outer(phases,x)%p)/p)
    z=rng.normal(size=p)+1j*rng.normal(size=p)
    z=(z+z[-x])/2;z-=z.mean()
    # All phase coefficients of the full quadratic at the same input
    def modes(rel):
        M=[]
        for s in rows(p):
            v=np.array([1,s,-1-s]);d=np.roll(v,-1)-np.roll(v,1)
            A=(h+q*d[:,None]-a*v[:,None]*((p+1)//2))%p
            B=(A+a*v[:,None])%p
            D=(B**4-A**4).sum(axis=0)%p
            L=np.vstack([rel[A],rel[B].conj()])
            C=(L.sum(axis=0)**2-(L**2).sum(axis=0))/2
            Z=np.bincount(D,weights=C.real,minlength=p)+1j*np.bincount(D,weights=C.imag,minlength=p)
            Q=ep@Z/p**2-9*p/(p+2)*np.mean(abs(rel)**2)
            M.append(np.fft.ifft(Q))
        return np.array(M)
    b=modes(z)
    err=max(np.max(abs(modes(z[s*x%p])*np.exp(-8j*np.pi*k*x[:-1]/(p-1))-b)) for k,s in enumerate(phases))
    print(p,'all dilations, max harmonic error',err)
    assert err<1e-10
