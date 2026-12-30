"""Optional floating-point diagnostic. Use the full p-by-p Weyl arrays without shift compression."""
from points import *
def audit(lines):
    x=np.array(load(3),dtype=float)/D
    z=(x[:h]+1j*x[h:])[ids]
    N=np.vdot(z,z).real
    T=np.array([list(map(int,line.split())) for line in lines[2*n:]],float)
    F=T[:,0]/(3*2**55)-3*p/(p+2)*N**3
    H=T[:,1:]/2**48-18*p/(p+2)*N**2*x*np.array(weights*2)
    r=np.random.default_rng(4297)
    d=r.normal(size=2*h)
    d/=np.linalg.norm(d*np.sqrt(weights*2))
    u=(d[:h]+1j*d[h:])[ids]
    b=np.arange(p)
    W=np.empty((p,p))
    L=np.empty_like(W)
    for start in range(0,p,100):
        k=np.arange(start,min(start+100,p))
        j=(k[:,None]*((p+1)//2))%p
        i1=(b-j)%p;i2=(b+j)%p
        W[k]=p*np.fft.ifft(z[i1]*z[i2].conj(),axis=1).real
        L[k]=p*np.fft.ifft(u[i1]*z[i2].conj()+z[i1]*u[i2].conj(),axis=1).real
    for i in [0,1,239,492,691,716]:
        s=rows[i]
        t=p-s-1
        v0=v1=0.
        for j in range(0,p,100):
            a=np.arange(j,min(p,j+100))[:,None]
            def g(k):return W[(a*k)%p,(b*k)%p],L[(a*k)%p,(b*k)%p]
            x1,d1=g(1);x2,d2=g(s);x3,d3=g(t)
            v0+=(x1*x2*x3).sum()
            v1+=(x1*x2*d3+x1*d2*x3+d1*x2*x3).sum()
        v0-=3*p/(p+2)*N**3
        v1-=18*p/(p+2)*N**2*np.vdot(z,u).real
        print('Full-array comparison row',i,abs(v0-F[i]),abs(v1-H[i]@d),flush=True)
        require(abs(v0-F[i])<1e-10 and abs(v1-H[i]@d)<1e-10,'audit')
