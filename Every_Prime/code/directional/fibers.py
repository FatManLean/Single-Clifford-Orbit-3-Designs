"""Independent finite checks for the quadratic split. Run without -O."""
from itertools import combinations,permutations
import numpy as np
assert __debug__
rng=np.random.default_rng(712)
for p in [7,13,19,31,37,73,97]:
    c=2
    x=np.arange(p); omega=next(i for i in range(2,p) if pow(i,3,p)==1)
    E=np.exp(2j*np.pi*x/p)
    z=rng.normal(size=p)+1j*rng.normal(size=p)
    z=(z+z[-x])/2; z-=z.mean();U=np.fft.fft(z)/p;U[0]=0
    i2=(p+1)//2
    worst=0;err=0;cases=0
    for s in range(1,p-1):
        if s!=min(b*pow(a,-1,p)%p for a,b in permutations([1,s,-1-s],2)):continue
        v=np.array([1,s,-1-s]);d=np.roll(v,-1)-np.roll(v,1)
        forms=np.vstack((np.c_[-v*i2,d],np.c_[v*i2,d]))%p
        V=int(np.prod(v))%p
        a,q=np.indices((p,p)).reshape(2,-1)
        k=(-3*c*V*a*(a*a-36*q*q))%p
        a,q,k=(r[k!=0] for r in (a,q,k))
        N=np.bincount(k,minlength=p)
        assert np.all((N[1:]-(p-2))**2<=4*p)
        shifts=forms@np.array([a,q])%p
        # Direct relative coefficient on the six slots without Fourier expansion
        H=x[:,None]; phase=E[-H*k%p]
        G=np.zeros_like(phase);S=G.copy()
        for i,b in enumerate(shifts):
            g=z[(H+b)%p];g=g if i<3 else g.conj()
            G+=S*g;S+=g
        truth=(G*phase).sum()/p**2
        calc=0j;res=0j;types=0
        for i,j in combinations(range(6),2):
            L,M=forms[i],forms[j]
            det=(L[0]*M[1]-L[1]*M[0])%p
            types+=int(det==0)
            C=np.zeros((p,p),complex)
            np.add.at(C,(k,(shifts[i]-shifts[j])%p),E[k*shifts[j]%p])
            K=np.fft.ifft(C,axis=1)
            assert np.linalg.norm(K)**2<=3*(p-1)*(p-2)/p+1e-9
            t=x[None,:];b=(x[:,None]-t)%p
            Z=((t*L[0]+b*M[0])%p==0)&((t*L[1]+b*M[1])%p==0)&(x[:,None]!=0)
            if np.any(Z):assert np.max(abs(K[Z]-np.broadcast_to(N[:,None],K.shape)[Z]/p))<1e-12
            worst=max(worst,np.max(abs(K[~Z]))*np.sqrt(p))
            assert worst<=6+1e-9
            A=U if i<3 else U[-x].conj()
            B=U if j<3 else U[-x].conj()
            terms=K*A[t]*B[b]
            res+=terms[Z].sum();calc+=terms.sum()
        target=0
        if s==1:target=3*np.sum(N[2*x%p]*abs(U)**2)/p
        if s==omega:target=6*np.sum(N[(1-omega)*x%p]*U*U[-omega*x%p]).real/p
        assert types==(3 if s==1 else 6 if s==omega else 0)
        err=max(err,abs(calc-truth),abs(res-target))
        assert err<1e-10
        cases+=1
    print('p',p,'rows',cases,'max error',err,'max sqrt(p)|K| off resonance',worst,flush=True)
