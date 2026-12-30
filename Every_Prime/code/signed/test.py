import numpy as np
from transform import transform
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'phase_averages'))
from mean import rows
rng=np.random.default_rng(448)
for p in [7,13,19,31,37,73]:
    S=rows(p);m=p-1
    g=next(i for i in range(2,p) if len({pow(i,j,p) for j in range(m)})==m)
    E=np.array([pow(g,j,p) for j in range(m)])
    x,y=rng.normal(size=(2,p))+1j*rng.normal(size=(2,p))
    b=transform(p,S,E,x,y)
    a,q,h=np.indices((p,p,p)).reshape(3,-1)
    H=np.exp(2j*np.pi*(np.outer(E,np.arange(p))%p)/p)
    direct=[]
    for s in S:
        v=np.array([1,s,-1-s]);d=np.roll(v,-1)-np.roll(v,1)
        A=(h+q*d[:,None]-a*v[:,None]*((p+1)//2))%p;B=(A+a*v[:,None])%p
        P=(B**4-A**4).sum(axis=0)%p
        X=np.vstack([x[A],x[B].conj()]);Y=np.vstack([y[A],y[B].conj()])
        vals=(X.sum(axis=0)*Y.sum(axis=0)-(X*Y).sum(axis=0))/2
        Z=np.bincount(P,weights=vals.real,minlength=p)+1j*np.bincount(P,weights=vals.imag,minlength=p)
        direct.append(H@Z/p**2)
    ref=np.array(direct).T;ref-=ref.mean(axis=0)
    err=abs(ref-np.fft.fft(b,axis=0)).max()
    print(p,err,flush=True)
    assert err<1e-9
    # Direct cross-sum versus Fourier energy. Explicit lag-pair exclusion.
    from lags import stats
    A=(ref.real**2).sum(axis=1)
    D,cross,V,h,bound=stats(A)
    direct=sum(2*np.vdot(b[i],b[j]).real for i in range(1,m) for j in range(1,i))
    assert abs(cross-direct)<1e-8
    r=np.fft.ifft(np.sqrt(p)*(A/D-1));r[0]=0
    for d in range(1,m):
        val=np.sum(b[(np.arange(m)+d)%m]*b.conj())*np.sqrt(p)/D
        assert abs(r[d]-val)<1e-9
    G=np.zeros(m,complex)
    for i in range(1,m):
        for j in range(1,m):
            if (i+j)%m==0:continue
            for k in range(1,m):
                if (i+k)%m and (j+k)%m:
                    G[(i+j+k)%m]+=r[i]*r[j]*r[k]
    assert abs(np.linalg.norm(G)-h)<1e-8
    print('cross error',abs(cross-direct),'triple norm error',abs(np.linalg.norm(G)-h))
