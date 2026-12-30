"""Small-field checks of the projective reduction, and operator norms on full tensors."""
import numpy as np
from itertools import combinations
from mean import rows
assert __debug__
def check(p):
    J=(p+1)//2; vrows=rows(p);n=len(vrows)
    X=np.arange(p);Y=np.ones(p,dtype=int)
    X=np.r_[X,1];Y=np.r_[Y,0]
    E=np.exp(2j*np.pi*np.arange(p)/p)
    logs=np.zeros(p,dtype=int)
    g=next(i for i in range(2,p) if pow(i,p-1,p)==1 and len({pow(i,j,p) for j in range(p-1)})==p-1)
    for i in range(p-1):logs[pow(g,i,p)]=i
    def root(a,b):
        return p if b%p==0 else int(a)*pow(int(b),-1,p)%p
    # Nonsingular slot pairs and their three projective roots.
    a,q=np.indices((p,p)).reshape(2,-1)
    best=[0,0]; maxfrac=0
    for i,j in combinations(range(6),2):
        pure=(i//3==j//3)
        u,w=(X*Y*(X+Y),(X-Y)*(2*X+Y)*(X+2*Y)) if pure else (X*X+Y*Y,X*Y)
        u=u%p;w=w%p
        assert not np.any((u==0)&(w==0))
        seen=set();sing=0
        M=np.zeros(((p-1)*n,p*p),complex)
        for r,s in enumerate(vrows):
            v=np.array([1,s,-1-s]);d=np.roll(v,-1)-np.roll(v,1)
            L=np.vstack((np.c_[-J*v,d],np.c_[J*v,d]))%p
            A,B=L[[i,j]]@np.array([a,q])%p
            P=(3*int(v.prod())*a*(a-6*q)*(a+6*q))%p
            det=(L[i,0]*L[j,1]-L[i,1]*L[j,0])%p
            if det:
                pts={root(aa,bb) for aa,bb in zip(A[P==0],B[P==0]) if aa or bb}
                if not pure:pts.remove(1)
                label={root(u[x],w[x]) for x in pts}
                assert len(label)==1 and len(pts)==(3 if pure else 2)
                tag=label.pop()
                assert tag not in seen;seen.add(tag)
                zero=u if tag==0 else w if tag==p else (u-tag*w)%p
                assert set(np.flatnonzero(zero==0))==pts
            else:
                sing+=1
                for k in range(1,p-1):
                    z=np.exp(2j*np.pi*k*logs[P]/(p-1))*(P!=0)
                    D=np.bincount(A,weights=z.real,minlength=p)+1j*np.bincount(A,weights=z.imag,minlength=p)
                    assert np.linalg.norm(D)**2<=(5 if pure else 1)*p*p+1e-7
            # Coefficients of every input cell at all nonzero phases from the defining sum.
            H=np.arange(p)[:,None]
            loc=(((H+A)%p)*p+(H+B)%p).ravel()
            z=np.bincount((p*p*(H*P%p)).ravel()+loc,minlength=p**3).reshape(p,-1)
            mat=np.fft.ifft(z,axis=0)[1:]
            M[r*(p-1):(r+1)*(p-1)]=(mat-mat.mean(axis=0))/np.sqrt(p-1)
        assert sing<=1
        # Fourier modes in the phase. Each has an independent operator norm bound.
        d4=np.gcd(4,p-1)
        Yc=np.fft.fft(M.reshape(n,p-1,-1)[:,np.argsort(logs[1:]),:],axis=1)/np.sqrt(p-1)
        cap=np.sqrt(p/(p-1)*((3 if pure else 2)+sing*(5 if pure else 1)))
        assert np.max(np.linalg.svd(Yc.transpose(1,0,2),compute_uv=False))<=cap+1e-8
        # Operator from arbitrary two-index tensors to the entire centered output.
        op=np.sqrt(np.linalg.eigvalsh(M@M.conj().T)[-1])
        assert op<=np.sqrt(d4)*cap+1e-8
        best[int(pure)]=max(best[int(pure)],op)
        maxfrac=max(maxfrac,op/(np.sqrt(d4)*cap))
    print(p,'pairs 15, max mixed and pure norms',*best,'max fraction of bound',maxfrac,flush=True)
for p in (7,13,19,31,37):check(p)
