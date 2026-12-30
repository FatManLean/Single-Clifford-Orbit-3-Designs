"""Small-field independent checks. Reorder every mixed triple and compare all phases."""
from itertools import combinations,permutations
import numpy as np
assert __debug__
rng=np.random.default_rng(901)
def run(p):
 S=[s for s in range(1,p-1) if all(s<=b*pow(a,-1,p)%p for a,b in permutations([1,s,-s-1],2))]
 E=np.exp(2j*np.pi*np.arange(p)/p)
 def form(s):
    v=np.array([1,s,-s-1]);d=np.roll(v,-1)-np.roll(v,1)
    L=np.column_stack([np.ones(3,int),d,-v*((p+1)//2)])%p
    R=L.copy();R[:,2]=-L[:,2]%p
    return np.vstack((L,R)),v
 def inv(X):
    a,b,c=X; Y=np.array([np.cross(b,c),np.cross(c,a),np.cross(a,b)]).T
    return (Y*pow(int(a@Y[:,0]),-1,p))%p
 J=np.indices((p,p,p)).reshape(3,-1)
 off=[];rows=[];case=0
 for s in S:
    if (1+s+s*s)%p==0:continue
    L,v=form(s)
    # Comparison of every cyclic output shift with a simultaneous row permutation
    for b in range(3):
        C=np.vstack([L[:3],np.roll(L[3:],b,axis=0)])
        v1=np.roll(v,2*b)
        t=int(v1[1])*pow(int(v1[0]),-1,p)%p
        T,_=form(t)
        assert np.array_equal(C@inv(C[:3])%p,T@inv(T[:3])%p)
    M=inv(L[[0,1,5]])
    a=np.array([1,s,-s-1])*pow(s,-1,p)%p
    h=(1+(1+s)*a)*pow(3,-1,p)%p
    assert np.array_equal(M[0],h)
    off.append(tuple(h))
    h,q,a=M@J%p
    P=3*int(v.prod())*a*(a*a-36*q*q)%p
    slots=L@M%p@J%p
    assert np.array_equal((slots[3:]**4-slots[:3]**4).sum(0)%p,h*P%p)
    rows.append(h*P%p)
    case+=1
 assert len(set(off))==case
 g=next(i for i in range(2,p) if len({pow(i,k,p) for k in range(p-1)})==p-1)
 log=np.zeros(p,int);log[[pow(g,k,p) for k in range(p-1)]]=np.arange(p-1)
 rows=np.array(rows);mx=0
 for k in range(1,p-1):
    K=(rows!=0)*np.exp(2j*np.pi*k*log[rows]/(p-1))
    G=K@K.conj().T
    mx=max(mx,abs(G-np.diag(G.diagonal())).max()/p**2)
 assert mx<=2+1e-8
 # Check all cubic coefficients against third-degree extraction by interpolation.
 x=rng.normal(size=p)+1j*rng.normal(size=p)
 x-=x.mean();x/=np.sqrt(np.mean(abs(x)**2))
 y=np.zeros((len(S),p-1),complex);err=0
 for i,s in enumerate(S):
    L,v=form(s)
    A=L@J%p
    D=(A[3:]**4-A[:3]**4).sum(0)%p
    Z=x[A];Z[3:]=Z[3:].conj()
    T=sum(Z[a]*Z[b]*Z[c] for a,b,c in combinations(range(6),3))
    def transform(U):
        u=np.bincount(D,weights=U.real,minlength=p)+1j*np.bincount(D,weights=U.imag,minlength=p)
        return np.fft.ifft(u)[1:]/p
    y[i]=transform(T)
    def odd(t):return transform((np.prod(1+t*Z,axis=0)-np.prod(1-t*Z,axis=0))/(2*t))
    est=(80*(odd(2)-odd(1))-15*(odd(3)-odd(1)))/120
    err=max(err,np.max(abs(est-y[i])))
 assert err<1e-9
 print(p,'rows',len(S),'Gram max/p^2',mx,'cubic extraction error',err,'rms/sqrt(p)',np.linalg.norm(y)/np.sqrt(p*(p-1)),flush=True)
for p in (7,13,19,31,37,43):run(p)
