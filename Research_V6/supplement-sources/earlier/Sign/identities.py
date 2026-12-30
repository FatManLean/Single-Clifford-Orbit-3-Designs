import numpy as np
from itertools import permutations
def sset(p):return [s for s in range(1,p-1) if all(s<=j*pow(i,-1,p)%p for i,j,_ in permutations((1,s,-1-s)))]
def test(p):
 I=np.arange(p);i,j,k=np.indices((p,p,p))
 d=I[:,None]
 e=np.exp(2j*np.pi/p*I)
 f=lambda a,b:p*np.fft.ifft(a*np.conj(b[(d+I)%p]),axis=1)*e[d*I*((p+1)//2)%p]
 rng=np.random.default_rng(33)
 z=(rng.normal(size=p)+1j*rng.normal(size=p))
 z/=np.linalg.norm(z)
 w=e[-I**4%p]/np.sqrt(p)
 y=z*w.conj()*np.sqrt(p)
 f0=f(w,w);f1=f(z,w)+f(w,z);f2=f(z,z)
 scale=lambda q,m:q[(m*d)%p,(m*I)%p]
 aa=[];mm=[];errs=[];coeff=[]
 for s in sset(p):
    U=(s*s+s+1)%p
    if not U:continue
    a=(-(i+s*j-(1+s)*k)*pow(U,-1,p))%p
    A=[i,j,k];v=[1,s,-1-s]
    B=[(q+r*a)%p for q,r in zip(A,v)]
    P=(sum(q**4 for q in B)-sum(q**4 for q in A))%p
    expected=(pow(U,-3,p)*(-4*s*s*(1+s)**2)%p*(k+2*i)*(k-i)**3)%p
    assert np.all(P[i==j]==expected[i==j])
    T=e[P]
    M=[T.sum(axis=l)/p for l in range(3)]
    pu=2*sum((y@x@y).real for x in M)
    def Q(q):return 0 if q!=2 else 1
    term=sum((scale(g1,1)*scale(g2,s)*scale(g3,-1-s)).sum() for l,g1 in enumerate([f0,f1,f2]) for m,g2 in enumerate([f0,f1,f2]) for n,g3 in enumerate([f0,f1,f2]) if l+m+n==2)
    mixed=0.
    for u in range(3):
        x=-v[(u+1)%3]*pow(v[u],-1,p)%p
        k0=scale(f0,x)*scale(f0,1-x)
        mixed+=3*(f2*k0).sum().real
        if not u:mm.append(k0);coeff.append(x)
    aa.append(M[2])
    errs.append(abs(pu+mixed-term))
 q=X=I[:,None];Y=I
 err2=[]
 for i,j in zip(range(len(mm)-1),range(1,len(mm))):
    x,t=coeff[i],coeff[j];a=x*(1-x)%p;b=t*(1-t)%p
    mask=(a*(4*X**2-1)-b*(4*Y**2-1))%p==0
    H=(a*(4*X**2-1)*((1-2*x)*X-(1-2*t)*Y))%p
    check=e[(np.outer(I[1:]**4%p,H[mask]))%p].sum()/p**2
    val=(mm[i][1:]*mm[j][1:]).sum()
    err2.append(abs(check-val))
 print(p,len(aa),max(errs),max(err2))
for p in (31,37,43,61,73,97):test(p)
