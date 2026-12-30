"""Multiplicative Fourier coefficients of the centered, polarized quadratic.
Odd primes 1 mod 3. The two inputs are relative arrays, with no normalization.
"""
import numpy as np
from scipy.fft import fft,ifft
from itertools import combinations,product
def transform(p,S,E,x,y,workers=5):
    m=p-1; F=np.arange(p); J=np.arange(m);L=np.zeros(p,int);L[E]=J
    inv=np.r_[0,[pow(t,-1,p) for t in range(1,p)]]
    root=np.exp(-2j*np.pi*J/m)
    gamma=ifft(np.exp(2j*np.pi*E/p))*m/(p*p*m)
    ans=[]
    v=np.array([[1,s,p-1-s] for s in S])
    d=np.roll(v,-1,axis=1)-np.roll(v,1,axis=1)
    forms=np.concatenate((np.stack([-v*((p+1)//2),d],axis=-1),np.stack([v*((p+1)//2),d],axis=-1)),axis=1)%p
    V=(3*v.prod(axis=1))%p
    def forward(Z):return fft(Z,axis=1,workers=workers)
    def backward(Z):return ifft(Z,axis=1,workers=workers)
    for pure in [True,False]:
        def xy(i,j):
            if pure:return (x[i]*y[j]+y[i]*x[j])/2
            return (x[i]*np.conj(y[j])+y[i]*np.conj(x[j]))/2
        diag=fft(xy(E,E))
        ell=np.arange(m//np.gcd(4,m))
        blocks=np.empty((len(ell),p),complex)
        for l in range(0,p,128):
            i=E[None,:]*F[l:l+128,None]%p
            blocks[:,l:l+128]=forward(xy(i,(i+E)%p))[:,ell*np.gcd(4,m)].T
        A=np.r_[F,1];B=np.r_[(F+1)%p,1]
        def quotient(A,B):
            if pure:return A*B*(A+B)%p,(A-B)*(2*A+B)*(A+2*B)%p
            return (A-B)*(A*A+B*B)%p,(A-B)*A*B%p
        U,T=quotient(A,B)
        finite=np.where(T!=0)[0];z=U[finite]*inv[T[finite]]%p
        inf=np.where((T==0)&(U!=0))[0]
        sort=np.argsort(z);sz=z[sort];start=np.where(np.r_[True,sz[1:]!=sz[:-1]])[0]
        slots=list(combinations(range(3),2) if pure else product(range(3),range(3,6)))
        regular=[];special=[]
        for i,j in slots:
            a,b=forms[:,i].T;c,e=forms[:,j].T
            det=(a*e-c*b)%p;r=np.where(det!=0)[0]
            def P(t,u):
                A=(e*t-b*u)*inv[det]%p
                Q=(a*u-c*t)*inv[det]%p
                return V*A%p*((A*A-36*Q*Q)%p)%p
            if pure:
                al=P(1,1)*inv[2]%p;be=-P(0,1)*inv[2]%p
            else:
                al=-P(0,1)%p;be=(-P(1,2)-5*al)*inv[2]%p
            for l in [2,3,5]:
                aa,bb=quotient(l,l+1)
                assert np.all(P(l,l+1)[r]==(al[r]*aa+be[r]*bb)%p)
            regular.append((r,al[r],be[r]))
            for t in np.where(det==0)[0]:
                s=c[t]*inv[a[t]]%p
                assert s!=1
                def D(val):
                    u=(val-b[t]*F)*inv[a[t]]%p
                    P=V[t]*u%p*((u*u-36*F*F)%p)%p
                    return fft(np.bincount(L[P[P!=0]],minlength=m))
                special.append((t,inv[s-1],D(0),D(1)))
        O=np.zeros((m,len(S)),complex)
        for l in range(1,m,96):
            j=J[l:l+96];q=j[:,None]
            psi=root[(q*L)%m];psi[:,0]=0
            chi_fft=forward(psi[:,(-F)%p])
            C=blocks[(4*j%m)//np.gcd(4,m)]
            W=backward(forward(C)*chi_fft)
            # [1:1] uses the same translation sum at A=B
            # sum_h psi(h)X(h+A,h+A) at A=lambda
            vec=fft(xy(F,F))
            Y=backward(chi_fft*vec)
            w1=(Y[:,E]*root[(3*q*J)%m]).sum(axis=1)
            W=np.column_stack([W,w1])
            D=np.zeros((len(j),p),complex)
            D[:,sz[start]]=np.add.reduceat(W[:,finite[sort]]*psi[:,T[finite[sort]]],start,axis=1)
            Q=backward(forward(D)*chi_fft)
            rinf=(W[:,inf]*psi[:,U[inf]]).sum(axis=1)
            Dsum=D.sum(axis=1)
            slab=O[l:l+len(j)]
            for r,al,be in regular:
                slab[:,r]+=psi[:,al]*(Q[:,(-be*inv[al])%p]+rinf[:,None])
                zero=al==0
                if np.any(zero):slab[:,r[zero]]+=psi[:,be[zero]]*Dsum[:,None]
            for t,r,d0,d1 in special:
                slab[:,t]+=d0[j]*diag[j]+d1[j]*W[:,r]*psi[:,r]**3
            slab*=gamma[j,None]
        ans.append(O)
    return ans[0]+np.conj(ans[0][-J])+ans[1]
