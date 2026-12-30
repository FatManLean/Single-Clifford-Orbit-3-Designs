"""Direct numerical tests for factorization, core moments and character transfer."""
from edge import data
from fractions import Fraction as F
import numpy as np
from math import comb
from collections import defaultdict
def moments(n):
    # free compression cumulants of symmetric Bernoulli
    m=[F(1)]
    for k in range(1,n+1):
        z=F(0)
        for j in range(1,k//2+1):
            v=np.polynomial.polynomial.polypow(np.array(m,dtype=object),2*j)
            z+=F((-1)**(j-1)*comb(2*j-2,j-1),j*6**(2*j-1))*v[k-2*j]
        m.append(z)
    return m
def run(p):
    x,e,l,S,g,eta,K=data(p);m=p-1;n=len(S)
    nu=np.exp((2j*np.pi/6)*(np.arange(m)%6))
    h=lambda u:nu**u*np.where(e==1,0,eta[l[(1-e)%p]])/np.sqrt(p)
    H=np.fft.fft(h(5))*np.fft.fft(h(1))
    fk=np.fft.fft(K)
    err=np.abs(H-fk);err[::m//6]=0
    assert max(err)<1e-8
    r=l[27*pow(4,-1,p)%p];chi=nu[l[2]]**2
    f=eta[S]*K[(S-r)%m]
    X=np.column_stack([*[nu[S]**j for j in range(6)],np.sqrt(p)*f])*np.sqrt(6/p)
    T=np.zeros((7,7),complex);T[0,0]=2/3;T[2,4]=chi/6;T[4,2]=np.conj(chi)/6
    T2=np.diag([5/36]*7);T2[0,0]+=1/3
    def apply(U):
        v=np.zeros((m,U.shape[1]),complex);v[S]=U
        return eta[S,None]*np.fft.ifft(fk[:,None]*np.fft.fft(v,axis=0),axis=0)[S]
    Y=apply(X);E=[np.max(abs(Q))*np.sqrt(p) for Q in [X.conj().T@X-np.eye(7),X.conj().T@Y-T,Y.conj().T@Y-T2]]
    print(p,'generic factor error %.3g'%max(err),'sqrt(p) max errors in 3 centered moment matrices',' '.join('%.5f'%z for z in E),flush=True)
    if p<=5100:
        V=eta[S,None]*K[(S[:,None]-S)%m]
        assert np.max(abs(Y-V@X))<1e-8
        z=np.linalg.eigvalsh(V)
        if p>1000: print('empirical centered moments',' '.join('%.7f'%np.mean(z**j) for j in range(1,9)))
if __name__=='__main__':
    print('limit centered moments k=0..8',*[str(i) for i in moments(8)])
    for p in [103,499,1039,2011,5023,20011,100003,300007]:run(p)
