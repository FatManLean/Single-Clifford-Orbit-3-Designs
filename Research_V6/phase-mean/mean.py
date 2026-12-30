"""Fixed-input average of full relative quadratic coefficient. Real polarization."""
import numpy as np
from itertools import permutations
def rows(p):
    return [s for s in range(1,p-1) if all(s<=b*pow(a,-1,p)%p for a,b in permutations((1,s,-1-s),2))]
def setup(p,S):
    j=np.arange(p); omega=next(i for i in range(2,p) if pow(i,3,p)==1)
    R=S.index(1);I=S.index(omega)
    g=next(g for g in range(2,p) if len({pow(g,i,p) for i in range(p-1)})==p-1)
    E=np.array([pow(g,i,p) for i in range(p-1)])
    L=np.zeros(p,dtype=int);L[E]=j[:-1]
    D=np.array([[1+2*s,-2-s,1-s] for s in S])%p
    Y=(L[D]-L[np.roll(D,1,axis=1)])%(p-1)
    mask=(D!=0)&(np.roll(D,1,axis=1)!=0)
    def mean(z):
        a=z.real
        t=np.mean(abs(z)**2);A=np.mean(a*a);T=abs(z[0])**2
        ac=np.fft.ifft(abs(np.fft.fft(a[E]))**2).real
        ac=(ac+a[0]**2)/p
        S1=(mask*ac[Y]).sum(axis=1)
        C=3*4*(p-1)/(p*(p+2))*t-24*A/p+6*(T-t+4*(a[0]**2-A))/(p*(p-1))
        v=C-12*S1/(p-1)
        v[R]+=3*(p*t-T+t)/(p-1)
        v[I]+=6*p/(p-1)*np.mean(z*z[omega*j%p]).real
        return v
    return mean
def optimum(p):
    b=12*(p-1)/(p*(p+2))-6/(p*(p-1))
    return np.sqrt((3+6/(p-1)+b)**2+(-6*p/(p-1)+b)**2+((p+5)//6-2)*b*b)
