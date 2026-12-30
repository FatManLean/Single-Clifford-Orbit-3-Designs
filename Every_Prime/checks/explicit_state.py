"""Explicit state of lift/Explicit-Correction.pdf (update 6) at c = 1: displacement, linear error, nonlinear remainder
N_lambda and total residual, for lambda = 1 and 4/5.  Separate code from lift/: the Gram column comes from integer point
counts, the vector from its Fourier formula, and the residual from line_tests.py.  Floating point, not a proof.
usage: python3 -B explicit_state.py 5011 5023 ...   (primes 7 or 19 mod 24)
       python3 -B explicit_state.py --lam 0 5011 5023 ...   (other lambdas, comma-separated; 0 is h_0)"""
import sys
import numpy as np
from line_tests import classes, isp, tests
def run(p,lams=(1.,.8)):
    assert p%24 in (7,19);S=classes(p);n=len(S);m=p-1;dl=4*m/(p*(p+2));t=np.arange(p,dtype=np.int64)
    def M(s):
        s=int(s);U=(1+s+s*s)%p;Vi=pow(-s*(1+s)%p,-1,p);return np.bincount((1+((t*t%p*t-U*t)%p)*Vi)%p,minlength=p)
    MR=M(1);a=np.array([int(s)==1 for s in S]);assert a[0] and a.sum()==1
    col=np.empty(n);DR=MR[1:]-(p-2)/m
    for k,s in enumerate(S): col[k]=((M(s)[1:]-(p-3+a[k])/m)@DR+(2-p*a[k])*(2-p)/(p*m))/p
    g=col[0];assert abs(g-(1-3/p-4/p**2))<1e-12
    # K(t) by multiplicative convolution
    gen=next(q for q in range(2,p) if all(pow(q,m//f,p)!=1 for f in {f for f in range(2,m+1) if m%f==0 and isp(f)}))
    E=np.empty(m,np.int64);e=1
    for i in range(m): E[i]=e;e=e*gen%p
    lg=np.zeros(p,np.int64);lg[E]=np.arange(m);ee=np.exp(2j*np.pi*np.arange(p)/p);i6=pow(6,-1,p)
    A=np.fft.fft(ee[E*i6%p])**3/p; A[0]=0;K=np.fft.ifft(A)         # centred: trivial character removed
    kk=np.arange(1,p);k4=kk*kk%p;k4=k4*k4%p;tk=2*pow(3,-1,p)*k4%p
    j4=t*t%p;j4=j4*j4%p;w=np.exp(-2j*np.pi*j4/p)/np.sqrt(p)
    h0=w*np.fft.ifft(np.r_[0,-dl*m*np.conj(K[lg[2*tk%p]])/(12*p)])*p
    # J^T e_R in the same basis: (6/p) conj(B_R(t_k)), B_R(t)=b/m+sum_u M_R(u) K(tu)
    # B(t) = b/m + sum_u M(u) K(tu), a correlation in log coordinates
    B=np.fft.ifft(A*np.fft.fft(MR[E[(-np.arange(m))%m]].astype(float)))+(2-p)/m
    q=w*np.fft.ifft(np.r_[0,(6/p)*np.conj(B[lg[tk]])])*p
    out=[p,p%24]
    for lam in lams:
        h=h0-lam*dl/(72*g)*q;y=w+h;V=tests(y,S);F=V-3*p/(p+2)*np.vdot(y,y).real**3
        L=dl/2*((np.arange(n)==0)-lam*col/g);s=np.sqrt(p)/(dl*np.sqrt(n))
        out+=[lam,'d %.5f'%(np.linalg.norm(h)*p**.5),'lin %.5f'%(np.linalg.norm(L)*s),'N %.5f'%(np.linalg.norm(F-L)*s),'tot %.5f'%(np.linalg.norm(F)*s)]
    print(*out,flush=True)
if __name__ == '__main__':
    a=sys.argv[1:];lams=(1.,.8)
    if a and a[0]=='--lam': lams=tuple(map(float,a[1].split(',')));a=a[2:]
    for p in map(int, a): run(p,lams)
