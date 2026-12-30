"""Optional diagnostic only, using NumPy. Set OPENBLAS_NUM_THREADS=2.
Run python3 -B trial.py 61,1 271,1 313,1
Large cases such as 4297,5 and 4327,1 are computationally expensive.
"""
from itertools import permutations
from math import isqrt
import sys
import numpy as np
def reps(p):
    seen=set()
    for s in range(1,p-1):
        if s not in seen:
            seen.update(b*pow(a,-1,p)%p for a,b in permutations((1,s,-1-s),2))
            yield s
def run(p,c):
    assert p%6==1 and all(p%d for d in range(2,isqrt(p)+1)) and 0<c<p
    rows=list(reps(p)); n=len(rows); x=np.arange(p,dtype=np.int64)
    m=p-1
    for g in range(2,p):
        log=np.zeros(p,dtype=np.int64)
        E=np.empty(m,dtype=np.int64)
        t=1
        for j in range(m):
            E[j]=t;log[t]=j
            t=t*g%p
            if t==1:break
        if j==m-1:break
    w=np.exp((-2j*np.pi/p)*(c*(x**4%p)%p))/np.sqrt(p)
    # closed quartic derivative
    a=m*np.fft.ifft(np.exp((2j*np.pi/p)*(E*pow(6,-1,p)%p)))
    freq=log[(2*pow(3*c,-1,p)*(x[1:]**4%p))%p]
    J=np.empty((n,2*m))
    C=np.empty((n,m));b=np.empty(n)
    for i,s in enumerate(rows):
        U=(1+s+s*s)%p
        V=-s*(1+s)%p
        M=np.bincount((1+(x**3-U*x)*pow(V,-1,p))%p,minlength=p)
        coeff=(a**3/p)*np.fft.fft(M[E])
        coeff[0]=2-p*(3-M[0])
        C[i]=M[1:]-M[1:].mean();b[i]=coeff[0].real
        B=np.fft.fft(coeff)[freq]/m
        J[i]=np.r_[B.real,-B.imag]*6/p
    H=[h for h in range(1,p) if pow(h,4,p)==1]
    A=np.unique(np.min([(x*h)%p for h in H],axis=0))
    def evaluate(z,deriv=False):
        # parity and fourth-root symmetry are checked, not imposed on the iterates
        assert all(np.max(abs(z-z[(x*h)%p]))<1e-11 for h in H)
        f=np.empty((p,p))
        def parts(shifts):
            for a in range(0,len(shifts),80):yield shifts[a:a+80,None]
        for u in parts(x):
            d=u*((p+1)//2)%p
            f[u[:,0]]=p*np.fft.ifft(z[(x-d)%p]*z[(x+d)%p].conj(),axis=1).real
        N=np.linalg.norm(z)**2
        F=np.zeros(n)
        D=np.empty_like(J) if deriv else None
        if not deriv:
            # Sum along all punctured lines in logarithmic order, then use parity.
            values=f[E[:m//2,None],E[:m//2,None]*x%p]
            v=np.ascontiguousarray(np.vstack((values.T,f[0,E[:m//2]])))
            v=np.tile(v,(1,2))
            for i,s in enumerate(rows):
                l=log[s]%(m//2);r=log[-1-s]%(m//2)
                F[i]=N**3+2*np.einsum('ij,ij,ij',v[:,:m//2],v[:,l:l+m//2],v[:,r:r+m//2])
        else:
            for i,s in enumerate(rows):
                t=p-1-s;si=pow(s,-1,p);ti=pow(t,-1,p)
                B=np.zeros(p,complex)
                for u in parts(A):
                    def h(k):
                        return f[(u*k)%p,(x*k)%p]
                    v=h(s)*h(t)
                    wgt=np.where(u==0,1,len(H))
                    F[i]+=(wgt*v*f[u[:,0]]).sum()
                    M=v+h(si)*h(si*t%p)+h(ti)*h(ti*s%p)
                    d=u*((p+1)//2)%p
                    tmp=p*np.fft.ifft(M,axis=1)
                    tmp=np.take_along_axis(tmp,(x+d)%p,axis=1)*z[(x+u)%p].conj()
                    if u[0,0]==0:B+=tmp[0];tmp=tmp[1:]
                    b=tmp.sum(axis=0)
                    for k in H:B+=b[k*x%p]
                b=p*np.fft.ifft((2*B-18*p/(p+2)*N**2*z.conj())*w)[1:]
                D[i]=np.r_[b.real,-b.imag]
        return F-3*p/(p+2)*N**3,D
    y=w.copy()
    f=np.full(n,4*(p-1)/p/(p+2))
    if p<350:
        f0,J0=evaluate(y,True)
        assert np.max(abs(J-J0))<1e-10 and np.max(abs(f0-f))<1e-10
    M=J@J.T
    for _ in range(3):
        v=-J.T@np.linalg.solve(M,f)
        y+=w*(p*np.fft.ifft(np.r_[0,v[:m]+1j*v[m:]]))
        f=evaluate(y)[0]
    print(p,c,'scaled displacement and residual',np.sqrt(p)*np.linalg.norm(y-w),p**1.5*np.linalg.norm(f),flush=True)
    F,D=evaluate(y,True)
    assert np.max(abs(f-F))<1e-9
    mu=C@C.T/p+np.outer(b,b)/(p*p*m)
    def mineig(X,Y):
        L=np.linalg.cholesky(Y)
        A=np.linalg.solve(L,X)
        A=np.linalg.solve(L,A.T)
        return np.linalg.eigvalsh((A+A.T)*0.5)[0]
    print(p,c,'p times transfer, symmetric comparison',p*mineig(M/36,mu),mineig(D@J.T,M),flush=True)
    print(p,c,'scaled derivative',np.sqrt(p*np.linalg.eigvalsh(D@D.T)[0]),flush=True)
if __name__=='__main__':
    for arg in sys.argv[1:]:run(*map(int,arg.split(',')))
