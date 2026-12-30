"""Floating-point values of the line tests at an even vector, written for the review without any code from this repository.
Points are grouped by lines through the origin: F(a, a r) for fixed r is stored in order of log a, so each test is a sum
of products of three shifted copies of one row.  lines.c does the sums.  Used by residuals.py and explicit_state.py."""
import ctypes, os, subprocess, tempfile
import numpy as np
from numpy.fft import ifft
HERE = os.path.dirname(os.path.abspath(__file__)); _d = tempfile.mkdtemp(); _so = os.path.join(_d, 'lines.so')
subprocess.run(['gcc', '-O3', '-march=native', '-ffast-math', '-fopenmp', '-shared', '-fPIC', '-o', _so, os.path.join(HERE, 'lines.c')], check=True)
LN = ctypes.CDLL(_so)
def isp(n): return n>1 and all(n%k for k in range(2,int(n**.5)+1))
def classes(p):
    seen=np.zeros(p,bool);R=[]
    for s in range(1,p-1):
        if seen[s]: continue
        R.append(s);i=pow(s,-1,p);j=pow(1+s,-1,p)
        for q in (s,i,-1-s,(-1-s)*i,-j,-s*j): seen[q%p]=True
    return np.array(R,dtype=np.int64)
def tests(x,S):
    p=len(x);h=(p-1)//2;m=p-1;inv2=(p+1)//2
    assert np.abs(x[1:]-x[1:][::-1]).max()<1e-15
    fac=[f for f in range(2,m+1) if m%f==0 and isp(f)];g=next(g for g in range(2,p) if all(pow(g,m//f,p)!=1 for f in fac))
    E=np.empty(m,np.int64);e=1
    for i in range(m): E[i]=e;e=e*g%p
    lg=np.zeros(p,np.int64);lg[E]=np.arange(m);t=np.arange(p,dtype=np.int64);T=np.empty((p+1,2*h));xc=np.conj(x)
    # F(a,b)=sum_j x_{j-a/2} conj x_{j+a/2} e(bj)  (real for even x)
    f0=ifft(np.abs(x)**2).real*p;T[p,:h]=f0[E[:h]]
    for i in range(h):
        a=E[i];d=a*inv2%p;F=ifft(x[(t-d)%p]*xc[(t+d)%p]).real*p;T[:p,i]=F[t*a%p]
    T[:,h:]=T[:,:h];ls=(lg[S]%h).astype(np.int32);lt=(lg[(-1-S)%p]%h).astype(np.int32);out=np.zeros(len(S));P=ctypes.c_void_p
    LN.lines(p,len(S),ls.ctypes.data_as(P),lt.ctypes.data_as(P),T.ctypes.data_as(P),ctypes.c_double(f0[0]),out.ctypes.data_as(P));return out
