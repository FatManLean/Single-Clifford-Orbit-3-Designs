"""SPDX-License-Identifier: Apache-2.0. Integer acceptance checks for the case in Transfer IV."""
import os
os.environ['OPENBLAS_NUM_THREADS']='3'
from driver import *
import numpy as np
from fractions import Fraction as F
assert __debug__
def length(x,d):
    # strict rational upper bound for the Euclidean norm
    return F(isqrt(sum(int(t)**2 for t in x)*10**40)+1,d*10**20)
def dot(a,b):
    assert a.dtype==b.dtype==np.int64
    assert a.shape[1]*int(abs(a).max())*int(abs(b).max())<2**53
    return (a.astype(float)@b.astype(float)).astype(np.int64)
def mul(a):
    high=a//1024;low=a%1024
    b=dot(high,low.T)
    assert int(abs(a).max())<1<<26 and a.shape[1]<3000
    assert (int(abs(high).max())*1024+1023)**2*a.shape[1]<2**62
    return dot(high,high.T)*2**20+(b+b.T)*1024+dot(low,low.T)
def positive(A):
    L=np.rint(np.linalg.cholesky(A.astype(float)-np.eye(len(A))*2**34)).astype(np.int64)
    assert int(abs(L).max())<1<<26
    Z=A-mul(L)
    assert int(abs(Z).max())<1<<45
    assert int((2*np.diag(Z)-abs(Z).sum(1)).min())>0
def check():
    path='center5113-11-2.json'
    p,c,S,vals,ix,wt,z,N=data(path);n=len(S);h=len(z)
    assert p==5113 and c==11 and n==853 and h==1279
    w=roots(p);rt=isqrt(D**2//p)
    dist2=sum(m*((a*D-rt*w[-c*u%p][0])**2+(b*D-rt*w[-c*u%p][1])**2) for (a,b),m,u in zip(z,wt,vals))
    assert p*dist2*1000**2<439**2*D**4
    print('scaled distance < 0.44')
    output=np.fromfile(Path(path).with_suffix('.bin'),np.int64).reshape(n,1+2*h)
    X=output[:,1:]
    assert int(abs(X).max())<512*(1<<40)
    assert all(sum(int(t)**2 for t in row)<(60<<40)**2 for row in X)
    den=3*(p+2)*D**6
    B=10**17
    b=[((int(v)*(p+2)*(D**6>>55)-9*p*N**3)*B+den//2)//den for v in output[:,0]]
    ferr=F(5,10**9)
    f=length(b,B)+ferr
    print('residual upper',float(f),'scaled by p',float(f*p),flush=True)
    assert f<F(1,10000)
    # exact centering of shared coordinates followed by division by sqrt(weight)
    q=1<<20
    col=list(zip([a for a,t in z]+[t for a,t in z],wt*2))
    C=[18*p*N*N*a*m for a,m in col]
    H=(p+2)*D**5
    # X in Q40. subtract centering at Q40 rounded first, then quantize.
    cent=np.array([(x*(1<<40)+H//2)//H for x in C],dtype=np.int64)
    norm=np.array([isqrt(m) for a,m in col],np.int64)*(1<<20)
    Z=(X-cent+norm//2)//norm
    G=mul(Z)
    I=np.eye(n,dtype=np.int64)
    print('numerical eigenvalue endpoints',np.linalg.eigvalsh(G/q**2)[[0,-1]],flush=True)
    positive(G-(11*q*q//10+1)*I)
    positive(19**2*q*q*I-G)
    print('quantized Gram between 1.1 and 361')
    # Bound the loss if the residual direction is discarded
    assert p*(length(b,B)-F(1,10**20)-ferr)>F('0.02925')
    a=np.rint(10**7*np.linalg.eigh(G/q**2)[1][:,0]).astype(np.int64).astype(object)
    assert sum(a*a)>0
    assert 10000*int(a@(G.astype(object)@a))<108**2*q*q*int(a@a)
    assert F('1.081')**2+F(64,p)<F('1.10')**2
    assert F('.02925')>F('1.10')/40
    print('p*norm(b)>0.02925, sqrt(min eig(G_true)+lambda)<1.10')
    print('norm-only replacement exceeds 1/40')

    # Trial dual vector; only the integer residual and step length matter.
    V=10**20
    v=np.rint(np.linalg.solve(G/q**2,np.array(b,float)/B)*V).astype(np.int64)
    u=Z.T.astype(object)@v.astype(object)
    r=G.astype(object)@v.astype(object)-np.array(b,object)*(V//B)*q*q
    l=length(u,V*q)
    err=length(r,V*q*q)+ferr
    a=(l+err)*F(20,19)
    print('primal',float(l),'defect',float(err),'p*sqrt(alpha) upper',float(p*a))
    print('trace upper',float(n*F(64,p)**2),'B upper',float((p*a)**2))
    assert n*F(64,p)**2<F(1,4)
    assert a*p<F('0.00918')<F(1,40)
    assert n*F(64,p)**2<F('.134')
    print('PASS 5113 phase 11')
if __name__=='__main__':check()
