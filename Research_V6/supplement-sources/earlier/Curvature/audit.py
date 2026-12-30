"""Separate floating-point check using Weyl sums over the entire grid."""
import os
os.environ['OPENBLAS_NUM_THREADS']='1'
import json
from pathlib import Path
from itertools import permutations
import numpy as np
def residual(p,z):
    z=z/np.linalg.norm(z)
    j=np.arange(p)
    a=j[:,None]
    f=p*np.fft.ifft(z*np.conjugate(z[(j+a)%p]),axis=1)*np.exp(2j*np.pi/p*((a*j*((p+1)//2))%p))
    def g(i):return f[(i*a)%p,(i*j)%p]
    R=[np.sum(f*g(s)*g(-1-s)) for s in range(1,p-1) if all(s<=v*pow(u,-1,p)%p for u,v,_ in permutations((1,s,-1-s)))]
    return np.array(R)-3*p/(p+2)
def audit():
    cases=json.loads(Path(__file__).with_name('six.json').read_text())
    worst=0;smallest=1e6
    for k,(g,c,h,w) in cases.items():
        p=int(k);x=np.array(w,dtype=float)/1e16
        ix=[0]*p
        for j in range(p-1):ix[pow(g,j,p)]=j%((p-1)//6)+1
        def f(x):
            z=x[:-1].astype(complex)
            z[c]+=1j*x[-1]
            return residual(p,z[ix])
        e=np.linalg.norm(f(x))
        H=np.delete(np.eye(len(x)),h,axis=0)
        J=np.array([(f(x+t*1e-6)-f(x-t*1e-6)).real/2e-6 for t in H])
        s=np.linalg.svd(J,compute_uv=False)[-1]
        if e>1e-10 or s<0.05:raise ArithmeticError(p)
        worst=max(worst,e);smallest=min(smallest,s)
    print('Numerical check only. Cases',len(cases),'largest norm',worst,'smallest singular value',smallest)
if __name__=='__main__':audit()
