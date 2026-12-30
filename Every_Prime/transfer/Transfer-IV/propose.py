"""SPDX-License-Identifier: Apache-2.0. Numerical proposal, never used for acceptance."""
import os,sys
os.environ["OPENBLAS_NUM_THREADS"]="3"
from pathlib import Path
import numpy as np
from scipy.fft import ifft,fft
from scipy.linalg import solve
import json
from itertools import permutations
def rows(p):
    return [s for s in range(1,p-1) if min(b*pow(a,-1,p)%p for a,b,t in permutations((1,s,p-1-s)))==s]
def make(p,c,save=False):
    S=rows(p);n=len(S);m=p-1;x=np.arange(p)
    g=next(i for i in range(2,p) if len({pow(i,j,p) for j in range(m)})==m)
    E=np.array([pow(g,j,p) for j in range(m)])
    log=np.zeros(p,int);log[E]=np.arange(m)
    i4=x**4%p
    w=np.exp(-2j*np.pi*(c*i4%p)/p)/np.sqrt(p)
    spec=(m*ifft(np.exp(2j*np.pi*(pow(6,-1,p)*E%p)/p)))**3/p
    M=np.array([np.bincount((1+(x**3-(1+s+s*s)*x)*pow(-s*(s+1),-1,p))%p,minlength=p) for s in S])
    B=fft(M[:,E])*spec
    B[:,0]=2-p*(3-M[:,0])
    C=fft(B)[:,log[(2*pow(3*c,-1,p)*i4[1:])%p]]*6/(m*p)
    del M,B
    gram=(C@C.conj().T).real
    f=np.full(n,4*m/(p*(p+2)))
    print('p c sigma',p,c,np.linalg.eigvalsh(gram)[0]**.5,flush=True)
    r=np.unique(i4,return_index=True)[1]
    y=w.copy()
    for step in [1,2]:
        t=solve(gram,f,assume_a='pos')
        z=-C.conj().T@t
        print('step',step,'q*step',np.sqrt(p)*np.linalg.norm(z),'p*step',p*np.linalg.norm(z),'q*F',np.sqrt(p)*np.linalg.norm(f),'p*F',p*np.linalg.norm(f),flush=True)
        y+=w*ifft(np.r_[0,z])*p
        if save:
            T=np.rint(np.stack([y[r].real,y[r].imag],axis=1)*2**55).astype(np.int64)
            Path(f'center{p}-{c}-{step}.json').write_text(json.dumps(T.tolist(),separators=(',',':'))+'\n')
        if step==2:break
        h=m//2; L=np.empty((p+1,h))
        L[p]=p*ifft(abs(y)**2).real[E[:h]]
        for i in range(0,h,128):
            u=E[i:min(i+128,h),None];j=u*((p+1)//2)%p
            a=p*ifft(y[(x-j)%p]*y[(x+j)%p].conj(),axis=1,workers=6).real
            L[:p,i:i+len(u)]=np.take_along_axis(a,u*x%p,axis=1).T
        # Sums on punctured lines by compiled reduction
        import ctypes as ct
        k=ct.CDLL(str(Path('eval.so').absolute())).values;k.restype=None
        k.argtypes=[ct.c_int,ct.c_int]+[ct.c_void_p]*4
        a=(log[S]%h).astype(np.int32);b=(log[m-np.array(S)]%h).astype(np.int32)
        out=np.empty((p+1,n))
        k(p,n,*[v.ctypes.data for v in [a,b,L,out]])
        f=2*out.sum(0)-2*m/(p+2)*np.linalg.norm(y)**6
    print('step2 ratio with K=100',200*np.sqrt(p)*np.linalg.norm(z)/np.linalg.eigvalsh(gram)[0]**.5,flush=True)
if __name__=='__main__':
    for v in sys.argv[1:]:make(*map(int,v.split(',')),save=True)
