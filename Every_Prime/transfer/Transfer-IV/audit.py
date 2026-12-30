"""SPDX-License-Identifier: Apache-2.0. Numerical audit using full uncompressed shifts."""
from driver import *
import numpy as np
from scipy.fft import ifft
path='center5113-11-2.json'
p,c,S,vals,ix,wt,z,N=data(path)
n=len(S);h=len(z)
x=np.array([complex(a,b)/D for a,b in z])[ix]
v=np.arange(p)
record=np.fromfile(Path(path).with_suffix('.bin'),np.int64).reshape(n,-1)
f=np.zeros((p,p))
for left in range(0,p,128):
    a=v[left:left+128,None];d=a*((p+1)//2)%p
    f[left:left+128]=p*ifft(x[(v-d)%p]*x[(v+d)%p].conj(),axis=1,workers=4).real
for r in [0,1,next(i for i,s in enumerate(S) if (s*s+s+1)%p==0)]:
    y=0.;g=np.zeros(p,complex)
    s=S[r];t=p-1-s
    for left in range(0,p,128):
        a=v[left:left+128,None];d=a*((p+1)//2)%p
        def rot(k):return f[(a*k)%p,(v*k)%p]
        mask=rot(s)*rot(t)
        y+=(mask*rot(1)).sum()
        for j,k in [(s,t),(t,s)]:
            b=pow(j,-1,p);mask+=rot(b)*rot(b*k%p)
        Y=ifft(mask,axis=1,workers=4)*p
        g+=2*(np.take_along_axis(Y,(v+d)%p,axis=1).conj()*x[(v+a)%p]).sum(0)
    G=np.zeros(h,complex);np.add.at(G,ix,g)
    e=abs(y-record[r,0]/(3*2**55));a=np.linalg.norm(record[r,1:]/2**40-np.r_[G.real,G.imag])
    print('row',r,'s',s,'value discrepancy',e,'gradient discrepancy',a,flush=True)
    assert e<1e-9 and a<1e-7
