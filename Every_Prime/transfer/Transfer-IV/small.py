"""SPDX-License-Identifier: Apache-2.0. Numerical test against the direct sextic definition."""
from driver import *
import numpy as np
for p in (13,37,73):
    S=[i for i in range(1,p-1) if min(b*pow(a,-1,p)%p for a,b,_ in permutations((1,i,p-1-i)))==i]
    vals,idx,wt=np.unique(np.arange(p)**4%p,return_inverse=True,return_counts=True)
    h=len(vals)
    rng=np.random.default_rng(p)
    z=rng.normal(size=h)+1j*rng.normal(size=h)
    z/=np.linalg.norm(z[idx])
    u=[(round(x.real*D),round(x.imag*D)) for x in z]
    z=np.array([(a+1j*b)/D for a,b in u])[idx]
    inp=[p,h,len(S),*idx,*S]
    for tbl in (roots(p),roots(16384),u):
        for a,b in tbl:inp.extend((a,b))
    out=subprocess.run([str(Path('mark').resolve())],input=(' '.join(map(str,inp))+'\n').encode(),stdout=subprocess.PIPE,check=True)
    res=np.frombuffer(out.stdout,dtype=np.int64).reshape(len(S),-1)
    step,i,j=np.indices((p,p,p)).reshape(3,-1)
    error=0
    for r,s in enumerate(S):
        k=(-i-s*j-step*(1+s+s*s))*pow(-1-s,-1,p)%p
        a=np.stack([i,j,k]);b=(a+np.array([[1],[s],[-1-s]])*step)%p
        Y=z[a];Q=z[b].prod(axis=0).conj()
        value=(Y.prod(0)*Q).sum()*p
        d=np.zeros(h,complex)
        for l in range(3):
            np.add.at(d,idx[a[l]],2*p*(Q*Y[l-1]*Y[l-2]).conj())
        err=max(abs(res[r,0]/(3*2**55)-value),np.linalg.norm(res[r,1:]/2**40-np.r_[d.real,d.imag]))
        error=max(error,err)
    print('direct enumeration',p,'max discrepancy',error)
    assert error<1e-8
