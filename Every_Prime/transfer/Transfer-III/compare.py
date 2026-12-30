"""SPDX-License-Identifier: Apache-2.0. Numerical only. Independent Fourier cross-check."""
from phase import primes,rows
import numpy as np
from math import isqrt
from pathlib import Path
assert __debug__
records=[list(map(int,t.split())) for t in Path(__file__).with_name('phase.log').read_text().splitlines()[1:]]
assert sorted(set(r[0] for r in records))==primes()
for p in primes():
    m=p-1
    arr=[row for row in records if row[0]==p]
    assert len(arr)==(4 if p%24==1 else 2)
    gen=next(g for g in range(2,p) if len(set(pow(g,i,p) for i in range(m)))==m)
    powers=np.array([pow(gen,j,p) for j in range(m)])
    log=np.zeros(p,dtype=int)
    log[powers]=np.arange(m)
    z=np.arange(p)
    count=[]
    for s in rows(p):
        v=-s*(s+1)%p
        count.append(np.bincount((1+z*(z*z-1+v)*pow(v,-1,p))%p,minlength=p))
    counts=np.array(count,dtype=float)
    x=counts-1
    target=(x@x.T)/p-4*(p+1)/p**2
    target[0,:]+=2/p
    target[:,0]+=2/p
    a=m*np.fft.ifft(np.exp(2j*np.pi/p*(powers*pow(6,-1,p)%p)))
    f=np.fft.fft(counts[:,powers])*((a**3)/p)
    f[:,0]=2
    f[0,0]-=p
    B=np.fft.fft(f)/m
    avg=0
    for _,c,cols,b,t,l in arr:
        assert t==isqrt((b*10**6)//2**40) and l==(t-1)**2
        idx=log[(2*pow(3*c,-1,p)*(powers**4%p))%p]
        idx=np.unique(idx)
        D=B[:,idx]
        A=np.hstack((D.real,D.imag))*2/p
        G=A@A.T
        avg=avg+G/len(arr)
        mu=np.linalg.eigvalsh(G)[0]
        print(p,c,'min %.10f gap %.10f'%(mu,mu-l/1e6),flush=True)
        assert mu>l/1e6
    err=np.max(abs(avg-target))
    print('mean error %.3e'%err,flush=True)
    assert err<1e-8
