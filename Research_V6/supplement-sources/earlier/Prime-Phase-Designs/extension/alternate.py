"""Auxiliary audit using finite-field Weyl transforms at one auxiliary prime.
For each sextic compare the residual and a directional derivative. This is
a consistency test only. check.py performs the exact inequalities.
"""
import json
from pathlib import Path
from math import isqrt
from itertools import count
import numpy as np
from check import fast_rows,representatives,require
HERE=Path(__file__).resolve().parent

def audit(record):
    x,p,D,cols = (record[k] for k in ('x','p','D','active'))
    rows=fast_rows(p,x,D,cols,HERE/'rows')
    q=next(q for q in count(2*p+1,2*p) if all(q%d for d in range(2,isqrt(q)+1)))
    w=next(v for i in range(2,q) if (v:=pow(i,(q-1)//p,q)) != 1)
    require(pow(w,p,q)==1 and q<50000 and p<=523, 'auxiliary field')
    # All residues reduced before further products. Matrix inner products
    # < 523*q^2; sums of p^2 pointwise products are < 523^2*q^2.
    e=np.arange(p,dtype=np.int64)
    a,b=e[:,None],e[None,:]
    pw=np.array([pow(w,int(i),q) for i in e],dtype=np.int64)
    kernel=pw[(a*b)%p]; phase=pw[(a*b*((p+1)//2))%p]
    v=np.asarray(x,dtype=np.int64)%q
    direction=np.zeros_like(v)
    direction[cols]=[pow(7,j+1,q) for j in range(len(cols))]
    def f(x,y):
        return (((x[None,:]*y[(a+b)%p]%q) @ kernel)%q)*phase%q
    z=f(v,v)
    dz=(f(v,direction)+f(direction,v))%q
    def scale(mat,s):return mat[(a*s)%p,(b*s)%p]
    for (res,g),s in zip(rows,representatives(p),strict=True):
        t=p-1-s
        zs,zt=scale(z,s),scale(z,t)
        L=int((z*zs%q*zt).sum())
        dL=int((dz*zs%q*zt+z*scale(dz,s)%q*zt+z*zs%q*scale(dz,t)).sum())
        require(((p+2)*L-p*(res+3*D**6))%q==0,'Weyl residual')
        slope=sum(c*int(direction[j]) for c,j in zip(g,cols,strict=True))
        require(((p+2)*dL-p*slope)%q==0,'Weyl derivative')
    print(p,q,len(rows),'PASS',flush=True)

if __name__=='__main__':
    for r in json.loads((HERE/'centers.json').read_text()):
        audit(r)
