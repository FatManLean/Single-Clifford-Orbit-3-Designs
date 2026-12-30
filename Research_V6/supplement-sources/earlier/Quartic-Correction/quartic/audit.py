"""Optional independent evaluation modulo q via the Weyl formula.
Requires NumPy. No shift orbit reduction and no packed integer products.
For each equation compare the residual and one directional derivative.
"""
from verify import parse,require,read_rows,rowdata,inventory,isqrt
from itertools import count
import numpy as np

def ratios(p):
    seen=set()
    for s in range(1,p-1):
        if s in seen: continue
        yield s
        todo={s}
        while todo:
            t=todo.pop()
            if t not in seen:
                seen.add(t)
                todo.update((p-1-t,pow(t,-1,p)))

def audit(rec,raw=None,full=False):
    p,x,D,cols,values,weights=parse(rec)
    if full:
        from failure import read,full_rows
        cols=list(range(len(x)))
        rows=[(r[0],r[1:]) for r in read(full_rows(x) if raw is None else raw)]
    else:
        rows=read_rows(rowdata(p,x,D,cols) if raw is None else raw,cols)
    q=next(q for q in count(4*p+1,4*p) if all(q%d for d in range(2,isqrt(q)+1)))
    def root(n):
        for i in range(2,q):
            v=pow(i,(q-1)//n,q)
            if v!=1 and (n!=4 or v*v%q!=1):
                return v
        raise ValueError("missing root")
    w,j=root(p),root(4)
    require(q<100000 and pow(w,p,q)==1 and w!=1 and j*j%q==q-1,'field')
    # Inner products below p*q^2. A final sum is below 3*p^2*q^2.
    idx=[values.index(pow(t,4,p)) for t in range(p)]
    v=np.asarray(x,dtype=np.int64)%q
    d=np.zeros_like(v)
    d[cols]=[pow(11,k+1,q) for k in range(len(cols))]
    def expand(v):
        a,b=np.split(v,2)
        return [(a[idx]+sign*j*b[idx])%q for sign in [1,-1]]
    y,ybar=expand(v)
    dy,dybar=expand(d)
    e=np.arange(p,dtype=np.int64)
    a,b=e[:,None],e[None,:]
    pw=np.array([pow(w,i,q) for i in range(p)],dtype=np.int64)
    kernel=pw[(a*b)%p]
    phase=pw[(a*b*((p+1)//2))%p]
    ids=(a+b)%p
    def f(left,right):
        return ((left[None,:]*right[ids]%q)@kernel%q)*phase%q
    z=f(y,ybar)
    dz=(f(dy,ybar)+f(y,dybar))%q
    def scale(mat,s):return mat[a*s%p,b*s%p]
    for (res,g),s in zip(rows,ratios(p),strict=True):
        t=p-1-s
        zs,zt=scale(z,s),scale(z,t)
        val=int((z*zs%q*zt).sum())
        slope=int((dz*zs%q*zt+z*scale(dz,s)%q*zt+z*zs%q*scale(dz,t)).sum())
        require(((p+2)*val-p*(res+3*D**6))%q==0,('value',p,s))
        der=sum(c*int(d[i]) for c,i in zip(g,cols,strict=True))
        require(((p+2)*slope-p*der)%q==0,('slope',p,s))
    return p,q,len(rows),'PASS'

def fullaudit(x,raw=None):
    return audit(dict(p=577,x=x,D=2**57,active=list(range(98))),raw,full=True)

if __name__=='__main__':
    for rec in inventory():print(*audit(rec),flush=True)
