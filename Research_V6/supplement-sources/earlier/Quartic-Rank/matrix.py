"""Data for the integer Weyl evaluator. Only standard library modules."""
from math import isqrt
from itertools import permutations
from pathlib import Path
from functools import lru_cache
import subprocess,json
HERE=Path(__file__).resolve().parent
D=1<<60
P=10**40
def require(test,what):
    if not test:raise ValueError(what)
def ratios(p):
    return [s for s in range(1,p-1) if all(s<=b*pow(a,-1,p)%p for a,b,_ in permutations((1,s,-1-s)))]
def prime(p):
    return p>1 and all(p%k for k in range(2,isqrt(p)+1))
def layout(p):
    fourth=[pow(i,4,p) for i in range(p)]
    values=sorted(set(fourth))
    ids={v:k for k,v in enumerate(values)}
    indices=[ids[v] for v in fourth]
    return values,indices,[indices.count(i) for i in range(len(values))]
def n2(x,weights):
    return sum(u*u*k for u,k in zip(x,weights,strict=True))
@lru_cache(None)
def roots(p):
    atan=lambda m:sum(((-1)**k*P)//((2*k+1)*m**(2*k+1)) for k in range(40))
    tau=32*atan(5)-8*atan(239)
    table=[]
    for j in range(p):
        t=tau*(j if 2*j<p else j-p)
        a,b=P,0
        for k in range(70,0,-1):
            a,b=P+(-b*t)//(k*p*P),a*t//(k*p*P)
        table.append(((a*D+P//2)//P,(b*D+P//2)//P))
    return table
def initial(p,values):
    r=roots(p)
    scale=isqrt(P*P//p)
    return [(r[(-x)%p][j]*scale+P//2)//P for j in (0,1) for x in values]
def validate(p,path):
    require(577<=p<=1024 and prime(p) and p%3==1,'range')
    vals,idx,w=layout(p)
    h=len(w)
    require(len(path)==3 and initial(p,vals)==path[0],'start')
    for x in path:
        require(len(x)==2*h and all(type(t) is int for t in x),'format')
        require(max((x[i]**2+x[i+h]**2)*400 for i in range(h))<=D*D,'coordinate')
        require(99999**2*D**2<=10**10*n2(x,w*2)<=100001**2*D**2,'norm')
    return vals,idx,w
def compute(p,path,exe=None):
    vals,idx,w=validate(p,path)
    h=len(w); ss=ratios(p)
    data=[p,h,len(ss),len(path),*idx,*ss]
    for tbl in [roots(p),roots(2048)]:
        for a,b in tbl:data.extend((a,b))
    for x in path:
        for i in range(h):data.extend((x[i],x[i+h]))
    return subprocess.run([str(exe or HERE/'transform')],input=' '.join(map(str,data))+'\n',
                     capture_output=True,text=True,check=True).stdout
