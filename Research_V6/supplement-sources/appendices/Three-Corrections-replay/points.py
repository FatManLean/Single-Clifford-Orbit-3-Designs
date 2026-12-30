"""Inputs for the three-step certificate. Python 3.10+, NumPy, g++."""
import os
os.environ['OPENBLAS_NUM_THREADS']='1'
import numpy as np
from math import isqrt
from pathlib import Path
from fractions import Fraction as Q
import tempfile,json,subprocess,sys
from itertools import permutations
from functools import lru_cache
HERE=Path(__file__).resolve().parent
D=1<<60
P=10**40
def require(test,what):
    if not test:raise ValueError(what)
def ratios(p):
    return [s for s in range(1,p-1) if all(s<=b*pow(a,-1,p)%p for a,b,_ in permutations((1,s,-1-s)))]
def prime(p):
    return p>1 and all(p%k for k in range(2,isqrt(p)+1))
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
def sq(z):return (z*z).sum()

p=4297
c=5
vals=sorted({pow(i,4,p) for i in range(p)})
h=len(vals)
ids=[vals.index(pow(j,4,p)) for j in range(p)]
weights=[ids.count(i) for i in range(h)]
reps=[ids.index(i) for i in range(h)]
rows=ratios(p)
n=len(rows)
def load(j):
    return json.loads((HERE/f"center{j}.json").read_text())
def prepare():
    data=[p,h,n,3,*ids,*rows]
    for T in [roots(p),roots(16384)]:
        for a,b in T:data.extend((a,b))
    for i in (1,2,3):
        X=load(i)
        require(len(X)==2*h and all(type(t) is int and abs(t)*50<D for t in X),"point size")
        m=[X[j]**2+X[h+j]**2 for j in range(h)]
        N=sum(t*k for t,k in zip(m,weights))
        require(9999*D**2<10000*N<10001*D**2,'norm')
        require(100*p*sum(t*t*k for t,k in zip(m,weights))<110*D**4,'fourth moment')
        for j in range(h):data.extend((X[j],X[j+h]))
    return ' '.join(map(str,data))+'\n'
if __name__=='__main__':print(prepare())
