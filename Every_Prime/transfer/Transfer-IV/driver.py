"""SPDX-License-Identifier: Apache-2.0. Generate tables, launch the bounded evaluator."""
from math import isqrt
from itertools import permutations
import json,subprocess,sys
from pathlib import Path
D=1<<60
def roots(p):
    R=1<<128
    def angle(t):
        return sum((-1)**i*(R//((2*i+1)*t**(2*i+1))) for i in range(36))
    tau=32*angle(5)-8*angle(239)
    assert 6*R<tau<7*R
    pairs=[]
    for j in range(p):
        t=tau*(j if 2*j<p else j-p)//p
        a,b=R,0
        for i in range(70,0,-1):
            a,b=R-b*t//(R*i),a*t//(R*i)
        pairs.append(((a+(1<<67))>>68,(b+(1<<67))>>68))
    return pairs
def data(path):
    p,c,k=map(int,Path(path).stem[6:].split('-'))
    assert 7<=p<=5550 and p%6==1 and all(p%j for j in range(2,isqrt(p)+1))
    S=[i for i in range(1,p-1) if min(b*pow(a,-1,p)%p for a,b,_ in permutations((1,i,p-1-i)))==i]
    z=[pow(i,4,p) for i in range(p)]
    vals=sorted(set(z)); index={u:i for i,u in enumerate(vals)}
    ix=[index[u] for u in z];h=len(vals)
    wt=[ix.count(i) for i in range(h)]
    X=json.loads(Path(path).read_text())
    assert wt==[1]+[4]*(h-1) and len(X)==h and all(len(pair)==2 and all(type(t)==int and 128*abs(t)<3<<55 for t in pair) for pair in X)
    z=[(a*32,b*32) for a,b in X]
    n2=sum((a*a+b*b)*m for (a,b),m in zip(z,wt))
    assert 999*D*D<1000*n2<1001*D*D
    return p,c,S,vals,ix,wt,z,n2
def run(path,exe):
    p,c,S,vals,ix,wt,z,n2=data(path)
    inp=[p,len(z),len(S),*ix,*S]
    for tbl in (roots(p),roots(16384),z):
        for x,y in tbl:inp.extend([x,y])
    assert len(S)==(p+5)//6
    with open(Path(path).with_suffix('.bin'),'wb') as f:
        subprocess.run([str(Path(exe).resolve())],input=(' '.join(map(str,inp))+'\n').encode(),stdout=f,check=True)
if __name__=='__main__':run(sys.argv[1],sys.argv[2])
