"""A single nonreal class of size six. Exact counts and Newton balls."""
from counts import arr,need,cubic,make_index
import numpy as np
import json
from pathlib import Path
from itertools import permutations
from math import isqrt
D6=10**16
U6=10**10
def ratios(p):
    return [s for s in range(1,p-1) if all(s<=j*pow(i,-1,p)%p for i,j,_ in permutations((1,s,-1-s)))]
def evaluate(p,rec):
    g,k,f,x=rec
    need(k==1 and {pow(g,i,p) for i in range(p-1)}==set(range(1,p)),'generator or class')
    n=(p-1)//6+1
    need(len(x)==n+1 and f in range(n+1),'format')
    vals=arr(x)
    pts=np.zeros((2*n,n+1),dtype=int).astype(object)
    pts[:n,:n]=np.eye(n,dtype=int).astype(object);pts[n+k,n]=1
    x=pts@vals
    W=np.delete(pts,f,axis=1)
    w=arr(([1]+[6]*(n-1))*2)
    N=(w*x)@x
    need(999**2*D6**2<N*10**6<1001**2*D6**2,'norm')
    need(all(abs(y)*10**6>D6 for y in vals),'nonzero parameters')
    g0=np.zeros(p,dtype=np.int32)
    for i in range(p-1):g0[pow(g,i,p)]=1+i%(n-1)
    T,idx=make_index(n)
    t,dt=cubic(T,x,W)
    reps=[pow(g,j,p) for j in range(n-1)]
    # One representative per simultaneous dilation orbit. The
    # leading nonzero free label in (i,j,a) indexes the class.
    i,j,a=np.meshgrid(np.array([0]+reps),np.arange(p),np.arange(p),indexing='ij')
    use=(i!=0)|np.isin(j,reps)|((j==0)&np.isin(a,[0]+reps))
    i,j,a=[v[use] for v in [i,j,a]]
    need(len(i)*6-5==p**3 and i[0]==j[0]==a[0]==0,'orbit count')
    values=[];rows=[]
    for s in ratios(p):
        l=(i+s*j+(1+s+s*s)*a)*pow(s+1,-1,p)%p
        u=idx[g0[i],g0[j],g0[l]]
        v=idx[g0[(i+a)%p],g0[(j+s*a)%p],g0[(l-(s+1)*a)%p]]
        L=0;J=0
        for b in range(2):
            h=np.zeros(len(t[b]),dtype=object)
            np.add.at(h,u,t[b][v])
            h*=6;h[0]-=5*t[b][0]
            L+=h@t[b]
            # Line reversal gives equal first derivatives on both sides.
            J+=2*(h@dt[b])
        values.append(p*(p+2)*L-3*p*N**3)
        rows.append(p*(p+2)*J-18*p*N*N*((w*x)@W))
    need(len(rows)==n,'ratio count')
    return arr(values),arr(rows)
def six():
    cases=json.loads(Path('six.json').read_text())
    ps=[p for p in range(7,258,6) if all(p%i for i in range(2,isqrt(p)+1))]
    need(list(map(int,cases.keys()))==ps and len(ps)==25,'coverage')
    for p in ps:
        L,J=evaluate(p,cases[str(p)])
        a=(p+2)*D6**6;b=(p+2)*D6**5
        B=np.rint(U6*np.linalg.inv((J/b).astype(float))).astype(np.int64).astype(object)
        E=U6*b*np.eye(len(L),dtype=int).astype(object)-B@J
        need((L*L).sum()*10**22<a*a,'value')
        need((B*B).sum()<144*U6**2 and (E*E).sum()*10**6<(U6*b)**2,'inverse')
        need(30**2*len(L)*(p+3)**2*36*101**8<350000**2*100**8,'second derivatives')
        print('Single nonreal class verified at',p,flush=True)
if __name__=='__main__':six()
