"""Separate direct evaluation on the whole Weyl grid, for an audit only."""
import os
os.environ['OPENBLAS_NUM_THREADS']='1'
os.environ['MKL_NUM_THREADS']='1'
import numpy as np
import argparse
from centers import *
from concurrent.futures import ProcessPoolExecutor
from io import StringIO
def compare(job):
    p,x,raw,k=job
    vals,ids,w=layout(p)
    h=len(w); coords=np.arange(p)
    mid=coords[None,:];shift=coords[:,None]
    m=(mid-(p+1)//2*shift)%p
    a=(mid+(p+1)//2*shift)%p
    perm=(mid*shift%p).astype(np.int32)
    def fill(x):
        return (x[:h]+1j*x[h:])[ids]
    def pair(z,y):
        return p*np.fft.ifft(z[m]*y[a].conj(),axis=1)
    def sc(f,t):
        return f[perm[t][:,None],perm[t][None,:]]
    z=fill(np.asarray(x,dtype=float)/D)
    d=np.random.default_rng(p*100+k).normal(size=2*h)
    d/=np.linalg.norm(fill(d))
    f=pair(z,z)
    g=pair(z,fill(d))+pair(fill(d),z)
    Q=[];H=[]
    for s in ratios(p):
        t=-1-s
        b=sc(f,s)
        c=sc(f,t)
        Q.append(np.sum(f*b*c))
        H.append(np.sum(g*b*c+f*sc(g,s)*c+f*b*sc(g,t)))
    v=np.loadtxt(StringIO(raw))
    err=max(abs(v[:,0]/(3*(1<<55))-Q))
    errd=max(abs((v[:,1:]@d)/(1<<48)-H))
    require(err<1e-10 and errd<1e-10,'comparison')
    return p,k,len(Q),'%.3g'%err,'%.3g'%errd
def jobs(rec,raw):
    p=rec['p'];path=centers(rec)[0]
    n=len(ratios(p));lines=raw.splitlines()
    for k,x in enumerate(path):
        yield p,x,'\n'.join(lines[k*n:(k+1)*n]),k
if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('--jobs',type=int,default=2)
    cli.add_argument('--prime',type=int,default=1033)
    opt=cli.parse_args()
    rec=next(q for q in json.loads((HERE/'paths.json').read_text()) if q['p']==opt.prime)
    raw=compute(rec['p'],centers(rec)[0])
    with ProcessPoolExecutor(opt.jobs) as pool:
        for r in pool.map(compare,jobs(rec,raw)):print(*r,flush=True)
