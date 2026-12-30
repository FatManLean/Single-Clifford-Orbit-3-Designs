"""Inequalities for the adaptive trajectory. Python 3.10+ and NumPy.
Numerical linear algebra only proposes witnesses: all acceptance tests
use signed integers, arbitrary precision integers or exact fractions.
"""
import sys,os
os.environ['OPENBLAS_NUM_THREADS']='1'
os.environ['MKL_NUM_THREADS']='1'
import numpy as np
from fractions import Fraction as Q
from matrix import *
from concurrent.futures import ProcessPoolExecutor
import argparse
S=1<<48
A=1<<55
B=1<<22
radii=list(map(Q,['1e-16','3e-10','1e-7']))
steps=list(map(Q,['0.025','0.0011','1.3e-6']))
def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))
def upper(a,d,places):
    return (isqrt(a*10**(2*places))+d)//d
def low_bound(J,w):
    # Truncate the exact approximate Jacobian to a second, lower scale
    # for a verifiable spectral bound. Check ranges before using int64.
    low=np.asarray([[(t+(1<<26))>>27 for t in r] for r in J],dtype=np.int64)
    require(low.size<=172*1026 and len(w)<=1026,'shape')
    require(int(low.min())>=-(1<<25) and int(low.max())<=1<<25,'Gram range')
    # low has scale 2^23. Dot products sum at most 2048 terms with multiplicity.
    gram=(low*np.asarray(w,dtype=np.int64)[None,:])@low.T
    G=(gram+(1<<23))>>24
    require(max(-int(G.min()),int(G.max()))<=512*B,'Gram size')
    trial=np.linalg.inv(G.astype(float)/B)
    c=[[int(round(float(v)*B)) for v in r] for r in trial]
    csq=sum(dot(row,row) for row in c)
    require(4*csq<25*B**2,'preconditioner norm')
    C=np.asarray(c,dtype=np.int64)
    defect=C@G-np.eye(len(C),dtype=np.int64)*(B*B)
    d2=sum(int(v)**2 for v in defect.ravel())
    require(10**4*d2<B**4,'preconditioner defect')
    return upper(csq,B,5),upper(d2,B*B,8)
def stage(p,k,X,w,rows,nextX=None):
    n=len(rows)
    require(all(len(r)==1+len(w) for r in rows),'length')
    N=n2(X,w)
    # Each raw row holds 3*L in Q55 and its shared-coordinate derivative
    # of L (not 3*L) in Q48. Fold to a full-coordinate Jacobian.
    V=(p+2)*D**6
    U=4*S
    F=[(p+2)*D**6*r[0]-9*p*N**3*(1<<55) for r in rows]
    V*=3*(1<<55)
    adjust=[(18*p*N*N*x*U)//((p+2)*D**5) for x in X]
    J=[[(4//m)*value-b for value,m,b in zip(r[1:],w,adjust,strict=True)] for r in rows]
    cinv,defect=low_bound(J,w)
    # Arbitrary floating-point choice. It must pass the integer tests below.
    G=np.array(J,dtype=np.float64)/U
    q=np.array([t/V for t in F])
    c=[int(round(float(t)*A)) for t in np.linalg.solve((G*np.array(w))@G.T,-q)]
    require(dot(c,c)*625<A*A,'dual vector')
    v=[dot(col,c) for col in zip(*J)]
    T=U*A
    m=n2(v,w)
    require(m < (steps[k]-Q('2e-10'))**2*T*T,'step norm')
    weighted=[a*b for a,b in zip(v,w)]
    r2=sum((dot(row,weighted)*V+t*U*T)**2 for row,t in zip(J,F,strict=True))
    require(10**24*r2<(U*T*V)**2,'linearized residual')
    if nextX is not None:
        x=[a*(T//D)+t for a,t in zip(X,v)]
        length=isqrt(n2(x,w))
        d=n2([D*a-length*b for a,b in zip(x,nextX)],w)
        require(100*length>96*T and 10**24*d<(length*D)**2,'transition')
    return cinv,defect,upper(m,T,12),upper(r2,U*T*V,16)
def propagate():
    H=56*1024
    # Common error bounds from the fixed-point transform.
    j=Q('2e-9')
    f=Q('2e-12')
    err=2*(Q('1e-12')+f+j*steps[0])+j*Q('.04')
    require(err<Q('2e-10'),'pointwise step transfer')
    require(32*Q(1,D)+Q(1,D)<radii[0],'start')
    for k,(e,b) in enumerate(zip(radii,steps)):
        require(Q('.62')-H*e>Q('.61'),'local singular value')
        L=2+4*H*(e+b)
        require(b+(L+1)*e<Q('.03'),'normalization')
        if k<2:
            require((L*e+err)/Q('.95')+Q('2e-12')<radii[k+1],'trajectory bound')
        else:
            beta=b+(L+1)*e
            require(beta<Q('1.64e-6') and 224*1024*beta<Q('.61') and 20*32*beta<1,'entry')
            require(Q('.47')+32*(e+radii[0]+4*beta)<Q('.471'),'limit distance')
def certificate(rec,raw=None):
    p=rec['p']; path=rec['path']
    vals,idx,w=validate(p,path); w=w*2
    require(p>=607,'lower endpoint')
    n=len(ratios(p))
    require(n==p//6+1,'equation count')
    if raw is None:raw=compute(p,path)
    rows=[list(map(int,line.split())) for line in raw.splitlines()]
    require(len(rows)==3*n,'rows')
    out=[]
    for k,X in enumerate(path):
        dif=n2([a-b for a,b in zip(X,path[0])],w)
        require(10000*p*dif<47**2*D**2,'near quartic')
        out.append(stage(p,k,X,w,rows[k*n:(k+1)*n],path[k+1] if k<2 else None))
    propagate()
    return (p,n,max(t[0] for t in out),max(t[1] for t in out),*[t[2] for t in out],
            max(t[3] for t in out),upper(p*dif,D,7))
def inventory():
    records=json.loads((HERE/'inputs.json').read_text())
    require([r['p'] for r in records]==[p for p in range(607,1022,6) if prime(p)],'inventory')
    return records
HEADER='p n C_1e-5 defect_1e-8 v0_1e-12 v1_1e-12 v2_1e-12 residual_1e-16 scaled_dist_1e-7'
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--jobs',type=int,default=2)
    parser.add_argument('--prime',type=int)
    args=parser.parse_args()
    records=[r for r in inventory() if args.prime is None or r['p']==args.prime]
    require(len(records)>0,'prime unavailable')
    print(HEADER)
    with ProcessPoolExecutor(args.jobs) as pool:
        for result in pool.map(certificate,records):print(*result,flush=True)
    print('PASS',len(records))
