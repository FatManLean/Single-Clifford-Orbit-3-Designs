"""Exact test of the minimum-norm fixed inverse at 577."""
from pathlib import Path
from math import isqrt
import json, subprocess
from verify import representatives,require
HERE=Path(__file__).resolve().parent
p=577
D=2**57
S=10**32
values=sorted(set(pow(i,4,p) for i in range(p)))
h=len(values)
weights=[1 if i==0 else 4 for i in values]*2
tests=list(representatives(p))
n=len(tests)
def initial():
    # floor arithmetic for 2*pi, Taylor series of exp(i*t) and scale.
    atan=lambda m:sum(((-1)**k*S)//((2*k+1)*m**(2*k+1)) for k in range(32))
    tau=32*atan(5)-8*atan(239)
    xs=[];ys=[]
    for r in values:
        t=-tau*(r if 2*r<p else r-p)
        a,b=S,0
        for k in range(64,0,-1):
            a,b=S+(-b*t)//(k*p*S),(a*t)//(k*p*S)
        scale=isqrt(S*S//p)
        xs.append((D*a*scale+S*S//2)//(S*S))
        ys.append((D*b*scale+S*S//2)//(S*S))
    return xs+ys
def full_rows(x):
    args=[p,h,n+1,*x,-1,*tests]
    raw=subprocess.run([str(HERE/'complex_rows')],input=' '.join(map(str,args))+'\n',
                       text=True,capture_output=True,check=True).stdout
    return raw

# A vector in symmetric coordinates has the usual entry at each repeated
# position. Its squared real Euclidean norm uses the multiplicities below.
def norm2(x):
    return sum(w*t*t for w,t in zip(weights,x,strict=True))

def read(raw):
    rows=[list(map(int,line.split())) for line in raw.splitlines()]
    require(len(rows)==n and all(len(r)==1+2*h for r in rows),'row shape')
    return rows

def check(raw0=None,raw1=None):
    from arithmetic import W as scale,approximate_inverse,dot
    dct=json.loads((HERE/'direction.json').read_text())
    a,X=dct['a'],dct['x']
    A=10**15
    W=initial()
    require(len(a)==n and len(X)==2*h and all(type(v) is int for v in a+X),'data')
    require(25*sum(v*v for v in a)<A*A,'a norm < 1/5')
    require(norm2(W)*10000 < 101**2*D**2 and norm2(X)*100<12**2*D**2,'point norms')
    row0=read(raw0 if raw0 is not None else full_rows(W))
    row1=read(raw1 if raw1 is not None else full_rows(X))
    N=norm2(W)
    # Each row gives p+2 times the line-sum gradient, scaled by D^5.
    # Divide each shared derivative by its multiplicity for the full Jacobian.
    U=4*(p+2)*D**5
    G=[[p*((4//m)*j-72*t*N*N) for j,m,t in zip(r[1:],weights,W,strict=True)]
       for r in row0]
    require(sum(norm2(r) for r in G)<100**2*U*U,'Frobenius bound')
    V=U*A
    E=[dot(row,a) for row in zip(*G)]
    require(10000*norm2(E)<13**2*V**2,'direction < 0.13')
    require(norm2([V*(x-w)-D*e for x,w,e in zip(X,W,E,strict=True)])*10**24<(V*D)**2,
            'endpoint discrepancy < 1e-12')
    Z=U*V
    Y=[sum(m*v*t for m,v,t in zip(weights,r,E)) for r in G]
    require(1000**2*sum(t*t for t in Y)<134**2*Z**2,'input norm < 0.134')
    H=(p+2)*D**6
    F=[p*(r[0]+3*D**6-3*norm2(X)**3) for r in row1]
    require(1000**2*sum((y*H-v*Z)**2 for y,v in zip(Y,F,strict=True))>160**2*(Z*H)**2,
            'output norm > 0.160')
    print('PASS 577: dyadic input norm < 0.134, output norm > 0.160')
    # 2 epsilon exact radius
    sq=64*(p-1)**2*n
    den=p**2*(p+2)**2
    require(135**2*den<10**6*sq<136**2*den,'radius')
    # Prove row rank. Form the Gram matrix at W exactly, choose an
    # approximate inverse by integer elimination and test its exact defect.
    WG=[[m*v for m,v in zip(weights,r)] for r in G]
    gram=[[dot(r,u) for u in WG] for r in G]
    C=approximate_inverse([[v*10**30//(U*U) for v in r] for r in gram],10**6)
    require(sum(dot(r,r) for r in C)<100*scale**2,'inverse norm')
    error=sum((dot(r,t)-(i==j)*scale*U*U)**2
              for i,r in enumerate(C) for j,t in enumerate(gram))
    require(10000*error<(scale*U*U)**2,'inverse defect')
    print('PASS 577: Gram inverse test, Frobenius defect < 0.01')
    print('PASS 577: 0.135 < 2 epsilon < 0.136. See the proof for propagation to the true quartic state.')

if __name__=='__main__':
    check()
