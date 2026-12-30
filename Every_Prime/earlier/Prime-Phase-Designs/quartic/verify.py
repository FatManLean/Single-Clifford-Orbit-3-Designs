"""Exact verification of solutions with z_i depending only on i^4 mod p.
No floating point. Requires Python 3.10+ and the GMP complex_rows program.
"""
import sys, json, subprocess, argparse
from pathlib import Path
from math import isqrt
from concurrent.futures import ProcessPoolExecutor
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'extension'))
from check import require, representatives, approximate_inverse, dot, L, W

def inventory():
    records=json.loads((HERE/'centers.json').read_text())
    primes=[p for p in range(7,524,6) if all(p%k for k in range(2,isqrt(p)+1))]
    require([r['p'] for r in records]==primes,'coverage')
    return records

def parse(record):
    p,x,D,cols=(record[k] for k in ('p','x','D','active'))
    require(all(type(t) is int for t in [p,D]+x+cols) and D==2**57,'types')
    require(5<=p<=1023,'range')
    fourth=[pow(i,4,p) for i in range(p)]
    values=sorted(set(fourth))
    h=len(values)
    weights=[fourth.count(i) for i in values]
    require(max(weights)<=4 and len(x)==2*h,'orbit indexing')
    require(len(set(cols))==len(cols)==p//6+2 and all(0<=j<2*h for j in cols),'columns')
    require(all(abs(u)<D for u in x),'digits')
    require(all(L*max(abs(x[i]),abs(x[i+h]))>D for i in range(h)),'support')
    return p,x,D,cols,values,weights

def rowdata(p,x,D,cols):
    vec=[p,len(x)//2,len(cols),*x,*cols,*representatives(p)]
    result=subprocess.run([str(HERE/'complex_rows')],input=' '.join(map(str,vec))+'\n',
                          text=True,capture_output=True,check=True)
    return result.stdout

def read_rows(raw,cols):
    values=[list(map(int,line.split())) for line in raw.splitlines()]
    require(len(values)==len(cols)-1 and all(len(a)==1+len(cols) for a in values),'shape')
    return [(a[0],a[1:]) for a in values]

def dist_upper(p,x,D,values,weights):
    # t = -2*pi*r/p reduced to [-pi,pi]. Evaluate a Taylor polynomial
    # by descending Horner steps, truncating to a multiple of 1/S.
    S=10**15
    scale=isqrt(S*S//p)
    h=len(values)
    err2=0
    for j,r in enumerate(values):
        num=-628318530718*(r if 2*r<p else r-p)
        den=10**11*p
        a,b=S,0
        for k in range(28,0,-1):
            a,b=S+(-b*num)//(k*den),(a*num)//(k*den)
        err2+=weights[j]*((x[j]*S*S-D*a*scale)**2+(x[j+h]*S*S-D*b*scale)**2)
    # Bound the exact center discrepancy from the approximate vector
    # in units 1e-8. Add one more unit for both analytic errors and box.
    den=D*S*S
    units=(isqrt(err2*10**16)+den)//den+1
    require(25*p*units**2<9*10**16,'distance')
    return units

def verify(record,raw=None):
    p,x,D,cols,values,w=parse(record)
    dist=dist_upper(p,x,D,values,w)
    m=len(cols)
    w=w*2
    n=sum(t*u*u for t,u in zip(w,x,strict=True))
    require(100*n<=101*D**2 and m<=200,'norm')
    rows=read_rows(rowdata(p,x,D,cols) if raw is None else raw,cols)
    rows.append(((n-D**2)*D**4,[2*w[i]*x[i]*D**4 for i in cols]))
    F,J=zip(*rows)
    C=approximate_inverse(J,D)
    motion=max(abs(dot(c,F)) for c in C)
    defect=max(sum(abs((i==j)*W*D**5-dot(c,v)) for j,v in enumerate(zip(*J)))
               for i,c in enumerate(C))
    cnorm=max(sum(map(abs,c)) for c in C)
    H=240*m*(p+2)
    deriv=L*defect+cnorm*H*D**5
    require(4*L*motion<W*D**6,('motion',p,motion*L//(W*D**6)))
    require(2*deriv<L*W*D**5,('derivative',p))
    ceil=lambda a,b:(a+b-1)//b
    return p,m,ceil(10**18*motion,W*D**6),ceil(10**9*deriv,L*W*D**5),dist

HEADER='prime equations motion_units_1e-18 derivative_units_1e-9 distance_units_1e-8'
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--jobs',type=int,default=2)
    opts=parser.parse_args()
    records=inventory()
    print(HEADER,flush=True)
    with ProcessPoolExecutor(opts.jobs) as ex:
        for result in ex.map(verify,records):print(*result,flush=True)
    print('PASS',len(records))
