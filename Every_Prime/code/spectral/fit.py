"""Numerical diagnostics, never used as proof. Last 40 primes held out."""
from edge import data
import numpy as np
def row(p):
    x,e,l,S,g,eta,K=data(p);m=p-1
    cols={'1':1.,'1/sqrt(p)':1/np.sqrt(p)}
    # normalized Frobenius traces of E_r, K2. Verify r=2 by point counts
    for r in range(2,11):
        k=K[l[r]]
        t=-p*k-1-eta[l[r]]
        if r==2:
            pts=np.bincount((x**3-x)%p,minlength=p)[(r*x**3-x)%p].sum()+(3 if l[r]%3==0 else 0)
            assert abs(p+1-pts-t)<1.e-6
        cols['E_'+str(r)]=t/np.sqrt(p)
    a=np.exp(2j*np.pi*(l[x[2:]]%6)/6);b=np.exp(2j*np.pi*(l[(1-x[2:])%p]%6)/6)
    for j in range(1,6):
        for k in range(j,6):
            if (j+k)%6==0:continue
            z=np.sum(a**j*b**k)/np.sqrt(p)
            assert abs(abs(z)-1)<1e-8
            cols[f'J{j}{k}r']=z.real;cols[f'J{j}{k}i']=z.imag
    return cols
rows={}
import paths
for file in ('scan.log',paths.CHECKS/'explicit_state.log'):
    for l in open(file):
        x=l.split()
        if len(x)<10:continue
        p=int(x[0])
        if p<=5779:rows[p]=float(x[-3])
ps=sorted(rows)
assert len(ps)==len(set(ps))
print('sample',len(ps),min(ps),max(ps))
for low in (103,1039,3000,5011):
    v=[rows[p] for p in ps if p>=low]
    print('N since',low,'count',len(v),'range',min(v),max(v),'mean',np.mean(v),'exceed .38',sum(x>.38 for x in v))
ps=[p for p in ps if p>=103]
cols=[row(p) for p in ps];A=np.array([list(c.values()) for c in cols])
y=np.array([rows[p]**2 for p in ps])
print('target N^2. Hold out final 40. baseline uses training mean.')
rms=lambda t:np.sqrt(np.mean(t*t))
for k in [1,2,11,A.shape[1]]:
    M=A[:,:k];X=M[:-40];t=y[:-40]
    h,_,rank,_=np.linalg.lstsq(X,t,rcond=1e-9)
    print('columns rank',k,rank,'train and test RMSE',rms(t-X@h),rms(y[-40:]-M[-40:]@h))
    if k==A.shape[1]:
        for key,v in zip(cols[0],h): print(key,'%.10f'%v)
