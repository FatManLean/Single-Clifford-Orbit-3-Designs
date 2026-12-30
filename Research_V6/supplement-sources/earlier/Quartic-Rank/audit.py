"""Numerical audit. Uses full shifts and ordinary NumPy Fourier transforms.
Contrasts every value and two directional derivatives per row. Not used
in the integer proof. Directions use two distinct deterministic seeds.
"""
from check import *
from io import StringIO
def audit(rec,raw=None):
    p=rec['p']; path=rec['path']
    vals,ids,w=validate(p,path)
    n=p//6+1
    h=len(w)
    if raw is None:raw=compute(p,path)
    rows=np.loadtxt(StringIO(raw))
    v=np.arange(p)
    a=v[:,None]; b=v[None,:]
    # Use midpoint coordinates directly and transform on complete rows.
    plus=(b+((p+1)//2)*a)%p
    minus=(b-((p+1)//2)*a)%p
    perm=((a*b)%p).astype(np.int32)
    def pair(x,y):
        return p*np.fft.ifft(x[minus]*y[plus].conj(),axis=1)
    def full(d):return (d[:h]+1j*d[h:])[ids]
    def scale(f,t):
        return f[perm[t][:,None],perm[t][None,:]]
    # Sum the three slot derivatives by differentiating each factor.
    # Use all p^2 labels; no shift, parity or Fourier sign reduction.
    def moment(z,d):
        f=pair(z,z)
        g=pair(z,d)+pair(d,z)
        q=[];dq=[]
        for s in ratios(p):
            t=p-1-s
            l,r=scale(f,s),scale(f,t)
            q.append((f*l*r).sum())
            dq.append((g*l*r+f*scale(g,s)*r+f*l*scale(g,t)).sum())
        return np.array(q),np.array(dq)
    maximum=0.; maximum_d=0.
    for k,x in enumerate(path):
        z=full(np.asarray(x,dtype=float)/D)
        mat=rows[k*n:(k+1)*n,:]
        for seed in [p+11*k,p+11*k+1]:
            d=np.random.default_rng(seed).normal(size=2*h)
            d/=np.linalg.norm(full(d))
            q,dq=moment(z,full(d))
            maximum=max(maximum,abs(mat[:,0]/(3*(1<<55))-q).max())
            maximum_d=max(maximum_d,abs((mat[:,1:]@d)/(1<<48)-dq).max())
    require(maximum<1e-10 and maximum_d<1e-10,('audit',p,maximum,maximum_d))
    return p,3*n,6*n,'%.2g'%maximum,'%.2g'%maximum_d,'PASS'
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--jobs',type=int,default=2)
    parser.add_argument('--prime',type=int)
    args=parser.parse_args()
    records=[r for r in inventory() if args.prime is None or r['p']==args.prime]
    require(len(records)>0,'prime unavailable')
    with ProcessPoolExecutor(args.jobs) as pool:
        for r in pool.map(audit,records):print(*r,flush=True)
