"""Independent floating-point checks with uncompressed shifts and frequencies.
This optional audit does not contribute to the integer proof.
"""
from core import *
def compare(p,J,L):
    v=np.arange(p)
    _,ids,weights=np.unique(v**4%p,return_inverse=True,return_counts=True)
    h=len(weights)
    def lift(q):return (q[:h]+1j*q[h:])[ids]
    x=lift(np.array(json.loads((HERE/('x%d.json'%p)).read_text()))/D)
    y=np.random.default_rng(p).standard_normal(2*h)
    y/=np.linalg.norm(y)
    z=lift(y/np.tile(np.where(weights==1,1,2),2))
    N=np.vdot(x,x).real
    a=v[:,None];b=v[None,:]
    plus=(b+(p+1)//2*a)%p;minus=(b-(p+1)//2*a)%p
    def pair(x,z):return p*np.fft.ifft(x[minus]*z[plus].conj(),axis=1)
    f=pair(x,x);d=pair(x,z)+pair(z,x)
    def scale(g,s):return g[s*a%p,s*b%p]
    seen=set();q=[];r=[]
    for s in range(1,p-1):
        if s in seen:continue
        t=p-1-s
        seen.update(j*pow(i,-1,p)%p for i,j,_ in permutations((1,s,t)))
        B,C=scale(f,s),scale(f,t)
        q.append((f*B*C).sum()-3*p/(p+2)*N**3)
        r.append((d*B*C+f*scale(d,s)*C+f*B*scale(d,t)).sum()-18*p/(p+2)*N**2*np.vdot(x,z).real)
    err=np.max(abs((L/1e15).astype(float)-q))
    der=np.max(abs((J/1e11).astype(float)@y-r))
    require(err<1e-10 and der<1e-9,'audit')
    print(p,'Independent audit',len(q),err,der,flush=True)
