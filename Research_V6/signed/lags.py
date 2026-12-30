"""Recompute scale-free signed lag quantities from the phase energies."""
import numpy as np
from pathlib import Path
import math
from fractions import Fraction as Fr
assert __debug__
def stats(a):
    m=len(a);p=m+1;D=a.mean()
    if D<=0:raise ValueError("D is zero. Centered quadratic vanishes.")
    W=math.sqrt(p)*(a/D-1)
    r=np.fft.ifft(W);r[0]=0
    V=np.vdot(r,r).real
    correction=(3-((2*np.arange(m))%m==0))*abs(r)**2*r
    H=np.fft.ifft(W**3)-3*V*r+correction
    assert np.max(abs(np.fft.fft(H-correction)+3*V*W-W**3))<1e-7
    h=np.linalg.norm(H)
    assert abs(W[0]-r.sum())<1e-9
    # Compute the root above sqrt(V) by monotone bisection
    lo=math.sqrt(V);hi=1+3*lo+(math.sqrt(m)*h+3*V**1.5)**(1/3)
    for j in range(80):
        u=(lo+hi)/2
        if u**3-3*V*u>math.sqrt(m)*h+3*V**1.5:hi=u
        else:lo=u
    assert max(abs(W))<=hi+1e-7
    return D,a[0]-D,V,h,hi/math.sqrt(p)
if __name__=='__main__':
    assert Fr(5011,27)-16>165+Fr(192,70)
    base=Path(__file__).resolve().parent
    def get(name):
        return [l.split() for l in (base/name).read_text().splitlines() if l and l[0].isdigit()]
    data=get('probe.log')+get('extra.log')
    means={(int(p),int(i)):(float(m),float(r),float(c),float(t)) for p,i,m,r,c,t in get('means.log')}
    print('p step D signed_cross V unpaired_norm bound_abs_cross_over_D mean tail budget observed_ratio')
    for row in sorted(data):
        p,i=map(int,row[:2]);table=np.load(base/f'run_{p}_{i}.npz')['energy']
        D,cross,V,h,bound=stats(table)
        assert abs(D-float(row[2]))<1e-8 and abs(cross-float(row[3]))<1e-8
        M,dot,cos,T=means[p,i]
        assert abs(dot-float(row[-1]))<1e-8 and abs(T-float(row[7]))<1e-8
        tail=float(row[8])
        bound2=M+tail+math.sqrt(4*D/3)
        print(p,i,*['%.8f'%x for x in (D,cross,V,h,bound,M,tail,bound2,T)])
