"""Check signed estimates, run completeness and agreement with update 3."""
from pathlib import Path
import numpy as np
from lags import stats
base=Path(__file__).resolve().parent
assert __debug__
def read(name):
    return {(int(x[0]),int(x[1])):x[2:] for x in np.loadtxt(base/name,skiprows=1)}
current=read('lags.log')
prior=read('../phase_averages/probe.log')
assert set(current)=={(p,i) for p in [4441,5011,5023,5059,5077,5113] for i in (1,2,3)}
for (p,i), (D,c,V,h,b,M,t,B,T) in current.items():
    a=np.load(base/f'run_{p}_{i}.npz',allow_pickle=False)['energy']
    assert len(a)==p-1 and np.all(a>=0)
    r=stats(a)
    assert max(abs(np.array(r)-[D,c,V,h,b]))<1e-7
    assert V<16 and h<165 and abs(c)<D/3 and b<1/3
    assert abs(B-M-t-np.sqrt(4*D/3))<1e-7 and T<=B<2
    if (p,i) in prior:
        _,m,z,_,q,_,tot,err=prior[p,i]
        assert abs(M-m)<1e-7 and abs(np.sqrt(a[0])-z)<1e-6 and abs(T-tot)<1e-7
    print(p,i,'numeric checks passed')
print('Numerical diagnostics only. No certificates added.')
