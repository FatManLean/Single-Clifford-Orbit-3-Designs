"""SPDX-License-Identifier: Apache-2.0. Integer cross-check of the ratio and compression formulas."""
from phase import rows
import numpy as np
def check(p):
    assert p in [7,13,19,31,43,73,5023]
    z=np.arange(p,dtype=np.int64)
    g=np.bincount(z*(z-1)**2%p,minlength=p)-1
    eta=np.bincount(z*z%p,minlength=p)-1
    d=eta[z*(4-27*z)%p]
    S=np.zeros(p,dtype=np.int64)
    for s in rows(p):
        V=(-s*(1+s))%p;U=(1-V)%p
        if U and s!=1:S[V*V*pow(U,-3,p)%p]=1
    assert np.array_equal(6*S[1:],(1+d+2*g-3*(27*z%p==4))[1:])
    T=z[1:];cubes=np.bincount(z**3%p,minlength=p)
    energy=total=0
    for r in range(1,p):
        idx=T*r%p
        corr=int(g[T]@g[idx])
        assert corr==p*(r==1)-1-eta[r]-(cubes[r]-1)
        k=int((eta[T]*g[T])@g[idx])
        nr=int(S[T]@S[idx])
        energy+=nr*k*k
        total+=k*k
        if r==1:
            assert k==-2-eta[3]
            continue
        assert g[T]@d[idx]==eta[(r*(4*z**3-27*r*(z-1)**2))%p].sum()-eta[-27*r*r%p]-eta[r]+1
        assert k==eta[((z-1)*(z**3-r))%p].sum()-eta[r]
        if p>=5023:
            assert (20*k)**2<=(58**2)*p
            assert (5*max(0,abs(36*nr-p)-70))**2<=57**2*p
    assert (p-9)*p*p<=(p-1)*total<=(p-1)*p*p
    if p>=5023:
        n=int(S.sum())
        assert 130*n*p*p<1000*energy<197*n*p*p
    print(p,'sum_p2_kappa2',total,'p2_core_energy',energy,'PASS',flush=True)
if __name__=='__main__':
    for prime in [7,13,19,31,43,73,5023]:check(prime)
