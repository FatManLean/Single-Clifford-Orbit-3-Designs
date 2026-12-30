"""Numerical test of the sufficient condition. Only the 577 trajectory has
been checked with the exact adaptive.py calculation. Requires NumPy."""
from continuation import system
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from math import sqrt
def run(p):
    w=np.exp((-2j*np.pi/p)*(np.arange(p,dtype=np.int64)**4%p))/sqrt(p)
    z=w.copy()
    for k in range(4):
        F,J=system(z)
        h,_,rank,sv=np.linalg.lstsq(J,-F,rcond=1e-12)
        if rank!=len(F):raise ValueError(p)
        sigma=sv[-1]
        beta=np.linalg.norm(h)
        dist=np.linalg.norm(z-w)*sqrt(p)
        ratio=224*p*beta/sigma
        if k==2:second=ratio
        if k>=2 and dist<=.9 and beta*20*sqrt(p)<=1 and ratio<=1:break
        z+=h[:p]+1j*h[p:]
        z/=np.linalg.norm(z)
    return p,round(second,6),k,round(dist,6),round(sigma,6),'%.6g'%beta,'%.6g'%ratio
if __name__=='__main__':
    print('p ratio_after_two k scaled_distance sigma beta ratio_at_k',flush=True)
    with ProcessPoolExecutor(3) as ex:
        for row in ex.map(run,[577,601,607,613,619,673,769]):
            print(*row,flush=True)
