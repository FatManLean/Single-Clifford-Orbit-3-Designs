"""Optional discovery, using the quartic phase and its dilation symmetry.
Run from the quartic folder. File output goes to a new folder; never
overwrites the distributed centers. Floating point is not used in verify.py.
"""
import sys,json
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from continuation import system,prime
import numpy as np
from scipy.linalg import qr

def discover(p):
    # Matrix with orthonormal columns, one for each orbit under r^4 = 1.
    labels=np.array([pow(i,4,p) for i in range(p)])
    T=(labels[:,None]==np.unique(labels)[None,:]).astype(float)
    T/=np.linalg.norm(T,axis=0)
    h=T.shape[1]
    initial=np.exp((-2j*np.pi/p)*labels)/np.sqrt(p)
    z=initial.copy()
    for step in range(12):
        F,J=system(z)
        A=np.column_stack((J[:,:p]@T,J[:,p:]@T))
        if np.linalg.norm(F)<1e-12:break
        dz=np.linalg.lstsq(A,-F,rcond=1e-10)[0]
        z+=T@(dz[:h]+1j*dz[h:])
        z/=np.linalg.norm(z)
    if np.linalg.norm(F)>=1e-12:raise ValueError(p)
    B=(labels[:,None]==np.unique(labels)[None,:]).astype(float)
    norm=2*np.r_[z.real@B,z.imag@B]
    G=np.vstack((A*np.tile(np.linalg.norm(B,axis=0),2),norm))
    active=qr(G,pivoting=True,mode='economic')[2][:len(G)].tolist()
    D=2**57
    v=np.r_[z.real@B,z.imag@B]/np.tile(B.sum(axis=0),2)
    rec=dict(p=p,D=D,x=[int(round(vv*D)) for vv in v],active=active)
    return rec,float(np.linalg.norm(F)),float(np.linalg.norm(z-initial)),step

def run(folder,jobs=3):
    out=Path(folder)
    out.mkdir(parents=True,exist_ok=False)
    primes=[p for p in range(601,540,-6) if prime(p)]
    with ProcessPoolExecutor(jobs) as pool:
        for rec,res,dist,steps in pool.map(discover,primes):
            p=rec['p']
            (out/f'{p}.json').write_text(json.dumps(rec)+'\n')
            print(p,res,dist,steps,flush=True)

if __name__=='__main__':
    run(sys.argv[1] if len(sys.argv)>1 else 'proposed')
