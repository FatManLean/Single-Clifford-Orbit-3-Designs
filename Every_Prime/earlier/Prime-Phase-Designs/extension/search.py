"""Optional real search using the FFT-based system from continuation.py.
This can find alternative centers. Rounding depends on the numerical libraries.
The supplied certificate data are not overwritten.
"""
import sys,json
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from continuation import system
import numpy as np
from scipy.linalg import qr
from check import verify
def search(p):
    for seed in range(p,p+5):
        z=np.random.default_rng(seed).normal(size=p)
        z/=np.linalg.norm(z)
        for step in range(15):
            f,g=system(z)
            if np.linalg.norm(f)<1e-12:break
            dz=np.linalg.lstsq(g[:,:p],-f,rcond=1e-9)[0]
            z+=dz
            z/=np.linalg.norm(z)
        else:continue
        J=np.vstack((g[:,:p],2*z))
        cols=qr(J,pivoting=True,mode='economic')[2][:len(J)].tolist()
        D=2**57
        rec=dict(p=p,D=D,x=[int(round(D*t)) for t in z],active=cols)
        print('Certificate',verify(rec,Path(__file__).with_name('rows').resolve()))
        return rec
    raise ValueError('No center found')
if __name__=='__main__':
    p=int(sys.argv[1]) if len(sys.argv)>1 else 271
    if p not in [r['p'] for r in json.loads(Path(__file__).with_name('centers.json').read_text())]:
        raise ValueError('Choose a prime in the real extension inventory')
    record=search(p)
    with open('candidate_%d.json'%p,'x') as file:
        print(json.dumps(record),file=file)
