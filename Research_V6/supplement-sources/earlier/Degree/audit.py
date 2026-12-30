"""Independent numerical check of all large inputs, using all Weyl labels."""
import os
os.environ['OPENBLAS_NUM_THREADS']='1'
from pathlib import Path
import numpy as np
from itertools import permutations
import json
def test(p,rec):
    g,x=rec;n=p//6+1
    classes=np.zeros(p,dtype=int)
    for i in range(p-1):classes[pow(g,i,p)]=1+i%(n-1)
    z=np.array(x[:-1],complex)
    z[1]+=1j*x[-1]
    z=z[classes]/float(1<<60)
    w=np.arange(p,dtype=int);a=w[:,None]
    f=np.fft.ifft(z*np.conjugate(z[(w+a)%p]),axis=1)*p
    f*=np.exp(2j*np.pi/p*((w*a*((p+1)//2))%p))
    target=3*p/(p+2)*np.vdot(z,z).real**3
    tables=(w*a)%p
    def scaled(i):
        t=tables[i]
        return f[t[:,None],t]
    vals=[]
    for s in range(1,p-1):
        if s!=min(v*pow(u,-1,p)%p for u,v,_ in permutations((1,s,-1-s))):continue
        vals.append(np.sum(f*scaled(s)*scaled(p-1-s))-target)
    err=np.linalg.norm(vals)
    if len(vals)!=n or err>=1e-10:raise ArithmeticError(p)
    print(p,n,err,flush=True)
if __name__=='__main__':
    for p,rec in json.loads(Path(__file__).with_name('centers.json').read_text()).items():
        test(int(p),rec)
