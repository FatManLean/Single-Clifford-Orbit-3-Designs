"""Optional independent check of the uncentered derivatives using every shift.
The integer kernel is also compiled with undefined-behavior checks.
"""
import os
os.environ['OPENBLAS_NUM_THREADS']='1'
import tempfile
import json, numpy as np, sys, subprocess
from pathlib import Path
HERE=Path(__file__).resolve().parent
import check
def verify(p,exe):
 g,k,x=json.loads((HERE/'centers.json').read_text())[str(p)]
 h=len(x);n=p//6+1
 ids=np.zeros(p,dtype=int)
 for j in range(p-1):ids[pow(g,j,p)]=1+j%(h-1)
 data=[p,h,n,1,*ids,*check.ratios(p)]
 for tbl in [check.roots(p),check.roots(1<<(2*p-2).bit_length())]:
  for a,b in tbl:data.extend((a,b))
 for i in range(h):data.extend((x[i],0))
 out=subprocess.run([str(exe)],text=True,input=' '.join(map(str,data))+'\n',capture_output=True,check=True)
 V=np.array([list(map(int,q.split())) for q in out.stdout.splitlines()],dtype=float)
 J=V[:,1:h+1]/float(1<<48)
 rng=np.random.default_rng(932+p)
 d=rng.normal(size=h); d/=np.linalg.norm(d[ids])
 comp=J@d
 z=np.array(x,float)[ids]/float(1<<60); d=d[ids]
 w=np.arange(p); a=w[:,None]
 G=(w+a)%p
 Z=z* z[G]
 diff=d*z[G]+z*d[G]
 E=np.exp(-2j*np.pi/p*((a*w*((p+1)//2))%p))
 f=(np.fft.fft(Z,axis=1)*E).real
 u=(np.fft.fft(diff,axis=1)*E).real
 def scale(y,k):
  r=(k*w)%p
  return y[r[:,None],r]
 val=[]
 for s in check.ratios(p):
  t=p-1-s
  A,B=scale(f,s),scale(f,t)
  val.append((u*A*B+f*scale(u,s)*B+f*A*scale(u,t)).sum())
 print(p,'direction error',np.linalg.norm(np.array(val)-comp),'max',max(abs(np.array(val)-comp)),flush=True)
 if not np.linalg.norm(np.array(val)-comp)<1e-8:raise ArithmeticError(p)

if __name__=='__main__':
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'direction'
        subprocess.run(['g++','-std=c++20','-O3','-fsanitize=undefined',
                        '-fno-sanitize-recover=undefined',str(HERE/'count.cpp'),'-o',str(exe)],check=True)
        for p in (list(map(int,sys.argv[1:])) or [541,1117]):verify(p,exe)
