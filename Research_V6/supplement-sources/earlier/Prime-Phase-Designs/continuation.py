"""Numerical experiment on the quartic start. Requires NumPy, no certificates.
Real derivative on C^p, using columns for real and then imaginary parts.
The reported rank defect uses singular-value threshold 1e-7.
"""
import numpy as np
from math import isqrt
from itertools import permutations

def prime(p):
 return p >= 2 and all(p % k for k in range(2,isqrt(p)+1))

def reps(p):
 seen=set()
 for s in range(1,p-1):
  if s in seen:continue
  seen.update(b*pow(a,-1,p)%p for a,b,c in permutations((1,s,-1-s)))
  yield s
def system(z):
 p=len(z); x=np.arange(p)
 a=x[:,None]; b=x[None,:]
 h=(p+1)//2
 zc=z.conj()[(a+b)%p]
 ph=np.exp((2j*np.pi/p)*(a*b*h%p))
 f=np.fft.ifft(zc*z[None,:],axis=1)*ph*p
 def fc(c):
  return f[(a*c)%p,(b*c)%p]
 R=[]; G=[]
 for s in reps(p):
  u=p-1-s
  si=pow(s,-1,p); ui=pow(u,-1,p)
  g=fc(s)*fc(u)+fc(si)*fc(u*si%p)+fc(ui)*fc(s*ui%p)
  R.append((g*f).sum().real/3)
  G.append((2*p*np.fft.ifft(g*ph,axis=1)*zc).sum(axis=0))
 n=np.linalg.norm(z)**2
 G=np.array(G)-6*3*p/(p+2)*n**2*z.conj()
 return np.array(R)-3*p/(p+2)*n**3, np.column_stack([G.real,-G.imag])
def run(p):
 z0=np.exp((-2j*np.pi/p)*(np.arange(p,dtype=np.int64)**4%p))/np.sqrt(p)
 z=z0.copy()
 for k in range(10):
  r,g=system(z)
  if k==0:
   sv=np.linalg.svd(g,compute_uv=False); mn=sv[-1];mx=sv[0];rank=sum(sv>1e-7)
   assert np.max(abs(r-4*(p-1)/(p*(p+2))))<1e-9
  if np.linalg.norm(r)<1e-11:break
  dz=np.linalg.lstsq(g,-r,rcond=1e-8)[0]
  if k==0:d0=np.linalg.norm(dz)
  z+=dz[:p]+1j*dz[p:]; z/=np.linalg.norm(z)
 return p,len(r)-rank,round(mn,4),round(mx,4),round(d0,5),round(np.linalg.norm(z-z0),5),k,'%.1e'%np.linalg.norm(r)
if __name__=='__main__':
 print("p rank_defect sigma_min sigma_max first_step displacement iterations residual")
 for p in range(7,524,6):
  if prime(p):print(*run(p),flush=True)
