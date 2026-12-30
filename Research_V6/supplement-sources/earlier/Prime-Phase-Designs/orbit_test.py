"""Independent numerical check by enumerating every Clifford in small dimensions.
No Weyl-label reduction or line tests. Average |<v|U|w>|^6 over the group.
For a mixture use all ordered pairs of its input rays.
"""
import numpy as np
from math import comb
import json
from pathlib import Path

def overlap(p,states):
    x=np.arange(p)
    e=np.exp((2j*np.pi/p)*x)
    A,B=np.indices((p,p)).reshape((2,-1))
    phase=e[(A[:,None]*x[None,:]**2+B[:,None]*x[None,:])%p]
    # One row for each input phase, one column per coordinate.
    total=0.0
    for v in states:
        left=phase*v.conj()
        for w in states:
            right=phase*w
            for r in range(1,p):
                mono=w[(r*x[None,:]+x[:,None])%p]
                total+=np.sum(np.abs(left@mono.T)**6)
                Fourier=e[(r*x[:,None]*x[None,:])%p]/np.sqrt(p)
                total+=np.sum(np.abs(left@Fourier@right.T)**6)
    return total/(len(states)**2*p**3*(p*p-1))

def check(p):
    x=np.arange(p)
    e=np.exp((2j*np.pi/p)*x)
    lo,hi=0.0,float(p)
    for _ in range(65):
        q=(lo+hi)/2
        if (p-1)*q**3-6*(p-1)*q**2+18*p*q-p*p*(p-4)>0:hi=q
        else:lo=q
    states=[]
    left=set(range(1,p))
    while left:
        c=min(left)
        left-={c*pow(r,3,p)%p for r in range(1,p)}
        states.append((e[(-c*x**3)%p]+1j*np.sqrt(q)*(x==0))/np.sqrt(p+q))
    target=1/comb(p+2,3)
    error=abs(overlap(p,states)/target-1)
    if error>1e-10:raise ValueError(('cubic',p,error))
    print('Cubic',p,len(states),p**3*(p*p-1),'PASS')
    if p%3==1:
        data=json.loads((Path(__file__).resolve().parent/'quartic'/'centers.json').read_text())
        r=next(r for r in data if r['p']==p)
        a,b=np.split(np.array(r['x'],dtype=float)/r['D'],2)
        labels=np.unique(x**4%p,return_inverse=True)[1]
        z=(a+1j*b)[labels]
        error=abs(overlap(p,[z/np.linalg.norm(z)])/target-1)
        if error>1e-10:raise ValueError(('quartic center',p,error))
        print('Corrected quartic center',p,1,p**3*(p*p-1),'PASS')

if __name__=='__main__':
    for p in (5,7,11,13,17,19):check(p)
