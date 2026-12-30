"""Direct projective counts for the quintic obstruction in sample primes."""
from itertools import permutations
from math import isqrt
import numpy as np
def verify(p):
    roots={j for j in range(p) if (j*j+j+1)%p==0}
    i,j=np.indices((p,p)).reshape(2,-1)
    a=np.r_[np.ones_like(i),np.zeros(p+1,dtype=int)]
    i=np.r_[i,np.ones(p,dtype=int),0]
    j=np.r_[j,np.arange(p),1]
    good=set()
    for s in range(1,p-1):
        U=(1+s+s*s)%p
        ratios={b*pow(c,-1,p)%p for c,b,_ in permutations((1,s,-1-s))}
        if U==0 or any(-r%p in roots for r in ratios):continue
        k=(i+s*j+(1+s+s*s)*a)*pow(1+s,-1,p)%p
        X=np.array([i,j,k]);Y=(X+a*np.array([1,s,-1-s])[:,None])%p
        e=((Y**5-X**5).sum(0)%p)==0
        W=p*e.astype(int)-1
        chi=1 if pow(-2*U,(p-1)//2,p)==1 else -1
        good.add(chi)
        if 1+W.sum()!=p*(3*p-2-3*chi):raise ArithmeticError('full sum')
        for r in range(3):
            if 1+W[X[r]==0].sum()!=4*p:raise ArithmeticError('plane')
            for t in range(3):
                if 1+W[(X[r]==0)&(Y[t]==0)].sum()!=p:raise ArithmeticError('mixed')
                if r!=t and 1+W[(X[r]==0)&(X[t]==0)].sum()!=0:raise ArithmeticError('pair')
    if good!={-1,1}:raise ArithmeticError('two signs')
if __name__=='__main__':
    ps=[p for p in range(25,151,6) if p%5!=1 and all(p%i for i in range(2,isqrt(p)+1))]
    for p in ps:verify(p)
    print('Quintic counts verified at',ps)
