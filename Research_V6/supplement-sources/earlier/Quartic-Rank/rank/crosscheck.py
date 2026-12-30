"""Original Weyl derivatives versus the cubic-curve formula.
The second check reconstructs the polynomial leading terms by summing
on the projective line directly. Neither check is needed in the proof.
"""
from curves import *
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from seek import Reduced
def compare(p):
    Z=Reduced(p)
    w=np.exp((-2j*np.pi/p)*Z.values)/np.sqrt(p)
    F,J=Z.system(w)
    u=np.arange(p)
    v=np.exp(2j*np.pi/p*u)
    x,y=np.indices((p,p),dtype=np.int64)
    C=(-x*y*(x+y))%p
    T=np.arange(1,p)
    d=w[Z.id]*v[T[:,None]*u%p]
    # Orthogonally project to the invariant subspace. The gradients at
    # w are fixed by every fourth-root dilation.
    P=np.zeros((p,Z.h))
    P[u,Z.id]=1/Z.norm[Z.id]
    d=d@P
    B=(J[:,:Z.h]-1j*J[:,Z.h:])@d.T*p/6
    err=0
    for j,s in enumerate(Z.s):
        V=-s*(1+s)
        z=v[(((2+s)*x+(1+2*s)*y)*pow(6,-1,p))%p]
        sums=np.zeros(p,complex)
        np.add.at(sums,C,z)
        ans=sums[(T**4%p)*(2*pow(3*V,-1,p))%p]
        err=max(err,max(abs(ans-B[j])))
    test(err<1e-9,(p,err))
    return err
def leading(p):
    r=(p-1)//6
    pair=coefficients(p)
    for k in [0,1]:
        for j in range(r):
            A,B=pair(2*j,k)
            # Substitute u=(1,t,-1-t), v=(1+h,h-1,-2h).
            # Constant term of the even moment and linear term of the odd one.
            M=N=0
            for t in range(1,p-1):
                c=-t*(1+t)
                M+=pow(1-t,6*j,p)*pow(c,-2*j-k*2*r,p)
                N+=(1+t)*pow(1-t,6*j+2,p)*pow(c,-2*j-1-k*2*r,p)
            scale=pow(-4,2*j+k*2*r,p)
            test((M+scale*A)%p==0,(p,j,k,'even'))
            test((N+4*scale*B*(6*j+1)*(6*j+2))%p==0,(p,j,k,'odd'))
if __name__=='__main__':
    primes=[p for p in range(7,140,6) if prime(p)]
    err=max(compare(p) for p in primes)
    for p in primes+[193,241,409,601]:leading(p)
    print('PASS Weyl comparison',len(primes),'primes, max error %.3g'%err)
    print('PASS exact projective-line leading terms',len(primes)+4,'primes')
