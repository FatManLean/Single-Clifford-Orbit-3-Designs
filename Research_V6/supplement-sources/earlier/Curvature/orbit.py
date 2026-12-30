"""Projective stabilizer using only integer bounds for Weyl expectations."""
from proof import *
def phases():
    # 2*pi by Machin's formula, then 70 terms of the exponential.
    P=10**40
    atan=lambda m:sum(((-1)**j*P)//((2*j+1)*m**(2*j+1)) for j in range(40))
    tau=32*atan(5)-8*atan(239)
    out=[]
    for j in range(p):
        t=tau*(j if 2*j<p else j-p)
        a,b=P,0
        for k in range(70,0,-1):
            a,b=P+(-b*t)//(k*p*P),a*t//(k*p*P)
        out.append((a,b))
    return P,arr(out).T
def stabilizer():
    X=V@read('center')
    n=dot(X)
    x,y=split(X)
    need(min(x*x+y*y)*10**4>4*n and max(x*x+y*y)*10**2>3*n,'nonflat full support')
    P,(C,SN)=phases()
    # Real part suffices as the state is even.
    j=np.arange(p);b=j[:,None]
    U=np.empty((p,p),dtype=np.int64)
    for a in range(p):
        l=(j+a)%p
        ix=b*((j+a*37)%p)%p
        v=abs(C[ix]@(x*x[l]+y*y[l])-SN[ix]@(y*x[l]-x*y[l]))
        U[a]=np.array((v*10**8)//(n*P),dtype=np.int64)
    A,B,C,D=np.indices((p,p,p,1),dtype=np.int64).reshape(4,-1)
    ix=A!=0
    A,B,C=[t[ix] for t in [A,B,C]]
    inv=np.array([0]+[pow(i,-1,p) for i in range(1,p)])
    D=((1+B*C)*inv[A])%p
    i,j=np.indices((p-1,p)).reshape(2,-1)
    A=np.r_[A,0*i];B=np.r_[B,i+1];C=np.r_[C,-inv[i+1]%p];D=np.r_[D,j]
    need(len(A)==p*(p*p-1) and ((A*D-B*C)%p==1).all(),'SL(2,p)')
    for u,v in [(1,0),(0,1),(1,1),(2,0),(0,2),(1,2),(2,1),(3,1),(1,3),(3,2),(2,3)]:
        sel=abs(U[(A*u+B*v)%p,(C*u+D*v)%p]-U[u,v])<=1500000
        A,B,C,D=[x[sel] for x in (A,B,C,D)]
        if len(A)==12:break
    need(len(A)==12 and (B==0).all() and (C==0).all() and set(A)=={pow(3,i,p) for i in range(12)},'dilation stabilizer candidates')
    print('Twelve possible symplectic parts. Endpoint stabilizer order 6. Orbit size',p**3*(p*p-1)//6,flush=True)
if __name__=='__main__':stabilizer()
