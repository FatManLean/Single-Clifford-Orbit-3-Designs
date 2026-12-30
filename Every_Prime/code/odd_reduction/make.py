from pathlib import Path
import sys, os, json
import numpy as np
_H=Path(__file__).resolve().parents
sys.path.insert(0,str(_H[2]/'checks'));sys.path.insert(0,str(_H[1]/'explicit_correction'))
from construct import candidate
from gram_and_step import jac,Fun
norm=np.linalg.norm
def odd(p,S,w):
    m=p-1
    q=(p-1)//2;B=np.zeros((p,q),complex);j=np.arange(1,q+1)
    B[j,j-1]=2**-.5;B[-j,j-1]=-2**-.5;B=np.c_[B,1j*B]
    # D_x(u)=sum x(j-a) conj(x(j)) e(b (j-a/2)).
    a=np.arange(p);i,j=np.meshgrid(a,a,indexing='ij')
    WR=lambda M: (p*np.fft.ifft(M,axis=1)*np.exp((-2j*np.pi/p)*(i*j*((p+1)//2)%p)))
    W=WR(w[j-i]*w[j].conj()).real
    # odd inputs have imaginary differential
    L=np.stack([WR(z[j-i]*w[j].conj()+w[j-i]*z[j].conj()).imag for z in B.T],axis=2)
    def mul(M,k):return M[np.ix_(k*a%p,k*a%p)]
    H=[]
    for s in map(int,S):
        v=[1,s,p-s-1]
        mask=np.zeros((p,p));sumL=np.zeros_like(L)
        for h in range(3):
            x,y=[v[r]*pow(v[h],-1,p)%p for r in ((h+1)%3,(h+2)%3)]
            mask+=mul(W,x)*mul(W,y)
            sumL+=mul(L,x)*mul(W,y)[:,:,None]
        T=p*np.fft.ifft(mask*np.exp((-2j*np.pi/p)*(i*j*((p+1)//2)%p)),axis=1)
        D=T[(i-j)%p,i]
        Q=(B.conj().T@D@B).real-L.reshape(-1,m).T@sumL.reshape(-1,m)-9*p/(p+2)*np.vdot(w,w).real**2*np.eye(m)
        H.append(Q+Q.T)
    H=np.array(H)
    return H,B
def strong(p,mode=0):
    S,w,f,J=jac(p,1)
    ev,U=np.linalg.eigh(J@J.T);n=len(S)
    if p%24 in (7,19):
        x,h=candidate(p,1,.8);x+=h
    else:x=w.copy()
    if mode==1:
        f=Fun(x,S)[0];P=U[:,:2]-np.outer(f,f@U[:,:2])/(f@f);U=np.linalg.qr(np.c_[P,U[:,2:]],mode='complete')[0]
    W=U[:,:2].T;U=U[:,2:].T
    A=np.linalg.qr(J.T@U.T)[0];A=A[:p]+1j*A[p:]
    even=lambda a: (a+a[-np.arange(p)])/2
    E=even(A);x=even(x)
    for _ in range(13):
        f,g=Fun(x,S);D=(g.conj()@E).real
        G=np.linalg.solve(U@D,U)
        if norm(U@f)<1e-12:break
        x-=E@(G@f)
    else:raise ValueError(p)
    L=W-W@D@G
    return S,x,E,G,L,W,f
def fit(H,T,rng,it=80):
    n,m,_=H.shape
    a,b=rng.normal(size=(2,m))/np.sqrt(m)
    for j in range(it+10):
        u=H@a;v=H@b
        lhs=np.r_[u@a/2,u@b/2,v@b/2]
        R=T-lhs
        D=np.block([[u,0*v],[v/2,u/2],[0*u,v]])
        alpha=.18 if j<it else 0
        t=np.r_[a,b]*(1-alpha)+D.T@np.linalg.solve(D@D.T,R+2*alpha*lhs)
        a,b=t.reshape(2,m)
    if norm(R)>1e-10:raise ValueError('plane')
    return t.reshape(2,m).T
def make(p):
    S,x,E,G,L,W,f=strong(p)
    H,B=odd(p,S,x)
    rng=np.random.default_rng(1234)
    Z=fit(H,np.r_[W[0],W[1],-W[0]],rng)
    C=(L@H.reshape(2+len(G),-1)).reshape(2,p-1,p-1)
    if p>=19:
        for _ in range(2):
            D=(C@Z).reshape(-1,p-1,Z.shape[1]).transpose(0,2,1).reshape(-1,p-1)
            N=np.linalg.qr(D.T,mode='complete')[0][:,len(D):]
            new=N@fit(N.T@C@N,np.array([1,0,0,1,-1,0]),rng)
            Z=np.c_[Z,new]
    def rr(a): return np.concatenate([a.real,a.imag],axis=0)
    def fixed(a,k):return np.rint(a*2**k).astype(np.int64).tolist()
    return dict(p=p,y=fixed(rr(x),20),Z=fixed(rr(B@Z),20),
                E=fixed(rr(E),32),G=fixed(G,32),L=fixed(L,32))
if __name__=='__main__':
    Path('data').mkdir(exist_ok=True)
    for p in map(int,sys.argv[1:]):
        d=make(p)
        Path('data/%d.json'%p).write_text(json.dumps(d,separators=(',',':'))+'\n')
        print('wrote',p,flush=True)
