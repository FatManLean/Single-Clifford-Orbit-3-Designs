"""Numerical inverse test and low-degree semidefinite separation."""
import numpy as np
from scipy.sparse.linalg import eigsh,LinearOperator
import paths
from line_tests import isp
def data(p):
    assert isp(p) and p%6==1
    x=np.arange(p);m=p-1
    a=next(k for k in range(2,p) if all(pow(k,m//d,p)!=1 for d in range(2,m+1) if m%d==0 and isp(d)))
    e=np.array([pow(a,i,p) for i in range(m)])
    l=np.zeros(p,int);l[e]=np.arange(m)
    N=np.bincount(x*(x-1)**2%p,minlength=p)
    S=np.where(N[e[(-np.arange(m))%m]]==3)[0]
    g=N[e]-1.;eta=(-1.)**np.arange(m)
    K=np.fft.ifft(np.conj(np.fft.fft(eta*g))*np.fft.fft(g)).real/p
    return x,e,l,S,g,eta,K
def bottom(p):
    x,e,l,S,g,eta,K=data(p);n=len(S);m=p-1
    kh=np.fft.fft(K)
    def mv(z):
        v=np.zeros(m,dtype=z.dtype);v[S]=z.ravel()
        return z.ravel()+eta[S]*np.fft.ifft(kh*np.fft.fft(v)).real[S]
    op=LinearOperator((n,n),matvec=mv,dtype=float)
    w,V=eigsh(op,k=20,which='SA',tol=1e-10,v0=np.random.default_rng(102).normal(size=n),ncv=75)
    err=max(np.linalg.norm(mv(v)-a*v) for a,v in zip(w,V.T))
    assert err<1e-7
    def ch(t,j):return (t%p!=0)*np.exp((2j*np.pi/6)*((j*l[t%p])%6))
    y=x*(x-1)**2%p
    F=[]
    for j in (1,2,3):
        for k in (0,1,3):
            for b in (0,2,3):
                z=ch(x-b,j)*ch(x-1,k)
                h=np.zeros(p,complex);np.add.at(h,y,z)
                F.append(h[e[-S]]*ch(e[S],k))
    F=np.stack(F,axis=1)
    def report(M):
        M=M-M.mean(axis=0);U,d,_=np.linalg.svd(M,full_matrices=False)
        U=U[:,d>1e-8];q=np.sum(abs(U.conj().T@V)**2,axis=0)
        return len(U.T),*[round(t,6) for t in (len(U.T)/n,q.mean(),q.max())]
    # K_S f = E (L-I) f, not just a polynomial in L
    A=np.array([eta[S]*(mv(f.real)-f.real+1j*(mv(f.imag)-f.imag)) for f in F.T]).T
    print('edge',p,n,'lambda',w[0],w[-1],'error',err,'features (rank, random baseline, mean, max)',report(F),'with K',report(np.c_[F,A]),flush=True)
def sdp(p,d):
    x,e,l,S,g,eta,K=data(p);n=len(S);m=p-1
    C=g[(np.arange(m)[:,None]-np.arange(m))%m]/np.sqrt(p)
    P=np.eye(m)[:,S];W=C[::2][:,S]
    gens=[C,C.T,np.diag(eta),np.diag(g),np.diag(g[(-np.arange(m))%m])]
    words=[P];layer=[P]
    for j in range(d):
        layer=[A@X for A in gens for X in layer];words+=layer
    M=np.array(words).reshape(len(words),-1)
    _,s,U=np.linalg.svd(M,full_matrices=False)
    X=U[s>1e-8].reshape(-1,m,n);k=len(X)
    target=2*W.T@W-.15*np.eye(n)
    # seek symmetric Y: tr(Y target)<0, [tr(Y X_i^t X_j)] positive.
    # Direct linear solve seeking identity, with projection if inconsistent.
    i,j=np.triu_indices(k)
    L=np.array([(u.T@v+v.T@u)/2 for u,v in zip(X[i],X[j])]).reshape(len(i),-1)
    U,s,V=np.linalg.svd(L,full_matrices=False)
    keep=s>1e-9;Q=target.ravel()-V[keep].T@(V[keep]@target.ravel())
    if np.linalg.norm(Q)>1e-7:
        Y=np.eye(n)-Q.reshape(n,n)*((1+np.trace(target))/(Q@Q))
        typ='span separation'
    else:
        # alternating projection onto a positive dual moment matrix with fixed negative target
        G=np.vstack((L,target.ravel()));pi=np.linalg.pinv(G,rcond=1e-9)
        Z=np.eye(k)
        for a in range(300):
            Y=(pi@np.r_[Z[i,j],-1.]).reshape(n,n)
            H=np.zeros((k,k));H[i,j]=L@Y.ravel();H[j,i]=H[i,j]
            vals,vec=np.linalg.eigh(H)
            if vals[0]>.0001:break
            Z=(vec*np.maximum(.2,vals))@vec.T
        typ='dual feasibility'
    H=np.zeros((k,k));H[i,j]=L@Y.ravel();H[j,i]=H[i,j]
    if p==499 and d==2:
        np.savetxt("dual-candidate.txt",np.rint((Y+Y.T)*500000).astype(np.int64),fmt="%d")
    print('SOS',p,d,k,typ,'dual trace',np.sum(Y*target),'PSD min',np.linalg.eigvalsh(H)[0],'F norm Y',np.linalg.norm(Y),flush=True)
if __name__=='__main__':
    for p in (499,1039):
        for d in (1,2):sdp(p,d)
    bottom(5023);bottom(next(p for p in range(20000,20200) if p%24 in (7,19) and isp(p)))
