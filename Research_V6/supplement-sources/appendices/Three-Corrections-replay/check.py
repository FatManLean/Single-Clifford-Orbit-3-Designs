"""Exact comparisons for the fixed three-step update. Run replay.py to regenerate the inputs."""
from points import *
A=10**24
T=10**18
q=1<<21
I=np.eye(n,dtype=np.int64)
def gram_check(M,scale,low=True):
    # Bound the operator norm of M/scale. Optionally prove full row rank.
    B=((M.astype(object)*q+scale//2)//scale).astype(np.int64)
    require(B.shape[0]==n and B.shape[1]<=2*h and int(np.max(np.abs(B)))<=20*q, 'Gram factors')
    G=B@B.T.copy()
    for H in ([G-((105*q*q)//100)*I] if low else [])+[225*q*q*I-G]:
        L=np.rint(np.linalg.cholesky(H.astype(float))).astype(np.int64)
        require(L.min()>=-20*q and L.max()<=20*q,'triangular factor')
        R=(H-L@L.T.copy()).astype(object)
        require(10000*sq(R)<q**4,'Gram comparison')
    print('Integer Gram check passed', 'both bounds' if low else 'upper bound',flush=True)
def getJ(exe):
    data=[p,n,h-1,*rows,*[2*pow(3*c,-1,p)*t%p for t in vals[1:]],*(u for pair in roots(p) for u in pair)]
    res=subprocess.run([str(exe)],text=True,input=' '.join(map(str,data))+'\n',stdout=subprocess.PIPE,check=True)
    return np.array([list(map(int,line.split())) for line in res.stdout.splitlines()],dtype=np.int64)
def phase():
    tab=roots(p)
    rt=isqrt(P*P//p)
    w=np.array([[(a*rt+P//2)//P for a in tab[-c*v%p]] for v in vals],dtype=object)
    z=next(k for k in range(2,p) if k*k%p==p-1)
    ij=np.outer(reps,reps[1:])%p
    re=np.array([a for a,b in tab],np.int64)
    return np.r_[w[:,0],w[:,1]], (re[ij]+re[(z*ij)%p]).astype(object)
def value(V,X):
    N=sum(int(t)**2*w for t,w in zip(X,weights*2))
    L=V*((p+2)*(D**6>>55))-9*p*N**3
    den=3*(p+2)*D**6
    return (T*L+den//2)//den
def norm2(v):return int((v*v)@np.array(weights*2,dtype=object))
def corrections(J,points,values):
    w,E=phase()
    jt=J.astype(object)
    Z=J.astype(float)/D
    G=Z@Z.T
    f0=np.full(n,(4*(p-1)*T+p*(p+2)//2)//(p*(p+2)),dtype=object)
    den=A*D**2
    old=w
    for j in range(3):
        X=points[j]
        f=f0 if j==0 else values[j-1]
        v=np.array([round(a*A) for a in np.linalg.solve(G,(f/T).astype(float))],dtype=object)
        u=jt.T@v
        err=jt@u*T-f*den
        require(sq(v)*100**2<A*A,'dual size')
        require(sq(u)*100**2<(A*D)**2,'primal size')
        require(sq(err)*10**28<(den*T)**2,'solve residual')
        re=E@u[:h-1]
        im=E@u[h-1:]
        step=np.r_[w[:h]*re-w[h:]*im,w[:h]*im+w[h:]*re]
        diff=(X-old)*den+step
        print('Update',j+1, 'linear defect',float(sq(err))**.5/(den*T),'center defect',float(norm2(diff))**.5/(den*D),flush=True)
        require(norm2(diff)*10**(28 if j==0 else 24)<(den*D)**2,'update')
        require(norm2(X-w)*p*1000**2 < D**2*432**2,'scaled displacement')
        require(norm2(X-points[2])*(9500 if j==0 else 330000)**2<D*D,'distance to final center')
        old=X
    return w
def derivative(C,X,w):
    W=np.array(weights*2,dtype=object)
    S=np.array([1 if t==1 else 2 for t in W],dtype=object)
    N=norm2(X)
    L=C*((p+2)*(D**5>>48))-18*p*N*N*X*W
    M=2*(p+2)*D**5
    H=((L*(2//S)*T+M//2)//M)
    gram_check(H,T,False)
    r=w*S
    s=np.r_[-r[h:],r[:h]]
    Hh=H*D**2-np.outer(H@r,r)-np.outer(H@s,s)
    gram_check(Hh,T*D**2)
    print('Certified derivative and horizontal projection',flush=True)
def check(J,lines):
    require(len(lines)==3*n,'record count')
    V=np.array([int(t) for t in lines[:2*n]],dtype=object).reshape(2,n)
    U=np.array([list(map(int,t.split())) for t in lines[2*n:]],dtype=object)
    require(U.shape==(n,1+2*h),'gradient shape')
    points=[np.array(load(i),dtype=object) for i in range(1,4)]
    values=[value(v,x) for v,x in zip([V[0],V[1],U[:,0]],points)]
    require(sq(values[2])*10**16<(16*T)**2,'residual')
    print('Last center residual',float(sq(values[2]))**.5/T,flush=True)
    gram_check(J,D)
    w=corrections(J,points,values)
    derivative(U[:,1:],points[-1],w)
