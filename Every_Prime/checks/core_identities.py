"""Separate check of Every-Prime, Part K, Theorems 1 and 2, by brute-force counts. Shares no code with
code/core_transfer. Theorem 2 is checked for every r, Theorem 1 entry by entry; also prints the rank of Z.
usage: python3 -B core_identities.py 31 37 103 199 409 601 1009 1303"""
import sys, numpy as np
from itertools import permutations
def run(p):
    m=p-1; X=np.arange(p)
    gen=next(q for q in range(2,p) if len({pow(q,j,p) for j in range(m)})==m)
    lg={pow(gen,j,p):j for j in range(m)}
    eta=lambda u: 1 if lg[u%p]%2==0 else -1
    N=np.bincount(X*(X-1)**2%p,minlength=p); g=N-1
    # Theorem 2: p*kappa(r) = -t_r - 1 - eta(r) for r!=1 ; p*kappa(1) = -2-eta(3)
    bad=0
    for r in range(1,p):
        k=sum(eta(u)*g[u]*g[u*r%p] for u in range(1,p))
        f=(X**3-X)%p; cnt=np.bincount(f,minlength=p)
        aff=int(cnt[(r*X**3-X)%p].sum())
        nu=0 if lg[r]%3 else 3
        if r==1:
            ok = k==-2-eta(3)
        else:
            t=p+1-(aff+nu); ok = k==-t-1-eta(r)
        bad+= not ok
    # Theorem 1 via Gram from scratch: rows = classes of (1,s,-1-s); G_{vv'} from line counts M_v(z)
    S=set(range(1,p-1)); reps=[]
    while S:
        s=min(S); orb={b*pow(a,-1,p)%p for a,b in permutations((1,s,(-1-s)%p),2)}; reps.append(s); S-=orb
    T=[];Ms=[];kind=[]
    for s in reps:
        U=(1+s+s*s)%p; V=(-s*(1+s))%p; iv=pow(V,-1,p)
        Ms.append(np.bincount((1+((X**3-U*X)%p)*iv)%p,minlength=p))
        T.append(U**3*iv*iv%p)
    ordi=[i for i,s in enumerate(reps) if T[i]!=0 and T[i]!=27*pow(4,-1,p)%p]
    Tl=[T[i] for i in ordi]
    Sset={pow(u,-1,p) for u in range(1,p) if N[u]==3}
    assert set(Tl)==Sset and len(Tl)==len(Sset)
    # pG_oo from the centred count formula (Part I p.2), entries over z!=0
    Mo=np.array([Ms[i][1:] for i in ordi],float)-(p-3)/m
    pG=Mo@Mo.T+4/(p*m)
    e=np.ones(len(Tl)); d=np.array([eta(t) for t in Tl],float)
    chi=np.array([np.exp(2j*np.pi*(lg[t]%3)/3) for t in Tl])
    a=2*chi.real; b=2*chi.imag/np.sqrt(3)
    kap={r:sum(eta(u)*g[u]*g[u*r%p] for u in range(1,p))/p for r in range(1,p)}
    K=np.array([[kap[t*pow(t2,-1,p)%p] for t2 in Tl] for t in Tl])
    L=np.eye(len(Tl))+d[:,None]*K
    Z=(np.outer(e,d)+np.outer(d,e)-(4+4/p)*np.outer(e,e)-.5*np.outer(a,a)-1.5*np.outer(b,b))/p
    err=abs(pG/p-L-Z).max()
    rk=np.linalg.matrix_rank(Z,tol=1e-9)
    print(p,'thm2 failures',bad,'thm1 max err %.1e'%err,'rank Z',rk,'lmin L %.4f'%np.linalg.eigvalsh(L)[0],flush=True)
for p in map(int,sys.argv[1:]): run(p)
