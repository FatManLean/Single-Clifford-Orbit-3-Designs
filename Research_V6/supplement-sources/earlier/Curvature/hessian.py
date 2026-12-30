"""Full real 146 by 146 Hessian. Independent enumeration of line pairs."""
from algebra import *
import json
from pathlib import Path
def orbit_rows(s):
    # Choose one input label and the increment as the free parameters.
    # Quotient by simultaneous multiplication by powers of 3.
    reps=[pow(5,j,p) for j in range(6)]
    a,i,j=np.meshgrid(np.arange(p),np.array([0]+reps),np.arange(p),indexing='ij')
    take=(i!=0)|np.isin(j,reps)|((j==0)&np.isin(a,[0]+reps))
    a,i,j=(v[take] for v in (a,i,j))
    k=(i+s*j+(1+s+s*s)*a)*pow(1+s,-1,p)%p
    need(i[0]==j[0]==k[0]==a[0]==0 and len(i)*12-11==p**3,'orbit split')
    return [i,j,k,(i+a)%p,(j+s*a)%p,(k-(1+s)*a)%p]
def form(x,contract=None):
    m=7;classes0=classes(6); ids=classes0*p
    # Table of four-slot products with either one or two conjugates
    # on the first pair and the remaining two as on the second pair.
    a,b,c,d=np.indices((m,m,m,m),dtype=np.int32).reshape(4,-1)
    z=split(x)
    def take(i):return z[0][i],z[1][i]
    et=gauss(take(a),take(b))
    T1=gauss(gauss(take(a),conj(take(b))),conj(gauss(take(c),take(d))))
    T2=gauss(et,conj(gauss(take(c),take(d))))
    aa=np.zeros((2,p*p),dtype=object);ab=aa.copy()
    for r,s in enumerate(R):
        rows=orbit_rows(s)
        cls=[classes0[h] for h in rows]
        tmp=np.zeros((2,2,p*p),dtype=object)
        for u in range(3):
            for v in range(u+1,6):
                b0=int(v>=3)
                mul=T2 if b0 else T1
                a,b,c,d=[cls[h] for h in range(6) if h not in (u,v)]
                key=((a*m+b)*m+c)*m+d
                pair=rows[u]*p+rows[v]
                for j in range(2):
                    vals=mul[j][key]
                    # origin orbit in the forthcoming 12-term sum is to
                    # have multiplicity one. Work at scale 12 temporarily.
                    vals=12*vals
                    vals[0]//=12
                    np.add.at(tmp[b0,j],pair,vals)
        wt=1 if contract is None else contract[r]
        aa+=tmp[0]*wt;ab+=tmp[1]*wt
    def orbit_add(U):
        U=U.reshape((2,p,p))
        A,B=np.zeros_like(U)
        for j in range(12):
            i=pow(3,j,p)*np.arange(p)%p
            A+=U[0][i[:,None],i]
            B+=U[1][i[:,None],i]
        need((A%12==0).all() and (B%12==0).all(),'multiplicity')
        return A//12,B//12
    A,B=orbit_add(aa);C,E=orbit_add(ab)
    A=A+A.T;B=B+B.T
    need((C==C.T).all() and (E==-E.T).all(),'mixed symmetry')
    return 2*75*p*np.block([[A+C,E-B],[-B-E,C-A]])
def full(x,D0):
    n,L,J,H,e,_,_,_,_=D0
    X=V@x; I=np.eye(2*p,dtype=int).astype(object)
    T=form(x,L)
    T-=219*sum(L)*(6*n*n*I+24*n*np.outer(X,X))
    need(((V@W).T@T@(V@W)==(L[:,None,None]*H).sum(0)).all(),'restricted Hessian cross-check')
    need(X@T@X==30*e,'Euler')
    # Scale by the indicated denominator for the normalized extended Hessian
    M=n*n*T-e*(6*n*I+24*np.outer(X,X))
    q=75**2*n**7
    need(np.trace(M)==-12*(p+2)*e*n,'trace identity')
    return M,q
if __name__=='__main__':
    x=arr(json.loads(Path('center.json').read_text()))
    d0=data(x)
    M,q=full(x,d0)
    U=np.array(M/q,dtype=float)
    t=np.linalg.eigvalsh(U)
    print(t[:3],t[70:76],t[-3:],sum(t<-1e-9))
    print('K',144*sum(t**4)/sum(t**2)**2)
