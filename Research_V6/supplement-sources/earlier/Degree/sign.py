"""Two integer determinants certify the parity on an asymmetric slice."""
from degree import *
def mon(n,d):
    if n==1:yield (d,);return
    for i in range(d+1):
        for v in mon(n-1,d-i):yield (i,)+v
def matrices(P):
    n=len(P);d=5*n+1
    E=list(mon(n,d));ids={t:i for i,t in enumerate(E)}
    M=np.zeros((len(E),len(E)),dtype=np.int64)
    N=M.copy()
    for row,t in enumerate(E):
        j=next(i for i,e in enumerate(t) if e>=6)
        for e in mon(n,6):
            u=tuple(t[k]+e[k]-6*(k==j) for k in range(n))
            M[row,ids[u]]=P[(j,)+e]
        if j==n-1:N[row,row]=1
        else:N[row]=M[row]
    return M,N
def det(A):
    a=A.astype(object);prev=1;sign=1
    while len(a)>1:
        rows=np.flatnonzero(a[:,0])
        if not len(rows):return 0
        i=rows[0]
        if i:
            a[[0,i]]=a[[i,0]];sign*=-1
        v=a[0,0]
        T=v*a[1:,1:]-np.outer(a[1:,0],a[0,1:])
        require((T%prev==0).all(),'inexact division')
        a=T//prev
        prev=v
    return sign*a[0,0]
if __name__=='__main__':
    cases=json.loads(Path(__file__).with_name('slices.json').read_text())
    for p in [7,13]:
        P=poly(p,np.array(cases[str(p)][0]))
        M,N=matrices(P)
        a,b=det(M),det(N)
        require(a*b<0,'sign')
        print(p,len(M),'rows. Determinant signs',int(a>0)*2-1,int(b>0)*2-1,'product negative')
def nonsingular_mod(A,p=1009):
    # All dot products have at most 40 terms below 1009 squared.
    A=A.astype(np.int64)%p
    n=len(A)
    for k in range(0,n,40):
        B=A[k:,k:]
        m=min(40,len(B))
        C=B[:,:m].copy()
        for j in range(m):
            I=np.flatnonzero(C[j:,j])
            if not len(I):return False
            i=I[0]+j
            if i!=j:
                C[[j,i]]=C[[i,j]];B[[j,i]]=B[[i,j]]
            u=pow(int(C[j,j]),-1,p)
            C[j+1:,j]=C[j+1:,j]*u%p
            C[j+1:,j+1:]=(C[j+1:,j+1:]-np.outer(C[j+1:,j],C[j,j+1:]))%p
        for j in range(m):
            B[j+1:m,j:]=(B[j+1:m,j:]-np.outer(C[j+1:m,j],B[j,j:]))%p
        if m<len(B):
            # Multipliers are the elimination coefficients after swaps.
            E=C[m:,:]@B[:m,m:]
            B[m:,m:]=(B[m:,m:]-E.astype(np.int64))%p
    return True
if __name__=='__main__':
    M,N=matrices(poly(19,np.array(cases['19'][0])))
    require(nonsingular_mod(M) and nonsingular_mod(N),'19 modular verification')
    print(19,len(M),'rows. Both determinants nonzero modulo 1009. Sign of product follows from the separate parity check.')
