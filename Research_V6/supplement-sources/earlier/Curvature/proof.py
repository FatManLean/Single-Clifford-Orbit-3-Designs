"""A stationary point, its index, and moment enclosures. Run from this directory."""
from hessian import *
def pd(B):
    # Sylvester's criterion by symmetric fraction-free elimination
    need((B==B.T).all(),'PD symmetry')
    prev=1
    while len(B):
        s=B[0,0]
        need(s>0,'nonpositive pivot')
        B=s*B[1:,1:]-np.outer(B[1:,0],B[0,1:])
        need((B%prev==0).all(),'Bareiss division')
        B=B//prev
        prev=s
def read(name):return arr(json.loads(Path(name+'.json').read_text()))
def stationary(x,d0):
    n,L,J,H,e,g,a,h,b=d0
    need(x[6]>0 and x[13]==0 and abs(n-S**2)*10**10<S**2,'gauge and norm')
    need(dot(g)*10**100<a*a,'small gradient')
    I=np.eye(12,dtype=int).astype(object)
    pd(h-b*I)
    Z=n*J-6*np.outer(L,W.T@D@x)
    pd(10**4*S*S*(Z.T@Z)-(75*n**4)**2*I)
    y=Q(e,75**2*n**6)
    need(Q(111887361,10**12)**2<y<Q(111887362,10**12)**2,'residual')
    print('Restricted Hessian > I, residual and rank confirmed.',flush=True)
K=10**13
def inertia(U):
    # P/12 projects to the complement of the fixed sector.
    I=np.eye(146,dtype=int).astype(object)
    P=12*I-(V*(12//D.diagonal()))@V.T
    need((P@V==0).all() and (P@P==12*P).all(),'projector')
    for B,neg,pos in [(I,72,72),(P,65,67)]:
        C=B@U@B
        # Floating point only proposes subspaces. Check their signs exactly.
        vec=np.linalg.eigh(C.astype(float)/K)[1]
        for s,X in [(-1,vec[:,:neg]),(1,vec[:,-pos:])]:
            Y=B@np.rint(X*10**12).astype(np.int64).astype(object)
            G=Y.T@(s*U-(K//10**7)*I)@Y
            need((G==G.T).all() and (2*G.diagonal()>abs(G).sum(1)).all(),'definite subspace')
        print('Certified dimensions (-,+)',neg,pos,flush=True)
def moments(U):
    T=U@U; t2=Q(dot(U),K**2);t3=Q((T*U).sum(),K**3);t4=Q(dot(T),K**4)
    E=Q(2,10**11);R0=Q(1,10)
    need(t2<(R0-E)**2,'Frobenius norm')
    a,b,c=[j*E*R0**(j-1) for j in [2,3,4]]
    lo=144*(t4-c)/(t2+a)**2;hi=144*(t4+c)/(t2-a)**2
    need(t2>a and t3>b and Q(218,100)<lo<hi<Q(219,100),'kurtosis')
    g1=144*(t3-b)**2/(t2+a)**3;g2=144*(t3+b)**2/(t2-a)**3
    need(Q(3,100)**2<g1<g2<Q(4,100)**2,'skew')
    print('Outward display of fourth moment',int(lo*10**5)/10**5,(1+int(hi*10**5))/10**5,flush=True)
    print('Third moment in (0.03, 0.04).',flush=True)
    # The full fixed-space projector has two extra directions,
    # both exactly null for A at the true critical point.
    P=(V*(12//D.diagonal()))@V.T
    VU=P@U;CU=12*U-VU
    active=Q(dot(VU),(12*K)**2)
    C2=Q((CU*CU.T).sum(),(12*K)**2)
    C1=Q(np.trace(CU),12*K)
    need(Q(57,1000)<(active-a)/(t2+a) and (active+a)/(t2-a)<Q(58,1000),'active fraction')
    need(C1>13*E and C2-a>2300*(C1+13*E)**2,'compressed moments')
    print('0.057 < beta < 0.058. Positive trace on the kernel, second moment > 2300 times its square.',flush=True)
def verify():
    x=read('center')
    d0=data(x);stationary(x,d0)
    M,q=full(x,d0)
    U=(M*K)//q
    need((U==U.T).all(),'ambient symmetry')
    inertia(U);moments(U)
    return U
if __name__=='__main__':verify()
