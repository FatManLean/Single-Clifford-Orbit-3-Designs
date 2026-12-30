from core import *
def loadpoint(p,prefix):
    return np.array(json.loads((HERE/(prefix+str(p)+'.json')).read_text()),dtype=object)
def inner(p,J,d,weights,F,e,first):
    # J/d has repeated columns (initial Fourier basis), or columns scaled
    # down by reciprocal class sizes (second step). weights are exact.
    n=len(F)
    G=(J*weights)@J.T
    I=np.eye(n,dtype=int).astype(object)
    M=d*d
    A=(G/M).astype(float)
    q=10**9
    T=np.linalg.inv(np.linalg.cholesky(A-0.36*np.eye(n)))
    C=np.array([[int(round(t*q)) for t in row] for row in T],dtype=object)
    Z=C@(25*G-9*M*I)@C.T-I*25*M*q*q
    require(10**6*sq(Z)<(25*M*q*q)**2,'singular value')
    reg=A+np.eye(n)/p**2
    a=10**23
    v=np.array([round(t*a) for t in np.linalg.solve(reg,(F/e).astype(float))],dtype=object)
    def residual():
        return (p*p*G+M*I)@v*e-p*p*M*a*F
    den=p*p*M*a*e
    for _ in range(2):
        err=residual()
        v-=np.array([round(t*a) for t in np.linalg.solve(reg,(err/den).astype(float))],dtype=object)
    require(10**36*sq(residual())<den**2,'linear residual')
    u=J.T@v
    l=30 if first else 1100
    require(sq(v)*l*l<a*a and ((u*u)@weights)*l*l<(a*d)**2,'step size')
    return u,a*d
def initial(exe,p):
    vals=sorted({pow(i,4,p) for i in range(p)})
    h=len(vals)
    z={v:i for i,v in enumerate(vals)}
    rid=[z.get(t,-1) for t in range(p)]
    ids=[z[pow(i,4,p)] for i in range(p)]
    w=[ids.count(i) for i in range(h)]
    r=ratios(p)
    R=roots(p)
    data=[p,len(r),h,*rid,*r]
    for a,b in R:data.extend((a,b))
    out=subprocess.run([str(exe)],text=True,input=' '.join(map(str,data))+'\n',stdout=subprocess.PIPE,check=True)
    J=np.array([list(map(int,line.split())) for line in out.stdout.splitlines()],dtype=object)
    require(J.shape==(len(r),2*h),'initial shape')
    require(not any(J[:,0]) and not any(J[:,h]),'initial zero')
    J[:,0]=24*(p-1)*D//(p*(p+2))
    F=np.array([4*(p-1)]*len(r),dtype=object)
    weight=np.array(w*2,dtype=object)
    u,d=inner(p,J,D,weight,F,p*(p+2),True)
    y=loadpoint(p,'y')
    rt=isqrt(P*P//p)
    # Compute w times (1 minus the modulated correction).
    err=[]
    for k,t in enumerate(vals):
        i=ids.index(k)
        ar=d*D;ai=0
        for j,l in enumerate(ids):
            a,b=R[(i*j)%p]
            ar-=u[l]*a-u[h+l]*b
            ai-=u[l]*b+u[h+l]*a
        a,b=R[(-t)%p]
        rr=rt*(a*ar-b*ai);ii=rt*(a*ai+b*ar)
        err.append(w[k]*((rr-y[k]*P*d*D)**2+(ii-y[k+h]*P*d*D)**2))
    require(sum(err)*10**28<(P*d*D*D)**2,'first point')
    print(p,'initial enclosure PASS',flush=True)
def middle(p,J,L):
    vals=sorted({pow(i,4,p) for i in range(p)})
    ids=[vals.index(pow(i,4,p)) for i in range(p)]
    w=np.array([ids.count(i) for i in range(len(vals))]*2,dtype=object)
    k=np.array([1 if t==1 else 2 for t in w],dtype=object)
    # True shared gradient approximated by J*k/10^11.
    weights=k*k//w
    u,d=inner(p,J,10**11,weights,L,10**15,False)
    y=loadpoint(p,'y')
    x=loadpoint(p,'x')
    # A step in physical coordinates divides the shared gradient by w.
    err=(y-x)*d*4-D*u*(4*k//w)
    require((err*err)@w*10**18<(4*D*d)**2,'second point')
    require(sq(J)*2<(200*10**11)**2,'midpoint derivative')
    print(p,'second enclosure PASS',flush=True)
if __name__=='__main__':
    import constants
    with tempfile.TemporaryDirectory() as t:
        exe=Path(t)/'start'
        alg=Path(t)/'integer'
        for dst,src in [(exe,'initial.cpp'),(alg,'count.cpp')]:
            subprocess.run(['g++','-std=c++20','-O3','-fopenmp','-fsanitize=undefined','-fno-sanitize-recover=all',str(HERE/src),'-o',str(dst)],check=True)
        for p in map(int,sys.argv[1:] or (1321,1381,1303,1459)):
            require(prime(p) and 1300<=p<=1500 and p%6==1,'prime')
            initial(exe,p)
            middle(p,*evaluate(alg,p,"y"))
            J,L=evaluate(alg,p,"x")
            if os.environ.get('AUDIT')=='1':
                from audit import compare
                compare(p,J,L)
