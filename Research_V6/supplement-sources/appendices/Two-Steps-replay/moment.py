"""Bounds for the two regularized moments at the exact second point."""
from core import *
# Caps are checked in core.py and here.
caps={1321:('2.45','4.21e-7','.458'),1381:('1','2e-8','.311'),1303:('1.3','1.1e-8','.283'),1459:('1.4','1.1e-8','.284')}
def check(p,u=None,e=None):
    U,E,d=map(Q,caps[p])
    if u is not None: require(u<U and e<E,'moment inputs')
    X=json.loads((HERE/('x%d.json'%p)).read_text())
    vals=sorted({pow(i,4,p) for i in range(p)})
    ids=[vals.index(pow(i,4,p)) for i in range(p)]
    h=len(vals)
    m=[ids.count(i) for i in range(h)]*2
    tab=roots(p)
    t=isqrt(P*P//p)
    z=[(tab[-v%p][k]*t+P//2)//P for k in [0,1] for v in vals]
    require(p*sum(int(w)*(a-b)**2 for w,a,b in zip(m,X,z)) < (d-Q('2e-7'))**2*D**2,'distance')
    A=U**2/p
    B=p**4*(1+d*d)*E**2
    T=(5832*A+Q(175,3)*B)/p
    require(T<Q(1,20),'two-moment test')
    print(p,'upper bounds A,B,T',float(A),float(B),float(T),flush=True)
if __name__=='__main__':
    for p in caps:check(p)
