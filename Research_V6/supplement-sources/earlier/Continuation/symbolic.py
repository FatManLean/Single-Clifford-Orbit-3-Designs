"""Independent algebra checks for Theorems 1-3. Requires SymPy."""
import sympy as sy
from itertools import product
from matrix import require,ratios
x,y,p,t=sy.symbols('x y p t',real=True)
r=x*x+y*y
D=p+2*x+r
C=(1+2*x+r)**3-1-6*x-6*(x*x-y*y)-9*r
A=p**3+6*p*p*x+6*p*(x*x-y*y)+9*p*r+C
E=2*(p-1)*(x**3-3*x*y*y)
F=A/D**3

def ident(q):
    require(sy.cancel(q)==0,'symbolic equality')

def direct(n,s):
    # Count the terms of the line criterion by the number of zeros on
    # each side. Includes the isotropic case without a separate branch.
    count=[[0]*4 for _ in range(4)]
    for a,i,j in product(range(n),repeat=3):
        k=(i+s*j+(1+s+s*s)*a)*pow(1+s,-1,n)%n
        I=(i,j,k)
        O=((i+a)%n,(j+s*a)%n,(k-(1+s)*a)%n)
        count[I.count(0)][O.count(0)]+=1
    val=sum(count[i][j]*(1+x+sy.I*y)**i*(1+x-sy.I*y)**j for i,j in product(range(4),repeat=2))
    ident(val-(A+int((s*s+s+1)%n==0)*E).subs(p,n))

def identities():
    for n in [7,13,19,31]:
        for s in ratios(n):direct(n,s)
    G=F.subs({x:-3*t,y:sy.sqrt(3)*t})
    ident(G.diff(t)+72*t*(p-1)*(p-12*t**2)*(p+12*t**2-15*t)/(p+12*t**2-6*t)**4)
    ident((G-3/(p+2)).subs(p,12*t*t)-(12*t**2-1)*(16*t**3-24*t**2+4*t+3)/(2*(4*t-1)**3*(6*t*t+1)))
    ident(F.subs(x,0)-(p+3)/(4*p)-3*(p-1)*(y*y-p)**2/(4*p*(y*y+p)**2))
    ident(G.subs({p:13,t:1})-sy.Rational(1243,6859))
    a={p:7,x:0,y:sy.sqrt(7)}
    ident(F.diff(x).subs(a)-sy.Rational(9,98))
    ident((E/D**3).diff(x).subs(a)+sy.Rational(9,98))
    q=t**4-3*t**2+2*t
    ident(q.subs(t,-(1+sy.sqrt(3))/2)+sy.Rational(9,4)+3*sy.sqrt(3)/2)
    print('PASS line counts and symbolic identities')
from sympy import sqrt,I,zeros,expand,prod,eye,conjugate,Matrix,Rational,trace
def saddle():
    z=[1+I*sqrt(7)]+[1]*6
    v=Matrix([1]*7+[sqrt(7)]+[0]*6)
    S=zeros(14,14)
    for h,x,y in product(range(7),repeat=3):
        ix=[(h+t*a)%7 for t in (x,y) for a in (1,2,4)]
        values=[z[u] if j<3 else conjugate(z[u]) for j,u in enumerate(ix)]
        for j,k in product(range(6),repeat=2):
            if j==k:continue
            a,b=ix[j],ix[k]
            t=prod(values[l] for l in range(6) if l not in (j,k))
            u=I if j<3 else -I
            w=I if k<3 else -I
            S[a,b]+=t;S[a,b+7]+=w*t;S[a+7,b]+=u*t;S[a+7,b+7]+=u*w*t
    K=(7*S.applyfunc(expand)/196-15*eye(14)-Rational(60,14)*v*v.T).applyfunc(expand)
    d=Matrix([0,1,-1,0,0,-1,1]+[0]*7)
    ident((d.T*K*d)[0]/(2*14*7)+sy.Rational(3,14))
    z=sy.Symbol('lambda')
    desired=z**2*(z-42)*(z-18)*(z-3)*(z+33)*(2*z-15)**2*(2*z+21)**2*(4*z**2+84*z+189)**2/256
    ident(K.charpoly().as_expr()-desired)
    ident(trace(K)+18)
    ident(12*trace(K**4)/trace(K**2)**2-sy.Rational(12797,4056))
    print('PASS full Hessian at the seven-dimensional saddle')
if __name__=='__main__':
    identities()
    saddle()
