"""SPDX-License-Identifier: Apache-2.0
Exact rational T3 coefficients via a physical slot at 0 and one at 1.
Small-prime verification of the formulas, not an asymptotic estimate.
"""
from fractions import Fraction as Q
from math import lcm,isqrt
from phase import rows
import sys
assert __debug__
def calc(p):
    assert p%24 in (7,19) and all(p%i for i in range(2,isqrt(p)+1))
    delta=Q(4*(p-1),p*(p+2))
    g=1-Q(3,p)-Q(4,p*p)
    A=-delta*(p-1)/(12*p*p)
    B=-delta/(15*g*p)
    D=lcm(A.denominator*(p-1),B.denominator)
    # arithmetic in Z[X]/(X^p-1), canonical reduction modulo Phi_p when needed
    def zero():return [0]*p
    def unit(n):return [n]+[0]*(p-1)
    def auto(x,a):return [x[i*pow(a,-1,p)%p] for i in range(p)]
    def bar(x):return x[:1]+x[:0:-1]
    def tr(x):return p*x[0]-sum(x)
    def rot(x,k):k%=p;return x[-k:]+x[:-k]
    def add(x,y):return [a+b for a,b in zip(x,y)]
    def scale(x,b):return [a*b for a in x]
    def scalar(x):
        assert len(set(x[1:]))==1
        return x[0]-x[1]
    def mul(x,y):
        if max(map(abs,x))==0 or max(map(abs,y))==0:return zero()
        # balanced integer packing, no carry between convolution coefficients
        bits=(2*p*max(map(abs,x))*max(map(abs,y))).bit_length()+1
        mask=(1<<bits)-1
        def pack(z):
            t=0
            for a in reversed(z):t=(t<<bits)+a
            return t
        v=pack(x)*pack(y);out=zero()
        for i in range(2*p-1):
            z=v&mask
            if z>>(bits-1):z-=1<<bits
            out[i%p]+=z
            v=(v-z)>>bits
        assert not v
        return out
    inv6=pow(6,-1,p)
    one=zero()
    for k in range(1,p):
        t=2*k**4*pow(3,-1,p)%p
        one[k]+=int(D*A/(p-1))
        for x in range(1,p):
            for y in range(1,p):
                z=2*t*pow(x*y,-1,p)%p
                one[(k-(x+y+z)*inv6)%p]+=int(D*A)
                z=(-x-y)%p
                if -2*x*y*z%p==t:one[(k-(x+y-2*z)*inv6)%p]+=int(D*B)
    a=[zero()]+[auto(one,j**4%p) for j in range(1,p)]
    for b in a[1:]:a[0]=add(a[0],scale(b,-1))
    D0=scalar(mul(a[0],bar(a[0])))
    l=(tr(mul(one,bar(one)))+D0)//p
    assert l* p==tr(mul(one,bar(one)))+D0
    assert Q(l,D**2)==delta**2*(Q((p-1)*(p-2),144*p)+Q(56,25)/(144*g))
    def grad(s,i):
        v=[1,s,-s-1];U=1+s+s*s
        W=[zero() for _ in range(6)]
        for j in range(3):
            k=(j+1)%3;b=(j+2)%3
            for step in range(p):
                for free in range(p):
                    X=[0]*3;X[j]=i;X[k]=free
                    X[b]=(-step*U-i*v[j]-free*v[k])*pow(v[b],-1,p)%p
                    Y=[(x+step*t)%p for x,t in zip(X,v)]
                    P=sum(y**4-x**4 for x,y in zip(X,Y))
                    pol=[unit(1)]
                    for z in [a[X[k]],a[X[b]]]+[bar(a[y]) for y in Y]:
                        pol.append(zero())
                        for e in range(len(pol)-1,0,-1):
                            pol[e]=add(pol[e],mul(pol[e-1],z))
                    for e in range(6):W[e]=add(W[e],rot(pol[e],P))
        for e in range(6):
            cent=bar(a[i]) if e%2 else unit(1)
            W[e]=add(scale(W[e],2*(p+2)),scale(cent,-18*p*p*[1,2*l,l*l][e//2]))
        return W
    sh=[];fs=[];Gs=[];M=[]
    for s in rows(p):
        u=grad(s,0);v=grad(s,1)
        d=[add(b,scale(a0,-1)) for a0,b in zip(u,v)]
        f=[delta]+[Q(tr(mul(x,one)),(e+1)*p*p*(p+2)*D**(e+1)) for e,x in enumerate(d)]
        fs.append(f)
        vec=lambda z:[t-z[0] for t in z[1:]]
        Gs.append(vec(d[0]))
        z=zero()
        for e in range(1,6):z=add(z,scale(d[e],D**(5-e)))
        sh.append(vec(z))
        V=-s*(s+1);U=1-V;h=[-1]*p
        for x in range(p):h[(1+(x**3-U*x)*pow(V,-1,p))%p]+=1
        M.append(h)
    def dot(x,y):return sum(t*u for t,u in zip(x,y))
    signs=[1 if pow(i,(p-1)//2,p)==1 else -1 for i in range(1,p)]
    def gram(x,y):return p*p*dot(x,y)-(p+1)*sum(x)*sum(y)-p*dot(x,signs)*dot(y,signs)
    for i,x in enumerate(Gs):
        for j,y in enumerate(Gs):
            guv=Q(dot(M[i],M[j])-4+2*(i==0)+2*(j==0),p)-Q(4,p*p)
            assert Q(gram(x,y),(p*p*(p+2))**2)==36*guv
            if j==0:assert delta+fs[i][1]==delta/2*((i==0)-Q(4,5)*guv/g)
    R=Q(sum(gram(x,y)**2 for x in sh for y in sh),(p*p*(p+2)*D**5)**4)
    S2=p/(delta**2*len(fs))
    vals=[S2*sum(sum(f[i:j])**2 for f in fs) for i,j in [(2,3),(3,4),(0,4),(2,7)]]
    def floor(v):return isqrt(10**16*v.numerator//v.denominator)
    print(p,*(floor(v) for v in vals),int(10**8*R),flush=True)
if __name__=='__main__':
    print("p scaled_Q2 scaled_Q3 scaled_b3 N R   (floors in 1e-8 units)")
    for p in list(map(int,sys.argv[1:])) or [7,19,31]:calc(p)
