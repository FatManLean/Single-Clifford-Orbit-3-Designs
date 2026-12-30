"""Exact verification of the adaptive Newton trajectory at p=577.
Dyadic centers are only comparison points. All estimates use integers
or fractions. See the paper for the transfer to exact Newton iterates.
"""
from failure import (HERE,p,D,n,h,weights,read,full_rows,initial,norm2,require,json,isqrt)
from arithmetic import W as scale,approximate_inverse,dot
from fractions import Fraction as Q

H=180000
bounds=list(map(Q,['0.022','0.0014','0.000005','1e-10','1e-12']))
radii=list(map(Q,['1.25e-16','2.2e-12','2.5e-9','1.6e-8','4e-8']))
def inputs():
    centers=[initial()]+json.loads((HERE/'steps.json').read_text())
    require(len(centers)==5,'five points')
    for X in centers:
        require(len(X)==2*h and all(type(v) is int for v in X),'type')
        require(9999**2*D**2 < 10**8*norm2(X) < 10001**2*D**2,'norm')
    return centers

def validate(k,X,raw,nextX=None):
    rows=read(raw)
    N=norm2(X)
    # G/U represents DF(X/D) in full coordinates with repeated slots compressed.
    U=4*(p+2)*D**5
    G=[[p*((4//m)*j-72*t*N*N) for j,m,t in zip(r[1:],weights,X,strict=True)] for r in rows]
    V=(p+2)*D**6
    F=[p*(r[0]+3*D**6-3*N**3) for r in rows]
    WG=[[m*v for m,v in zip(weights,r)] for r in G]
    gram=[[dot(r,u) for u in WG] for r in G]
    C=approximate_inverse([[v*10**30//(U*U) for v in r] for r in gram],10**6)
    require(sum(dot(r,r) for r in C)<4*scale**2,'inverse Frobenius norm')
    error=sum((dot(r,t)-(i==j)*scale*U*U)**2
              for i,r in enumerate(C) for j,t in enumerate(gram))
    require(10000*error<(scale*U*U)**2,'Gram inverse defect')
    # v/T = -J^T C F, in the row space. Its equation residual
    # is tiny, so ||v/T-h|| <= 2e-23 for the true min-norm step at this center.
    CF=[dot(row,F) for row in C]
    v=[-dot(row,CF) for row in zip(*G)]
    T=U*scale*V
    err=sum((V*dot(row,v)+T*U*f)**2 for row,f in zip(WG,F))
    require(err*10**46<(T*U*V)**2,'direction residual')
    b=bounds[k]
    require(norm2(v)<T*T*(b-Q('2e-23'))**2,'step norm')
    if nextX is not None:
        # T is divisible by D. A is proportional to the unnormalized next point.
        A=[x*(T//D)+u for x,u in zip(X,v)]
        length=isqrt(norm2(A))
        require(100*length>96*T,'normalization')
        diff=norm2([a*D-x*length for a,x in zip(A,nextX)])
        require(diff*10**30 < (length*D)**2*49**2,'next center')
    print('PASS',k,'Gram inverse and minimum-norm step bound',b,flush=True)

def propagation():
    require(30**2*(p+3)**2*n*Q('1.01')**8 < H**2,'Hessian bound')
    require(2*p*(Q(1,2*D)+Q('1e-25'))**2 < radii[0]**2,'initial error')
    for k,(b,e) in enumerate(zip(bounds,radii)):
        require(Q('.70')-H*e>Q('.6'),'rank transfer')
        L=2+4*H*(b+e)
        require(b+(L+1)*e<Q('.03'),'exact step')
        if k+1<len(bounds):
            require(L*e/Q('.95')+Q('5e-14')<radii[k+1],'propagation')
        else:
            require(b+(L+1)*e<Q('1.3e-7'),'tail entry')
    # Test the dimension-uniform sufficient criterion at iterate two.
    c=inputs()
    e=radii[2]
    b=bounds[2]
    dt=norm2([a-b for a,b in zip(c[0],c[2])])
    require(p*dt<Q('.52')**2*D**2 and p*(radii[0]+e)**2<Q('.01')**2,'near quartic')
    upper=b+(3+4*H*(b+e))*e
    lower=Q('.7')-H*e
    require(224*p*upper<lower and 400*p*upper**2<1,'two-step condition')
    print('PASS 577: two-step sufficient condition')
    beta=Q('1.3e-7')
    require(H*beta/(2*(Q('.6')-2*H*beta))<Q(1,4),'tail ratio')
    centers=inputs()
    delta=norm2([a-b for a,b in zip(centers[0],centers[-1])])
    error=radii[0]+radii[-1]+4*beta
    require(D**2*(Q('.02152')+error)**2<delta<D**2*(Q('.021522')-error)**2,'distance')
    print('PASS adaptive convergence at 577 and distance strictly between 0.021520 and 0.021522')

def main():
    points=inputs()
    for k,x in enumerate(points):
        validate(k,x,full_rows(x),points[k+1] if k<4 else None)
    propagation()
if __name__=='__main__':main()
