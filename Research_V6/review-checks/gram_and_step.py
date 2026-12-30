"""Averaged Gram matrix and first explicit step at the quartic phases, from a separate derivative of the Weyl sums.
Checks at given primes p = 1 (mod 3): eigenvalues of the averaged Gram matrix (positive by Six-Characters, Theorem 1),
the mean gradient, the error left after the step of Theorem 3 against its cap (stated for p >= 1213), and the column
sums of update 6, Theorem 2.  Floating point.   usage: python3 -B gram_and_step.py 37 73 103 499 1213 1231  (minutes at the last two)"""
import sys
import numpy as np
from line_tests import classes
def amb(x):
    p=len(x);inv2=(p+1)//2
    k=np.arange(p);F=np.empty((p,p),complex)
    for a in range(p):
        g=np.conj(np.roll(x,-a))*x
        F[a]=np.fft.ifft(g)*p*np.exp(2j*np.pi*((a*inv2%p)*k%p)/p)
    return F
def grad(x,S,JT=None):
    """V_s(x) and dV/dx (holomorphic) for every class"""
    p=len(x);F=amb(x);i2=(p+1)//2;a=np.arange(p);A,B=np.meshgrid(a,a,indexing='ij')
    ph=np.exp(2j*np.pi*((A*i2%p)*B%p)/p);sh=np.conj(x)[(a[:,None]+a[None,:])%p]   # sh[a,y]=conj x_{y+a}
    V=np.empty(len(S));D=np.empty((len(S),p),complex)
    G=lambda c:F[np.ix_(c*a%p,c*a%p)]
    for k,s in enumerate(S):
        s=int(s);t=(-1-s)%p;si=pow(s,-1,p);ti=pow(t,-1,p)
        Fs,Ft=G(s),G(t);V[k]=(F*Fs*Ft).sum().real
        M=Fs*Ft+G(si)*G(t*si%p)+G(ti)*G(s*ti%p)
        D[k]=((np.fft.ifft(M*ph,axis=1)*p)*sh).sum(0)
    return V,D
def Fun(x,S):
    p=len(x);V,D=grad(x,S);n2=np.vdot(x,x).real;c=3*p/(p+2)
    f=V-c*n2**3; g=2*np.conj(D)-6*c*n2**2*x[None,:]     # real gradient as complex vector: dF = Re <g,z>
    return f,g
def jac(p,c):
    S=classes(p);j=np.arange(p);w=np.exp(-2j*np.pi*(c*np.array([pow(int(t),4,p) for t in j])%p)/p)/np.sqrt(p)
    f,g=Fun(w,S);g=g-(g@np.conj(w))[:,None]*w[None,:];return S,w,f,np.hstack([g.real,g.imag])
def reps_c(p):
    H={pow(k,4,p) for k in range(1,p)};H|={p-u for u in H};todo=set(range(1,p));R=[]
    while todo: a=min(todo);R.append(a);todo-={a*x%p for x in H}
    return R
for p in (map(int, sys.argv[1:]) if __name__ == '__main__' else ()):
    n=(p+5)//6;Cs=reps_c(p);Gs=[];st=[]
    for c in Cs:
        S,w,f,R=jac(p,c);Gs.append(R@R.T/36);st.append((w,f,R))
    G=sum(Gs)/len(Gs);d=len(Cs);e=np.linalg.eigvalsh(G)
    # Six-Characters: Theorem 1 (positive definite), (9): largest eigenvalue < 2.551, mean gradient > 29.9 for p >= 1213
    ge=36*np.ones(n)@G@np.ones(n)/n
    # Six-Characters, Theorem 3: one explicit step
    L=36*2.551*d;C={1:34.2,2:42.5,4:42.5}[d];tau=1/(L+2*C*1.637)
    k=int(np.argmax([np.linalg.norm(R.T@np.ones(n)) for _,_,R in st]));w,f,R=st[k]
    z=-tau*(R.T@f);x=w+z[:p]+1j*z[p:];x/=np.linalg.norm(x);frac=np.linalg.norm(Fun(x,S)[0])/np.linalg.norm(f)
    cap={1:.927,2:.954,4:.971}[d]
    # column sums of the squared averaged Gram matrix (update 6, Theorem 2)
    off=(G**2).sum(0)-np.diag(G)**2;iso=[i for i,s in enumerate(S) if (int(s)**2+int(s)+1)%p==0][0];rep=0
    rest=np.delete(off,iso)
    msg=f'p={p} d={d}: avg G eig [{e[0]:.4f},{e[-1]:.4f}] grad {ge:.2f} ThmB+ frac {frac:.4f} (cap {cap}); col sums noniso {rest.min():.4f}..{rest.max():.4f} iso {off[iso]:.4f}; Grep {G[rep,rep]:.6f} vs {1-3/p-4/p**2:.6f}; Giso {G[iso,iso]:.6f} vs {(2*p-6-4/p)/p:.6f}'
    print(msg,flush=True)
