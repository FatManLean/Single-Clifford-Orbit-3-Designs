"""SPDX-License-Identifier: Apache-2.0. Floating-point checks of the explicit character expansions.
Direct line enumeration against independent Weyl sums. Small primes only.
"""
import numpy as np
from column import rows
norm=np.linalg.norm
def run(p,c):
    j=np.arange(p); mult=j[1:]; roots=np.exp(2j*np.pi*j/p)
    phase=lambda a:roots[a%p]
    wave=phase(j[:,None]*mult)
    w=phase(-c*j**4)/np.sqrt(p)
    S=[s for s,_ in rows(p)]
    n=len(S); delta=4*(p-1)/p/(p+2); g=1-3/p-4/p**2
    m=p-1; k=np.zeros(p,complex); b=np.zeros((n,p),complex)
    for x in mult:
        for y in mult:
            k[x*y*mult%p]+=phase((x+y+mult)*pow(6,-1,p))/p
    k[1:]+=1/(p*m)
    M=[]
    for i,s in enumerate(S):
        v=-s*(1+s)%p;u=(1-v)%p
        counts=np.bincount((1+(j**3-u*j)*pow(v,-1,p))%p,minlength=p)
        M.append(counts)
        b[i,:]=(2-p*(s==1))/m+k[np.outer(j,mult)%p]@counts[1:]
    freq=2*mult**4*pow(3*c,-1,p)%p
    z=-delta*m/(12*p)*k[2*freq%p].conj()-.8*delta/(12*g*p)*b[0,freq].conj()
    h=w*(wave@z)
    al=wave@z
    D=np.zeros((6,n,m),complex);F=np.zeros((7,n))
    a,i,l=np.indices((p,p,p)).reshape(3,-1)
    for r,s in enumerate(S):
        t=p-1-s;u=(1+s+s*s)%p
        j3=(-(i+s*l+a*u)*pow(t,-1,p))%p
        A=np.array([i,l,j3]);B=(A+np.array([1,s,t])[:,None]*a)%p
        weight=phase(c*((B**4-A**4).sum(0)%p))/p**2
        values=np.vstack((al[A],al[B].conj()))
        def coef(skip):
            q=np.zeros((7,len(i)),complex);q[0]=1
            for idx in range(6):
                if idx!=skip:q[1:]+=q[:-1]*values[idx]
            return q
        F[:,r]=(coef(-1)@weight).real
        for idx in range(3):
            tmp=coef(idx)[:6]*weight
            grouped=np.array([np.bincount(A[idx],x.real,minlength=p)+1j*np.bincount(A[idx],x.imag,minlength=p) for x in tmp])
            D[:,r]+=2*grouped@wave
    l2=norm(h)**2
    F[::2]-=3*p/(p+2)*np.array([1,3*l2,3*l2**2,l2**3])[:,None]
    D[1::2]-=18*p/(p+2)*np.array([1,2*l2,l2**2])[:,None,None]*z.conj()
    J=np.concatenate((D.real,-D.imag),axis=2)
    G=J[0]@J[0].T/36
    R=np.array(M)-1; r0=R[:,0];b0=2-p*(3-np.array(M)[:,0])
    G2=(R@R.T-p/m*np.outer(r0,r0)+np.outer(b0,b0)/(p*m))/p
    assert np.max(abs(G-G2))<1e-9
    assert np.max(abs(D[0]-6/p*b[:,freq]))<1e-9
    assert np.max(abs(F[0]-delta))<1e-10
    assert norm(F[0]+F[1]-delta/2*(np.eye(n)[0]-.8*G[:,0]/g))<1e-10
    # Independent Fourier evaluation at the corrected state and an arbitrary horizontal tangent.
    def weyl(x):
        y=np.stack([np.roll(x,int(a)) for a in j])
        amb=p*np.fft.ifft(y*x.conj(),axis=1)*phase(-np.outer(j,j)*pow(2,-1,p))
        def dil(t):return amb[np.ix_(t*j%p,t*j%p)]
        return np.array([(amb*dil(s)*dil(-1-s)).sum().real for s in S])-3*p/(p+2)*norm(x)**6
    rng=np.random.default_rng(47)
    d=rng.normal(size=2*m);d/=norm(d)
    v=w*(wave@(d[:m]+1j*d[m:]))
    y=w+h
    def slope(t):return (weyl(y+t*v)-weyl(y-t*v))/(2*t)
    err=norm((64*slope(.01)-20*slope(.02)+slope(.04))/45-J.sum(0)@d)
    assert norm(F.sum(0)-weyl(y))<1e-9 and err<1e-8
    change=J[1:].sum(0)
    R4=norm(change@change.T)**2
    assert abs(R4-sum(x**4 for x in np.linalg.svd(change,compute_uv=False)))<1e-7
    factor=np.sqrt(p)/norm(F[0])
    print(p,c,*('%.9g'%x for x in (factor*norm(F[2]),factor*norm(F[3]),factor*norm(F[:4].sum(0)),np.linalg.svd(J[:3].sum(0),compute_uv=False)[-1],R4,err)),flush=True)
if __name__=='__main__':
    print('p phase scaled_Q2 scaled_Q3 signed_through_3 sigma_truncated R derivative_error')
    for p in [7,19,31,43,67]:
        for c in (1,3):run(p,c)
