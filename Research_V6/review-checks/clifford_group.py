"""Brute force over the whole one-qudit Clifford group, using none of the theory of this repository.
A unit vector z gives a 3-design orbit exactly when the average of |<z|U|z>|^6 over the group is 6/(p(p+1)(p+2)).
Prints that average divided by the target, which must be 1.  Two kinds of control must not give 1."""
import os
import numpy as np, json, sys
def phi3(z):
    p=len(z);w=np.exp(2j*np.pi/p);inv2=(p+1)//2;j=np.arange(p)
    # Bruhat: U = D * (dil a, chirp b)  or D * chirp c * dil a * Fourier * chirp b;  displacements via full correlation
    FT=np.exp(2j*np.pi*np.outer(j,j)/p)/np.sqrt(p)
    tot=0.;N=0
    ch=[w**((c*inv2*j*j)%p) for c in range(p)]
    def disp(y):   # sum over all p^2 displacements |<z|D y>|^6
        M=np.stack([np.conj(np.roll(z,-a))*y for a in range(p)]);A=np.abs(np.fft.fft(M,axis=1))**2;return (A**3).sum()
    for a in range(1,p):
        for b in range(p):
            y=ch[b]*z; d=np.empty(p,complex); d[a*j%p]=y; tot+=disp(d);N+=1
            f=FT@y; g=np.empty(p,complex); g[a*j%p]=f
            for c in range(p): tot+=disp(ch[c]*g);N+=1
    assert N==p*(p*p-1); return tot/(N*p*p)*(p*(p+1)*(p+2)/6)
R=np.random.default_rng(1)
z=np.zeros(7,complex);z[0]=1;print('stabilizer p=7 (control, must not be 1):',phi3(z))
def cubic(p,c=1):
    r=np.roots([p-1,-6*(p-1),18*p,-p*p*(p-4)]);q=[t.real for t in r if abs(t.imag)<1e-9 and t.real>0];assert len(q)==1;q=q[0]
    j=np.arange(p);z=np.exp(-2j*np.pi*(c*j**3%p)/p);z[0]+=1j*np.sqrt(q);return z/np.linalg.norm(z)
for p in (5,11,17,23): print('cubic p=%d'%p,phi3(cubic(p)))
for p in (7,13): print('cubic p=%d single coset (control)'%p,phi3(cubic(p)))
W={r['p']:r for r in json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'witnesses.json')))}
for p in (5,7,11,13,19,31):
    r=W[p];z=np.zeros(p,complex);z[r['support']]=[t/1e34 for t in r['center']];print('witness p=%d'%p,abs(np.linalg.norm(z)-1),phi3(z))
z=np.zeros(7,complex);z[:2]=[2**.5,1];print('two-coordinate p=7',phi3(z/3**.5))
