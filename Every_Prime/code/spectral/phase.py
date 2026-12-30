"""Compare the phase multipliers with a separate Weyl derivative and the average."""
import paths
from gram_and_step import reps_c,jac
from edge import data
from scipy.linalg import eigvalsh
import numpy as np
for p in (37,73,97,109,193,229):
    x,E,log,_,_,_,_=data(p);m=p-1;cs=reps_c(p);d=len(cs)
    gamma=m*np.fft.ifft(np.exp(2j*np.pi*(E*pow(6,-1,p)%p)/p))
    A=gamma**3/p;A[0]=0
    S,w,f,j=jac(p,1)
    B=[];D=[];b=[]
    for s in map(int,S):
        u=1+s+s*s;v=-s*(s+1)
        M=np.bincount((1+(x**3-u*x)*pow(v,-1,p))%p,minlength=p)
        b.append(2-p*(3-M[0]));D.append(M[1:]-M[1:].mean())
        B.append(np.fft.fft(A*np.fft.fft(M[E]))/m+b[-1]/m)
    B=np.array(B);D=np.array(D);avg=(D@D.T+np.outer(b,b)/(p*m))/p
    assert np.max(abs(avg-(B@B.conj().T).real/p**2))<1e-10
    mats=[];err=[];Js=[]
    for c in cs:
        a=log[(2*pow(3*c,-1,p))%p]
        V=np.array([np.exp(2j*np.pi*k*((np.arange(m)-a)%d)/d) for k in range(d)]).sum(axis=0)
        G=((B*V)@B.conj().T).real/p**2
        J=jac(p,c)[3];err.append(np.max(abs(G-J@J.T/36)))
        mats.append(G);Js.append(J)
    assert max(err)<1e-9
    vals=[eigvalsh(g,avg)[0] for g in mats]
    i=np.argmax([g.sum() for g in mats]);J=Js[i];Ld=36*2.551*d
    h=-J.T@f/Ld
    print('p,d,max_error,p*rho_best,scaled_norm,linear_fraction',p,d,'%.2g'%max(err),'%.5f'%(p*max(vals)),'%.6f'%(p**.5*np.linalg.norm(h)),'%.6f'%(np.linalg.norm(f+J@h)/np.linalg.norm(f)),flush=True)
