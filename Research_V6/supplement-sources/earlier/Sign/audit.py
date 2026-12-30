"""Extra numerical cross-check of all labels and two derivative directions.
Run separately, after or instead of check.py. Uses the integer verifier, too.
"""
from check import *
from itertools import permutations
def compare(J,L):
    p=1213
    residues=[pow(i,4,p) for i in range(p)]
    classes=sorted(set(residues))
    ids=[classes.index(t) for t in residues]
    h=len(classes)
    def lift(x):return (x[:h]+1j*x[h:])[ids]
    y=lift(np.array(json.loads((HERE/'center.json').read_text()))/D)
    N=np.vdot(y,y).real
    i=np.arange(p); a=i[:,None]; b=i[None,:]
    plus=(b+((p+1)//2)*a)%p
    minus=(b-((p+1)//2)*a)%p
    def pair(x,z):
        return p*np.fft.ifft(x[minus]*z[plus].conj(),axis=1)
    def scale(f,t):
        return f[t*a%p,t*b%p]
    keys=[];seen=set()
    for s in range(1,p-1):
        if s in seen:continue
        keys.append(s)
        seen.update(y1*pow(x1,-1,p)%p for x1,y1,z1 in permutations((1,s,-1-s)))
    require(len(keys)==203,'row count')
    mult=np.sqrt(np.bincount(ids))
    f=pair(y,y)
    err=0.;der=0.
    for seed in (1213,1214):
        v=np.random.default_rng(seed).normal(size=2*h)
        v/=np.linalg.norm(v)
        z=lift(v/np.tile(mult,2))
        df=pair(y,z)+pair(z,y)
        q=[];dq=[]
        for s in keys:
            t=p-1-s
            l,r=scale(f,s),scale(f,t)
            q.append((f*l*r).sum()-3*p/(p+2)*N**3)
            dq.append((df*l*r+f*scale(df,s)*r+f*l*scale(df,t)).sum()-18*p/(p+2)*N**2*np.vdot(y,z).real)
        err=max(err,np.max(abs((L/1e15).astype(float)-q)))
        der=max(der,np.max(abs((J/1e15).astype(float)@v-dq)))
    require(err<1e-10 and der<1e-10,'numerical audit')
    print('Full label check. Maximum differences over 203 values and 406 derivative entries:',err,der)
if __name__=='__main__':
    with tempfile.TemporaryDirectory() as work:
        exe=Path(work)/'integer'
        subprocess.run(['g++','-std=c++20','-O3','-fsanitize=undefined','-fno-sanitize-recover=all',str(HERE/'count.cpp'),'-o',str(exe)],check=True)
        compare(*verify(exe))
