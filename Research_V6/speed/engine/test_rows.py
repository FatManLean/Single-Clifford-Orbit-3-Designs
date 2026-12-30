"""Compare selected rows in the target dimension with the stock two-sign code."""
import sys,json,subprocess
from pathlib import Path
import numpy as np
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'original'))
from exactV import moduli,run_mod,build
from representatives import reps
def main(cert,exe):
    p=cert["p"];X=cert['X'];allrows=reps(p)
    pos=sorted({v%p for v in cert['active']})
    iso=next(v for v in allrows if (v*v+v+1)%p==0)
    S=list(dict.fromkeys([allrows[0],iso,*[allrows[i] for i in [1,4,18,37,137,221,340,400,541]]]))
    q,w,I,r,L=moduli(p,1)[0]
    build()
    def go(sign):return run_mod(p,q,w,sign,r,L,S,pos,X)
    P=go(I);M=go(q-I)
    assert P[:len(S)]==M[:len(S)]
    fields=[p,q,w,I,r,L,len(S),*S,len(pos),*pos,*[k for v in X for k in v]]
    a=subprocess.run([str(exe)],input=(' '.join(map(str,fields))+'\n').encode(),capture_output=True,check=True)
    z=np.frombuffer(a.stdout,dtype=np.uint64)
    expected=np.array(P+M[len(S):],dtype=np.uint64)
    if not np.array_equal(z,expected):
        bad=np.flatnonzero(z!=expected); print('differences',len(bad),bad[:10],z[bad[:10]],expected[bad[:10]]);raise ArithmeticError
    print('Exact match',p,len(S),'rows incl. repeated and isotropic,',len(pos),'positions,',len(z),'residues.')
if __name__=='__main__':main(json.load(open(sys.argv[1])),Path(sys.argv[2]).resolve())
