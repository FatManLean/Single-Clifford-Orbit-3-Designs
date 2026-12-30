"""Independent diagnostics. No floating-point test is used by check.py."""
import json, tempfile, sys
import numpy as np
from check import HERE,build,gradient,reps,DY,require
sys.path.insert(0,str(HERE.parents[1]/'checks'))
from gram_and_step import Fun
from line_tests import classes
def main(grad,p):
    data=json.loads((HERE/'data'/('%d.json'%p)).read_text())
    S=classes(p)
    require(reps(p)==S.tolist(),'class ordering')
    # Evaluate away from the even locus, on a combination of all six odd columns.
    z=np.array(data['Z'],dtype=object);x=np.array(data['y'],dtype=object)
    x=x+z@np.array([1,-1,1,-1,1,1],dtype=object)
    full=gradient(p,S,x,grad)
    j=np.array(full,float)/float((p+2)*DY**5)
    xc=np.array(x,dtype=float)/DY
    f,g=Fun(xc[:p]+1j*xc[p:],S)
    er1=np.max(abs(j@xc/6-f))
    er2=np.max(abs(j-np.c_[g.real,g.imag]))
    require(max(er1,er2)<1e-8,'Weyl comparison')
    print('%3d max absolute errors  F %.3e  J %.3e'%(p,er1,er2),flush=True)
    if p==19:
        # All six differentiated slots, pure Python Gaussian integers, no conjugation shortcut.
        X=[(x[i],x[i+p]) for i in range(p)]
        for row,s in enumerate(reps(p)):
            t=p-1-s;U=1+s+s*s;d=[0]*(2*p)
            for i in range(p):
                for k in range(p):
                    for a in range(p):
                        j=(-(i+t*k+a*U)*pow(s,-1,p))%p
                        indices=[i,j,k,(i+a)%p,(j+a*s)%p,(k+a*t)%p]
                        for h,index in enumerate(indices):
                            r,b=1,0
                            for w,label in enumerate(indices):
                                if h==w:continue
                                v,c=X[label]
                                if w>=3:c=-c
                                r,b=r*v-b*c,r*c+b*v
                            d[index]+=r;d[index+p]+=b if h>=3 else -b
            val=(p+2)*p*np.array(d,object)-18*p*(x@x)**2*x
            require((val==full[row]).all(),'independent integer gradient')
        print(' 19 six marked slots, every class and real coordinate exact PASS',flush=True)
if __name__=='__main__':
    with tempfile.TemporaryDirectory() as tmp:
        grad=build(tmp)
        for p in sorted(int(f.stem) for f in (HERE/'data').glob('*.json')):main(grad,p)
