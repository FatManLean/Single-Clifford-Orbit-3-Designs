"""SPDX-License-Identifier: Apache-2.0. Exact spot tests of algebraic identities using modular integers."""
import numpy as np
from column import rows
def check(p):
    x=np.arange(p);i,j,k=np.indices((p,p,p)).reshape(3,-1)
    def sch(s):
        u=1+s+s*s
        t=-1-s
        v=np.array([1,s,t])
        if u%p==0:return None
        return (np.eye(3,dtype=np.int64)-np.outer(v,v)*pow(u,-1,p))%p
    keys=set()
    for s,_ in rows(p):
        v=np.array([1,s,-1-s])
        V=-s*(1+s);U=1-V
        h=i;b=j;a=k
        A=(h[:,None]+b[:,None]*(np.roll(v,-1)-np.roll(v,1))-((a*((p+1)//2))%p)[:,None]*v)%p
        B=(A+a[:,None]*v)%p
        P=(B**4-A**4).sum(1)%p
        assert np.all(P==3*h*V*a*(a-6*b)*(a+6*b)%p)
        assert np.all(((A-B).sum(1))%p==0)
        assert ((a*(a-6*b)*(a+6*b))%p==0).sum()==p*(3*p-2)
        for z in range(3):
            assert np.all((((A+np.roll(B,z,axis=1))@np.roll(v,-z))%p)==0)
            diff=(np.roll(B,z,axis=1)-A)%p
            vv=np.roll(v,-z)
            assert np.all((diff*vv[0]-diff[:,0,None]*vv)%p==0)
        if U%p:
            R=(-4*s*(s+1)*pow(U,-3,p))%p
            d=(A[:,1]-A[:,0])%p;y=(A[:,2]-A[:,0])%p
            poly=R*(d+s*y)*(y-(s+1)*d)*((s+1)*y-s*d)%p
            assert np.all(P==((2*A[:,0]+A[:,1]+y)*poly)%p)
            assert np.all((A@sch(s).T-B)%p==0)
        for z in range(3):
            al=-int(v[(z+1)%3])*pow(int(v[z]),-1,p)%p
            mask=al*(1-al)%p
            if z==0:previous=set()
            assert mask not in keys
            previous.add(mask)
            f=((al*i+(1-al)*j)%p)
            left=(al*(4*i**3+al**2*i)+(1-al)*(4*j**3+(1-al)**2*j))%p
            right=(4*f**3+f+mask*(4*(i-j)**2-1)*(3*f+(1-2*al)*(i-j)))%p
            assert np.array_equal(left,right)
        keys.update(previous)
    print(p,'identities PASS')
if __name__=='__main__':
    for p in [7,19,31,43]:check(p)
