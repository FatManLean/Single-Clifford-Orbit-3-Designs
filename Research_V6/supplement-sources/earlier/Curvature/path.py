"""Path from the positive stationary point to a regular zero at 73."""
from proof import *
from math import comb
UNIT=10**12
# Class order in the 6-fold dilation sector.
ix=[0]+list(range(1,7))*2
expand=ix+[j+7 for j in ix]
weights=arr(([1]+[6]*12)*2)
scale=arr([4,1,1,1,1,1]*2)
def axis():
    d=read('direction')
    need(d[0]==d[13]==0 and all(d[i+6]==-d[i] for i in list(range(1,7))+list(range(14,20))),'anti-invariance')
    need(0<(d*weights)@d and (d*weights)@d*10**4<101**2*UNIT**2,'axis norm')
    return d
def sample(x,t,d):
    z=x[expand]+t*(S//UNIT)*d
    W1=(W*scale)[expand,:]
    C,T=tensor(12)
    y,dy=cubic(T,z,W1)
    n=(weights*z)@z
    L=0;J=0
    for i in range(2):
        v=C@y[i]
        L+=75*p*(v@y[i])
        J+=150*p*(v@dy[i])
    L-=219*n**3
    J-=6*219*n*n*((weights*z)@W1)
    return L,J
def path_jets(x,d,d0):
    n,L,J,H,*_=d0
    vals,jets=map(list,zip(*(sample(x,t,d) for t in range(4))))
    need((vals[0]==L).all() and (jets[0]==J*scale).all(),'independent line evaluation')
    # Even interpolation at q=0,1,2,3. Recover the first two
    # s=q^2 coefficients and the mixed derivative.
    # coeff1 = (-490,540,-54,4)/360, coeff2=(56,-78,24,-2)/144
    # We solve explicitly using divided differences here.
    a,b,c=(vals[i]-L for i in (1,2,3))
    second=(b-4*a)//12
    third=(c-9*a-72*second)//360
    second-=5*third
    first=a-second-third
    j1=(16*jets[1]-15*jets[0]-jets[2])//12
    j2=jets[1]-jets[0]-j1
    for i in range(4):
        s=i*i
        need((vals[i]==L+s*(first+s*(second+s*third))).all(),'value interpolation')
        need((jets[i]==jets[0]+s*(j1+s*j2)).all(),'jet interpolation')
    # Common value, derivative and Hessian denominator.
    den=75*S**6
    Z=np.column_stack([jets[0]*(S//4),first])
    T=np.empty((13,13,13),dtype=object)
    T[:,:12,:12]=H*scale[None,:,None]*scale[None,None,:]*(S//4)**2
    T[:,12,:12]=T[:,:12,12]=j1*(S//4)
    T[:,12,12]=2*second
    return L,Z,T,den
def continuation():
    x=read('center');d=axis()
    L,Z,T,den=path_jets(x,d,data(x))
    B=np.rint(UNIT*np.linalg.inv((Z/den).astype(float))).astype(np.int64).astype(object)
    I=np.eye(13,dtype=int).astype(object)
    pd(9*UNIT**2*I-B.T@B)
    E0=UNIT*den
    need(10**16*dot(E0*I-B@Z)<E0**2,'preconditioner')
    v=-B@L
    need(10**14*dot(v)<341**2*E0**2 and 10**7*v[-1]>102*E0 and 10**7*v[-1]<103*E0,'drive')
    need(dot(T)<201**2*den**2,'second derivatives')
    rad=Q(4,10**5)
    tail=sum(comb(6,i)*comb(6-i,2*j)*(i+j)*(i+j-1)*rad**(i+j-2)
          for i in range(7) for j in range(4) if i+2*j<=6 and i+j>=3)*300*Q(101,100)**6
    need(tail<30,'tail')
    eta=Q(1,10**7);H=240
    err=eta*rad+3*H*rad**2/2
    need(eta+3*H*rad<Q(3,100) and err<Q(6,10**7),'uniform contraction')
    need(Q(35,10**6)+err<rad and Q(1,10**5)>err and Q(104,10**7)+err<Q(11,10**6),'positive branch and radius')
    print('Path certified. Tail bound < 30, contraction < 0.03, correction < 0.0000006 times t.',flush=True)
if __name__=='__main__':continuation()
