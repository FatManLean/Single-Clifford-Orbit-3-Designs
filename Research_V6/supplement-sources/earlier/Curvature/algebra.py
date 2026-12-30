from counts import *
from fractions import Fraction as Q
from math import isqrt
S=10**60
N0=75
# Anchor at the largest complex coordinate in class 6.
IND=[i for i in range(14) if i not in [6,13]]
W=np.eye(14,dtype=int)[:,IND].astype(object)
V=masks(6).astype(object)
D=V.T@V
def dot(x):return (x*x).sum()
def data(x):
    # Evaluate the restricted gradient and Hessian of half squared loss.
    # A positive integer factor 75 is used throughout for the raw sextics.
    n=x@D@x; q=W.T@D@x;g=W.T@D@W
    L,J,H=linejets(x,W)
    L-=219*n**3
    J-=219*6*n**2*q
    H-=219*(6*n*n*g+24*n*np.outer(q,q))
    e=dot(L);B=J.T@L
    grad=n*B-6*e*q
    Hphi=n*n*(J.T@J+(H*L[:,None,None]).sum(0))-12*n*(np.outer(q,B)+np.outer(B,q))+e*(84*np.outer(q,q)-6*n*g)
    need((Hphi==Hphi.T).all(),'symmetry')
    # true restricted derivatives at x/S
    return n,L,J,H,e,grad*S,75**2*n**7,Hphi*S*S,75**2*n**8
