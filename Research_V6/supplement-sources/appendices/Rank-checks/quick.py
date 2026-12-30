from itertools import permutations
from math import comb,isqrt
def check(p):
 a=(p-1)//12
 w={}
 for s in range(1,p-1):
  v=-s*(1+s)%p;T=(1-v)**3*pow(v,-2,p)%p;theta=pow(v,-4*a,p)
  assert T not in w or w[T][1]==theta
  w[T]=(w.get(T,(0,))[0]+1,theta)
 assert len(w)==2*a+1
 m=[sum(j * pow(T,k,p) * h for T,(j,h) in w.items())%p for k in range(2*a+1)]
 b=[sum(j * pow(T,k,p) * h*h for T,(j,h) in w.items())%p for k in range(2*a+1)]
 assert b[:-1]==[0]*(2*a) and b[-1]!=0
 assert m==[-pow(27,k,p)*comb(8*a-2*k,4*a-k)%p for k in range(2*a+1)]
 assert all((4*(k+pow(2,-1,p)-4*a)*m[k+1]-27*(k-4*a)*m[k])%p==0 for k in range(2*a))
 for i in range(2*a+1):
  for j in range(i,2*a+1):
   assert m[j]
  break
for p in range(73,1000,24):
 if all(p%i for i in range(2,isqrt(p)+1)):check(p);print('ok',p)
