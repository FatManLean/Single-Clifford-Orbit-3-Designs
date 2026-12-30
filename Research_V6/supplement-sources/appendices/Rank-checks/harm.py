import itertools
from collections import Counter, defaultdict
from math import isqrt
def test(p):
  reps={}
  for s in range(1,p-1):
    U=(1+s+s*s)%p
    V=-s*(1+s)%p
    T=U**3*pow(V,-2,p)%p
    reps[T]=(1,s,p-1-s)
  r=(p-1)//6
  assert len(reps)==r+1
  for T,v in reps.items():
    w=[v[(i+1)%3]-v[(i+2)%3] for i in range(3)]
    # enumerate centered triples, recording coefficients before sum over additive phases
    top=defaultdict(Counter)
    for a,b,h in itertools.product(range(p),repeat=3):
      A=[(h+b*w[i]-a*v[i])%p for i in range(3)]
      m=A.count(0)
      if m<2:continue
      B=[(h+b*w[i]+a*v[i])%p for i in range(3)]
      d=m-B.count(0)
      if d<2:continue
      assert d==(2 if T else 3)
      q3=(sum(x**3 for x in B)-sum(x**3 for x in A))%p
      q4=(sum(x**4 for x in B)-sum(x**4 for x in A))%p
      for t in A:top[t][(q3,q4)]+=1
    if T:
      inv=pow(T,-1,p)
      count=Counter()
      for t in range(1,p):
        xt=(-3*t**3*inv%p,-4*t**4*inv%p)
        assert top[t]=={xt:3}
        count[xt]+=6
      assert top[0]==count
    else:
      assert len(top)==1 and top[0]==Counter((3*x**3%p,0) for x in range(1,p) for i in range(3))
  print(p,'OK',flush=True)
for p in [7,13,19,31,37,43,61,73,97]:test(p)
