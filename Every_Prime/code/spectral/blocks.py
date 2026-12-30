from collections import Counter
def step(s,typ):
 n,b,u,z,w=s
 def sh(c,d):return Counter({((k+d)%6,l):v for (k,l),v in c.items()})
 if typ=='s':w=sh(w,3);b=n-b
 if typ=='g':z=sh(z,2)+sh(z,-2);w=w+sh(w,3);n*=2;u*=2;b=n//2
 D=b+u
 for t in [1,5]:
  def f(c,j):return sum(v for (k,l),v in c.items() if k==j)
  a=f(z,(t+3)%6);c=f(w,(-t)%6)
  assert a<n and D>0, (n,D,a,c)
  def mod(d,k,e):
   m=Counter()
   for (j,l),v in d.items():
    L=l+(1 if j==k else -1 if j==(k+3)%6 else 0)
    if L:m[j,L]=v
   m[k,1]=e-f(d,k)
   assert m[k,1]>=0
   return +m
  z=mod(z,t,D-c);w=mod(w,(3-t)%6,D-a)
  n+=D-a-c
  assert sum(l*v for (_,l),v in z.items())==sum(l*v for (_,l),v in w.items())==n
 return n,b,u,sh(z,3),sh(w,3)
def mk(t,i):
 def pack(A):return Counter((a%6,1) for a in A)
 if t=='s':return 1,1,0,pack([i]),pack([3-i])
 if t=='g':return 2,1,0,pack([i-2,i+2]),pack([-i,3-i])
def pr(t,y):
 n,b,u,z,w=y
 def fmt(c):return ' '.join(str(j)+(':'+str(l) if l>1 else '') for (j,l) in sorted(c.elements()))
 print(t,n,'at zero',fmt(z),'at infinity',fmt(w))
Z=Counter({(2,1):1,(4,1):1});W=Counter({(1,1):1,(5,1):1})
start=2,0,1,Z,W
pr('F',start)
for i in range(6):
 for t in 'sg':
  if (t,i) in [('g',0),('s',2),('s',4)]:continue
  pr(t+str(i),step(mk(t,i),'i'))
pr('sF',step((2,2,0,Z,Counter({(4,1):1,(2,1):1})),'i'))
pr('gF',step((4,3,0,Counter({(0,1):2,(2,1):1,(4,1):1}),Z+W),'i'))
def check(y):
 n,b,u,z,w=y
 def num(c,j):return sum(v for (k,l),v in c.items() if k in j)
 A,Q,T,R=num(z,[2,4]),num(z,[1,5]),num(z,[3]),num(z,[0])
 B,V=num(w,[2,4]),num(w,[1,5])
 assert n>=2*(b+u)>=A+B and V>=B and V+B+R<=n
 assert max(2*B+T,2*T+B,2*Q)<=n and A>2*R
 assert num(w,[0,3])==0
ys=[start]
for i in range(10):
 for y in ys:check(y)
 print('depth',i,'states',len(ys),'max rank',max(y[0] for y in ys))
 if i!=9:ys=[step(y,t) for y in ys for t in 'sg']
