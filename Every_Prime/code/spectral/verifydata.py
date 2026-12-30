"""Independent audit of coverage and basic fit inputs via SymPy and statistics."""
from sympy import primerange
from statistics import mean
from decimal import Decimal
primes=[p for p in primerange(103,5780) if p%24 in (7,19)]
r=[]
import paths
for file in ('scan.log',paths.CHECKS/'explicit_state.log'):
    for line in open(file):
        w=line.split()
        if len(w)<10:continue
        assert w[-4]=='N' and '0.8' in w
        r.append((int(w[0]),Decimal(w[-3])))
assert [p for p,z in r]==primes
print('all primes accounted for',len(r))
v=[x for p,x in r if p>=5011]
print(len(v),min(v),max(v),mean(v))
x=[z*z for p,z in r]
m=mean(x[:-40])
print('held-out mean-only RMSE',mean((z-m)**2 for z in x[-40:]).sqrt())
