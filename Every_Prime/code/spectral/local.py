"""Check the local inputs exactly and compare to supplied floating records."""
from fractions import Fraction as F
assert F('.520')*F('1.637')<F('.852')
assert F('.90')*F('1.637')<F('1.474')
assert F('.175')**4<5023*F('.021')**4
assert 95*F('.175')<17 and 17*F('.175')-95*F('.175')**2/2>F('1.474')
assert 95*F('.01')<F('1.029')
assert F('1.029')*F('.01')-95*F('.01')**2/2>F('.852')/20000000+F('.01')/3
assert F('1.039')**2<36*F('.03')
for j in range(6):
    from math import comb
    assert F(1,2**j)*(F(4,9)+F(5,9)*sum(comb(j,k)*F(3,5)**(k//2) for k in range(0,j+1,2)))==F(1,j+1)
print('local rational checks passed')
import paths
for fname in ['trial.log',paths.CHECKS/'s4_scan.log',paths.CORE/'probe80.log']:
    for l in open(fname):
        r=l.split()
        if 'lambda=4/5' in r:
            p=int(r[0]);N=float(r[4]);total=float(r[5])
        if 'change_S4' in r:
            s=float(r[3]);op=float(r[5])
            print('p',p,'pR',round(p*s**4,6),'S4',round(s,7),'N',N,'C2 test',s<=.4,'sufficient starting b for local test with S4 instead of op',round((s+17/p**.25)**2/36,7))
