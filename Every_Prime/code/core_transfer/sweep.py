"""Reproduce the 24 integer tests. Run with assertions enabled."""
from verify import *
ps=[p for p in range(5011,5780) if p%24 in (7,19) and all(p%d for d in range(2,math.isqrt(p)+1))]
assert len(ps)==24
print("prime core_slack_ppm margin2_percent margin4_percent",flush=True)
for p in ps:
    A,G,U,C=build(p)
    g=check_lower(A,p)
    x,y=transfer(p,A,G,U,C)
    assert g>9900 and x>0 and y>0
    print(p,g,x,y,flush=True)
