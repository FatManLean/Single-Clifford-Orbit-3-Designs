import paths
from line_tests import isp
import sys
from explicit_state import run
ps=[p for p in range(103,30000,6) if p%24 in (7,19) and isp(p)]
print(len(ps),ps[199],flush=True)
for p in ps[:165]:
 if 5011<=p<=5779: continue
 run(p)
