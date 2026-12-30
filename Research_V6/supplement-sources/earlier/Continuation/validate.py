from bridge import *
from concurrent.futures import ProcessPoolExecutor
import argparse
HEADER='status p n M b d E tail_F tail_J H scaled_distance smin'
def inventory():
    records=json.loads((HERE/'paths.json').read_text())
    ps=[p for p in range(7,1034,6) if prime(p) and (p<=313 or p%24==1)]
    require(len(ps)==41 and [x['p'] for x in records]==ps,'prime list')
    require(sum(p<=257 for p in ps)==25,'original cases')
    require(sum(p%24==1 for p in ps)==16,'class 1')
    return records
def verify(rec):
    result=inspect(rec)
    require(result[0],fmt(result))
    return fmt(result)
if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('--prime',type=int)
    cli.add_argument('--jobs',type=int,default=2)
    args=cli.parse_args()
    rr=[rec for rec in inventory() if args.prime is None or args.prime==rec['p']]
    require(len(rr)>0,'prime missing')
    print(HEADER)
    with ProcessPoolExecutor(args.jobs) as pool:
        for row in pool.map(verify,rr):print(row,flush=True)
    print('PASS',len(rr),'complete paths')
