"""Compare a complete exact row and all active derivatives in each case."""
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import json
import check as c

def compare(record):
    p,x,D,cols=(record[k] for k in ('p','x','D','active'))
    k=min(p%len(cols),len(cols)-2)
    s=list(c.representatives(p))[k]
    fast=c.fast_rows(p,x,D,cols,Path(__file__).resolve().with_name('rows'))
    c.require(c.row(p,x,D,cols,s)==fast[k],('row mismatch',p,s))
    return p,s

if __name__=='__main__':
    records=json.loads(Path(__file__).with_name('centers.json').read_text())
    with ProcessPoolExecutor(4) as ex:
        for result in ex.map(compare,records):print(*result,flush=True)
