"""Replay both tests using the same initial moment and derivative data."""
import argparse
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
import json
import verify
import adaptive
import failure

def task(name):
    points=adaptive.inputs()
    if name=='qend':
        x=json.loads((failure.HERE/'direction.json').read_text())['x']
    else:
        x=points[0 if name=='qinit' else int(name[-1])]
    return name,x,failure.full_rows(x)

def trajectory(jobs=2,mod=True,precomputed=None):
    labels=['qinit','qend','step1','step2','step3','step4']
    if precomputed is None:
        with ProcessPoolExecutor(jobs) as ex:
            cases=list(ex.map(task,labels))
    else:
        cases=precomputed
    assert [a[0] for a in cases]==labels
    failure.check(cases[0][-1],cases[1][-1])
    pts=adaptive.inputs()
    for k,(_,x,raw) in enumerate([cases[0]]+cases[2:]):
        verify.require(x==pts[k],'center')
        adaptive.validate(k,x,raw,pts[k+1] if k<4 else None)
    adaptive.propagation()
    if mod:
        from audit import fullaudit
        expected=(failure.HERE/'path-audit.txt').read_text().splitlines()
        for (name,x,raw),line in zip(cases,expected,strict=True):
            result=' '.join(map(str,(name,*fullaudit(x,raw))))
            verify.require(result==line,name)
            print(result,flush=True)

def one(rec):
    return verify.rowdata(*verify.parse(rec)[:4])

def five(jobs=2,mod=True,precomputed=None):
    records=verify.inventory()
    if precomputed is None:
        with ProcessPoolExecutor(jobs) as ex: raws=list(ex.map(one,records))
    else:
        raws=precomputed
    lines=(verify.HERE/'results.txt').read_text().splitlines()[1:-1]
    alt=(verify.HERE/'audit.txt').read_text().splitlines()
    for r,raw,ref,other in zip(records,raws,lines,alt,strict=True):
        result=' '.join(map(str,verify.verify(r,raw)))
        verify.require(result==ref,'certificate output')
        print('PASS',result,flush=True)
        if mod:
            from audit import audit
            check=' '.join(map(str,audit(r,raw)))
            verify.require(check==other,'Weyl check')
            print(check,flush=True)

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--jobs',type=int,default=2)
    parser.add_argument('--no-modular',action='store_true')
    parser.add_argument('--part',choices=['all','path','five'],default='all')
    args=parser.parse_args()
    if args.part!='five':trajectory(args.jobs,not args.no_modular)
    if args.part!='path':five(args.jobs,not args.no_modular)
