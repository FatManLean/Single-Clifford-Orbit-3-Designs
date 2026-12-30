"""Generate and verify one or more consecutive split primes. No network calls."""
import sys,json,math,time,argparse,hashlib,subprocess,os,tempfile
from pathlib import Path
BASE=Path(__file__).resolve().parent
def prime(p):
    return p>1 and all(p%k for k in range(2,math.isqrt(p)+1))
def split_range(start,count):
    got=0
    for p in range(start+(1-start)%6,16382,6):
        if prime(p):
            yield p
            got+=1
            if got==count:return
    if got<count: raise ValueError('exceeds the supported input bound')
def phases(p):
    subgroup={pow(k,4,p) for k in range(1,p)}
    subgroup.update({p-u for u in subgroup})
    todo=set(range(1,p))
    while todo:
        a=min(todo)
        yield a
        todo.difference_update(x*a%p for x in subgroup)
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def run(args,logpath):
    t=time.perf_counter()
    with logpath.open('w') as log:
        proc=subprocess.Popen([sys.executable,'-B',*map(str,args)],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,bufsize=1)
        try:
            for line in proc.stdout:
                print(line.rstrip(),flush=True);log.write(line);log.flush()
            rc=proc.wait()
        finally:
            if proc.poll() is None:proc.terminate();proc.wait()
    return rc,round(time.perf_counter()-t,4)
def receipt(log):
    for line in reversed(log.read_text().splitlines()):
        if line.startswith('{'):
            value=json.loads(line)
            if 'PASS' in value:return value
    raise ValueError('missing verifier decision')
def cpu_ifma():
    try:return 'avx512ifma' in Path('/proc/cpuinfo').read_text()
    except OSError:return False
def process(p,opts):
    root=opts.out
    final=root/f'cert_{p}.json'
    record=root/f'receipt_{p}.json'
    if final.exists() and record.exists():
        old=json.loads(record.read_text())
        if old.get('sha256')==sha(final) and old['check'].get('PASS') and old['check'].get('full_support') and old['check'].get('p')==p:
            print('Skipping completed',p,'(receipt and file digest agree).',flush=True);return
    if final.exists() or record.exists():raise FileExistsError(f'Unmatched prior files for {p}. Use another output directory.')
    if not opts.stock and not cpu_ifma():raise RuntimeError('Fast kernel requires AVX-512 IFMA. Pass --stock for the slower original verifier.')
    print('Generating',p,flush=True)
    with tempfile.TemporaryDirectory(dir=root) as d:
        proposal=Path(d)/final.name
        times=[]
        for c in phases(p):
            rc,seconds=run([BASE/'engine/generate.py',p,'--phase',c,'--bits',opts.bits,'--threads',opts.workers,'--out',d],root/f'generation_{p}_{c}.log')
            times.append(seconds)
            if not rc:break
            if proposal.exists():raise RuntimeError('generation failed after writing a proposal')
        else:raise RuntimeError(f'No candidate for {p}. See generation logs.')
        log=root/f'check_{p}.log'
        cmd=[BASE/'original/verify_exact.py',proposal] if opts.stock else [BASE/'engine/verify.py',proposal,'--workers',opts.workers]
        rc,verify_s=run(cmd,log)
        if rc:raise RuntimeError(f'Verification failed at {p}. See {log}.')
        data=receipt(log)
        if data.get('PASS') is not True or data.get('full_support') is not True or data.get('p')!=p:
            raise RuntimeError('Full-support certificate did not pass')
        result=dict(p=p,phase=c,sha256=sha(proposal),generation_s=sum(times),verification_s=verify_s,verifier='stock' if opts.stock else 'fast',check=data)
        store=Path(d)/record.name;store.write_text(json.dumps(result,indent=2)+'\n')
        # Hard links create the destination files atomically without overwriting existing work.
        os.link(proposal,final);os.link(store,record)
        print(f'Certified {p}. Search {sum(times):.2f} s, check {verify_s:.2f} s.',flush=True)
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('start',type=int,help='inclusive lower endpoint')
    ap.add_argument('--count',type=int,default=1,help='number of split primes in the range')
    ap.add_argument('--out',type=Path,default=Path('certified'))
    ap.add_argument('--workers',type=int,default=min(8,os.cpu_count() or 2))
    ap.add_argument('--bits',type=int,default=52)
    ap.add_argument('--stock',action='store_true',help='use upstream verifier with its own CPU detection and thread defaults')
    ap.add_argument('--plan',action='store_true',help='only list the prime range')
    opts=ap.parse_args()
    if not (7<=opts.start<=16381 and opts.count>=1 and 1<=opts.workers<=128 and 40<=opts.bits<=60):ap.error('invalid arguments')
    target=list(split_range(opts.start,opts.count))
    print('Requested split primes',*target,flush=True)
    if opts.plan:return
    opts.out=opts.out.resolve();opts.out.mkdir(parents=True,exist_ok=True)
    for p in target:process(p,opts)
if __name__=='__main__':main()
