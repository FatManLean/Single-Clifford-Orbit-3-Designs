"""Check the inventory and counts, independently of the proof of each case."""
from matrix import prime,require,HERE,json
if __name__=='__main__':
    data=json.loads((HERE/'inputs.json').read_text())
    ps=[n for n in range(2,1034) if prime(n)]
    old=[p for p in ps if p<=523 and p%3==1]
    middle=[541,547,571,577,601]
    new=[row['p'] for row in data]
    full=[p for p in ps if p%3==1 and p<=1031]
    require(full==old+middle+new and len(full)==82 and len(new)==31,'split primes')
    require(len(ps)==174 and ps[-2:]==[1031,1033],'prime frontier')
    for lower,limit,counts in [(5,257,(53,25,11)),(2,1031,(173,82,38))]:
        sub=[p for p in ps if lower<=p<=limit]
        sizes=(len(sub),sum(p in full for p in sub),sum(p in full and p%4==1 for p in sub))
        require(sizes==counts,'orbit counts')
        print('PASS',lower,limit,'primes, half, quarter',*sizes)
    require(sum(1+p//6 for p in new)==4158,'number of equations per stage')
    print('PASS inventory, 12474 rows across 93 centers')
