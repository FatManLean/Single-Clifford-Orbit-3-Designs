"""Exact dense checks for the remaining residue class from 258 through 523.
Adapted from FatManLean's Dense_Check/check_dense.py at be94faa, Apache 2.0.
Default pure Python. Pass --fast for the optional GMP evaluator.
"""
import argparse
import subprocess
import json
import sys
from itertools import permutations
from math import isqrt
from pathlib import Path

L = 10**12  # box radius 1/L
W = 10**32  # integer preconditioner scale


def require(ok, what):
    if not ok:
        raise ValueError(what)


def representatives(p):
    for s in range(1, p-1):
        if all(s <= b*pow(a, -1, p) % p for a, b, _ in permutations((1, s, p-1-s))):
            yield s


def row(p, x, D, active, s):
    # For each of the three slots, put x_i x_(i+ua) at index u(2i+ua).
    # Add O before encoding, to make all digits nonnegative.
    O = D*D
    width = ((4*p*O**2).bit_length()+7)//8
    period = (1 << (8*width*p))-1
    value, gradient = 0, [0]*len(active)
    # a and -a have identical sums, including derivatives, by exchanging ends.
    for a in range((p+1)//2):
        slots = []
        for u in (1, s, p-1-s):
            b = (u*a) % p
            v = [0]*p
            for i, t in enumerate(x):
                v[(u*(2*i+b)) % p] = t*x[(i+b) % p]
            code = int.from_bytes(b''.join((O+t).to_bytes(width, 'little') for t in v), 'little')
            slots.append((u, b, v, code, sum(v)))
        weight = 1 if a == 0 else 2
        for k, (u, b, v, _, _) in enumerate(slots):
            A, B = slots[k-1], slots[k-2]
            packed = (A[3]*B[3] % period).to_bytes(width*p, 'little')
            offset = O*(A[4]+B[4]+p*O)
            # Return the pair convolution at the complementary residue.
            def complement(j):
                start = (-j % p)*width
                return int.from_bytes(packed[start:start+width], 'little')-offset
            if k == 0:
                value += weight*sum(t*complement(j) for j, t in enumerate(v))
            for col, i in enumerate(active):
                grad = (x[(i+b) % p]*complement(u*(2*i+b)) +
                        x[(i-b) % p]*complement(u*(2*i-b)))
                gradient[col] += weight*grad
    return (p+2)*value-3*D**6, [(p+2)*t for t in gradient]


def approximate_inverse(J, D):
    # Merely choose an integer matrix. The final products are checked exactly.
    m = len(J)
    A = [[W*v//D**5 for v in r]+[W*int(i == k) for k in range(m)] for i, r in enumerate(J)]
    for j in range(m):
        pivot = max(range(j, m), key=lambda i: abs(A[i][j]))
        A[pivot], A[j] = A[j], A[pivot]
        div = A[j][j]
        A[j] = [v*W//div for v in A[j]]
        for i in range(m):
            if i != j:
                factor = A[i][j]
                A[i] = [v-factor*t//W for v, t in zip(A[i], A[j], strict=True)]
    return [r[m:] for r in A]


def dot(u, v):
    return sum(a*b for a, b in zip(u, v, strict=True))


def fast_rows(p, x, D, cols, exe):
    require(D == 2**57 and p<=523, 'fast range')
    data = [p,len(cols),*x,*cols,*representatives(p)]
    raw = subprocess.run([str(exe)], input=' '.join(map(str,data))+'\n',
                         text=True,capture_output=True,check=True).stdout
    numbers = [list(map(int,r.split())) for r in raw.splitlines()]
    require(all(len(v)==1+len(cols) for v in numbers),'row width')
    return [(v[0],v[1:]) for v in numbers]


def verify(record, exe=None):
    p, x, D, cols = (record[k] for k in ('p', 'x', 'D', 'active'))
    m = p//6+2
    require(type(x) is list and type(cols) is list, 'format')
    require(all(type(t) is int for t in [p, D]+x+cols) and D > 0 and len(x) == p, 'type')
    require(len(cols) == len(set(cols)) == m and all(0 <= i < p for i in cols), 'columns')
    require(all(D < L*abs(t) < D*L for t in x), 'support')
    n = dot(x, x)
    require(100*n <= 101*D**2 and 100*m <= L, 'norm bound')
    rows = ([row(p, x, D, cols, s) for s in representatives(p)]
            if not exe else fast_rows(p,x,D,cols,exe))
    rows.append(((n-D**2)*D**4, [2*x[i]*D**4 for i in cols]))
    require(len(rows) == m, 'equations')
    F, J = zip(*rows)
    C = approximate_inverse(J, D)
    motion = max(abs(dot(c, F)) for c in C)
    defect = max(sum(abs((i == j)*W*D**5-dot(c, v)) for j, v in enumerate(zip(*J)))
                 for i, c in enumerate(C))
    cnorm = max(sum(map(abs, c)) for c in C)
    H = 60*m*(p+2)
    deriv = L*defect+cnorm*H*D**5
    require(4*L*motion < W*D**6, 'motion')
    require(2*deriv < L*W*D**5, 'derivative')
    ceil = lambda n, d: (n+d-1)//d
    return p, m, ceil(10**18*motion, W*D**6), ceil(10**9*deriv, L*W*D**5)


def main():
    here = Path(__file__).resolve().parent
    parser=argparse.ArgumentParser()
    parser.add_argument('--fast',action='store_true')
    parser.add_argument('--jobs',type=int,default=2)
    args=parser.parse_args()
    records=json.loads((here/'centers.json').read_text())
    primes=[p for p in range(258,524) if p%3==1 and all(p%k for k in range(2,isqrt(p)+1))]
    require([r['p'] for r in records]==primes,'coverage')
    from concurrent.futures import ProcessPoolExecutor
    from functools import partial
    exe=here/'rows' if args.fast else None
    print('prime equations motion_units_1e-18 derivative_units_1e-9')
    with ProcessPoolExecutor(args.jobs) as pool:
        for result in pool.map(partial(verify,exe=exe),records):
            print(*result,flush=True)
    print('PASS',len(records))


if __name__=='__main__':
    main()
