"""Proof by integer inequalities. Python 3.10+, no dependencies."""
import json
from itertools import permutations
from math import isqrt, prod
from pathlib import Path

ROOT = Path(__file__).resolve().parent
R = 10**34
L = 10**16


def require(ok, message):
    if not ok:
        raise ValueError(message)


def representatives(p):
    todo = set(range(1, p-1))
    while todo:
        s = min(todo)
        yield s
        todo -= {b * pow(a, -1, p) % p for a, b, _ in permutations((1, s, -1-s))}


def polynomials(p, support):
    """Generate each sextic on the specified coordinate subspace."""
    pos = {v: i for i, v in enumerate(support)}
    pairs = [[] for _ in range(p)]
    for i, a in enumerate(support):
        for j, b in enumerate(support):
            pairs[(b-a) % p].append((a, i, j))
    for s in representatives(p):
        inv = pow(1+s, -1, p)
        coeff = {}
        for a, first in enumerate(pairs):
            b = s*a % p
            h = (1+s+s*s)*a % p
            for i, u, v in first:
                for j, w, t in pairs[b]:
                    k = (i+s*j+h)*inv % p
                    if k in pos and (k-a-b) % p in pos:
                        key = tuple(sorted((u, v, w, t, pos[k], pos[(k-a-b) % p])))
                        coeff[key] = coeff.get(key, 0) + 1
        yield coeff


def evaluate(p, x, active, polys):
    """Return R^6 F, R^5 J, and an unscaled second derivative bound."""
    f, jac, H = [], [], 2*len(active)
    for row in polys:
        total = 0
        g = [0]*len(x)
        H = max(H, 30*(p+2)*sum(row.values()))
        for key, count in row.items():
            val = (p+2)*count*prod(x[j] for j in key)
            total += val
            for j in key:
                g[j] += val
        f.append(total - 3*R**6)
        jac.append([g[j]//x[j] for j in active])
    f.append((sum(v*v for v in x)-R**2)*R**4)
    jac.append([2*x[j]*R**4 for j in active])
    return f, jac, H


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def check(record):
    p, z, x, active, C = (record[k] for k in ('p', 'support', 'center', 'active', 'C'))
    m = p//6+2
    require(all(type(a) is list for a in (z, x, active, C, *C)), 'array type')
    require(all(type(v) is int for a in (z, x, active, *C) for v in a), 'integer type')
    require(z == sorted(set(z)) and len(z) == len(x) and 0 <= z[0] <= z[-1] < p, 'support')
    require(len(active) == len(set(active)) == m and 0 <= min(active) <= max(active) < len(x), 'columns')
    require(len(C) == m and all(len(row) == m for row in C), 'matrix')
    require(all(R < L*abs(t) < R*(L-1) for t in x), 'box')
    polys = list(polynomials(p, z))
    require(len(polys) == m-1, 'test count')
    f, J, H = evaluate(p, x, active, polys)
    A = max(abs(dot(row, f)) for row in C)
    B = max(sum(abs((i == j)*R**6 - dot(row, col)) for j, col in enumerate(zip(*J)))
            for i, row in enumerate(C))
    N = max(sum(map(abs, row)) for row in C)
    require(4*L*A < R**7, 'motion')
    require(2*(L*B + N*H*R**5) < L*R**6, 'derivative')
    return (p, len(x), m, sum(map(len, polys)), H, ceil(A*10**30, R**7),
            ceil(B*10**28, R**6), ceil(N*H*10**12, R*L))


def ceil(n, d):
    return (n+d-1)//d


def main():
    primes = [p for p in range(5, 258) if all(p % i for i in range(2, isqrt(p)+1))]
    data = json.loads((ROOT/'witnesses.json').read_text())
    require([r['p'] for r in data] == primes and len(primes) == 53 and
            all(type(r['p']) is int for r in data), 'prime coverage')
    # Support sizes stated in the README: floor(p/6) + 2, except four at p = 7 and 11.  With the box check in check(),
    # every listed coordinate of the exact zero is nonzero, so this is its exact support size.
    require(all(len(r['support']) == (4 if r['p'] in (7, 11) else r['p']//6 + 2) for r in data), 'support size')
    print('p support rows monomials H motion_e-30 defect_e-28 variation_e-12')
    for record in data:
        print(*check(record))
    print('PASS', len(data))


if __name__ == '__main__':
    main()
