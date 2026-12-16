"""Additional tests. The two contraction proofs run independently of this file."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product, permutations, combinations
import json

import verify as v
import midpoint as m


def triples(p, z):
    # A different enumeration using conserved sums and sums of squares.
    buckets = defaultdict(list)
    for X in product(range(len(z)), repeat=3):
        i, j, k = (z[t] for t in X)
        buckets[(i+j+k) % p, (i*i+j*j+k*k) % p].append(X)
    rows = {s: Counter() for s in m.ratios(p)}
    inv = [0]+[pow(a, -1, p) for a in range(1, p)]
    for group in buckets.values():
        for X in group:
            i, j, k = (z[t] for t in X)
            for Y in group:
                a = (z[Y[0]]-i) % p
                if a:
                    s = (z[Y[1]]-j)*inv[a] % p
                elif X != Y:
                    continue
                elif j != k:
                    s = (k-i)*inv[j-k] % p
                elif i == j:
                    for r in rows.values():
                        r[tuple(sorted(X+Y))] += 1
                    continue
                else:
                    continue
                if s in rows:
                    rows[s][tuple(sorted(X+Y))] += 1
    return rows


def four():
    # Check all normalized four-sets {0,1,a,b} in the two borderline primes.
    # Retain separate holomorphic and antiholomorphic exponents.
    for p in (19, 23):
        count = 0
        for a, b in combinations(range(2, p), 2):
            z = [0, 1, a, b]
            rows = []
            for s in m.ratios(p):
                row = Counter()
                for X in product(z, repeat=3):
                    for h in range(p):
                        Y = ((X[0]+h) % p, (X[1]+s*h) % p, (X[2]-(1+s)*h) % p)
                        if not all(t in z for t in Y) or X == Y == (X[0],)*3:
                            continue
                        if (X[0]+Y[0]+s*(X[1]+Y[1])-(1+s)*(X[2]+Y[2])) % p == 0:
                            row[tuple(sorted(X)), tuple(sorted(Y))] += 1
                rows.append(row)
            positive = [r for r in rows if r and all(x == y for x, y in r)]
            if not all(rows):
                v.require(positive, 'need a strictly positive correction')
                continue
            count += 1
            v.require(len(positive) == 4 and all(len(r) == 1 for r in rows), 'four rows')
            weights = {}
            for r in rows:
                ((X, Y), c), = r.items()
                i, = set(z)-set(X)
                weights[i] = c//3
                v.require(c % 3 == 0, 'multiplicity')
            v.require(len(weights) == 4, 'omissions')
            w = list(weights.values())
            value = Fraction(sum(t**3 for t in w)+3*v.prod(w), sum(w)**3)
            v.require(value != Fraction(3, p+2), 'four-point value')
        print('four-set check', p, 'all rows occupied', count)


def hand():
    # Four masses in support order. Verify the correction polynomials,
    # followed by the two signs used in the intermediate value argument.
    for p, last, expected, low in [
        (11, 3, [[6, 0, 0, 6], [0, 3, 3, 0]], 2),
        (13, 4, [[0, 6, 0, 6], [3, 0, 0, 0], [0, 0, 9, 0]], 4),
        (17, 6, [[0, 0, 0, 6], [0, 3, 3, 0], [3, 0, 0, 0]], 2)
    ]:
        for row, cs in zip(triples(p, [0, 1, 2, last]).values(), expected, strict=True):
            terms = {(j,)*6: 1 for j in range(4)}
            for j, c in enumerate(cs):
                if c:
                    terms[tuple(k for k in range(4) if k != j for _ in range(2))] = c
            v.require(row == terms, 'hand table')
        for t in [low, 2*low]:
            t = Fraction(t)
            if p == 11:
                w = (t, 1, 1, t/(t-1))
            elif p == 13:
                w = (1, t, 3, 2*t/(t-2))
            else:
                w = (1, t, t/(t-1), 2)
            vals = [(sum(q**3 for q in w)+sum(c*v.prod(w)/q for c, q in zip(cs, w)))
                    /sum(w)**3 for cs in expected]
            v.require(len(set(vals)) == 1 and (vals[0]-Fraction(3, p+2))*(2*t-3*low) > 0,
                      'endpoint')
            print('hand', p, t, vals[0])


def fourier(n):
    # Compare uncollected coefficient counts after summing the clocks.
    # X and Y are kept separate, so complex amplitudes are covered.
    half = (n+1)//2
    for t in range(n):
        r, l = (half+t) % n, (half-t) % n
        hist = Counter()
        for a, c, k in product(range(n), repeat=3):
            i = (k-(2*a+c)*half-t*c) % n
            j = (k-(a+2*c)*half+t*a) % n
            hist[tuple(sorted((i, j, k))), tuple(sorted(((i+a) % n, (j+c) % n, (k-a-c) % n)))] += 1
        for q, i, j in product(range(n), repeat=3):
            k = (r*i+l*j+(r*r+l*l+1)*q*half) % n
            hist[tuple(sorted((i, j, k))), tuple(sorted(((i+r*q) % n, (j+l*q) % n, (k-q) % n)))] -= 1
        v.require(not any(hist.values()), 'Fourier identity')


def direct(rec):
    # Accumulate Weyl triples in Z[w]/(w^p-1) on rounded centers.
    # Subtract a common coefficient using 1+w+...+w^(p-1)=0.
    p, x = rec['p'], dict(zip(rec['support'], rec['center']))
    half = (p+1)//2
    f = {(a, b): [(b*(i+half*a) % p, xi*x[(i+a) % p])
                  for i, xi in x.items() if (i+a) % p in x]
         for a, b in product(range(p), repeat=2)}
    size = Counter()
    bins = defaultdict(lambda: [0]*p)
    for a, b in f:
        for c, d in f:
            w = (b*c-a*d) % p
            if w:
                key = ('det', w)
            elif not (a or b):
                key = ('vertical', int(bool(c or d)))
            else:
                key = ('line', ((c if a else d)*pow(a or b, -1, p)) % p)
            size[key] += 1
            hist = bins[key]
            for i, u in f[a, b]:
                for j, t in f[c, d]:
                    for k, z in f[(-a-c) % p, (-b-d) % p]:
                        hist[(i+j+k) % p] += u*t*z
    v.require(len(bins) == 2*p+1, 'orbit count')
    den = (p+1)*(p+2)
    for (kind, w), hist in bins.items():
        scale = size[kind, w]*v.R**6
        err = [e*den for e in hist]
        if kind == 'det':
            for sign in (-1, 1):
                err[sign*half*w % p] -= scale
        elif kind == 'vertical':
            err[0] -= scale*(p+2 if w else den)
        else:
            err[0] -= scale*(p+2 if w in (0, p-1) else 2)
        v.require(sum(abs(e-err[-1]) for e in err)*10**27 < scale*den, 'center check')
    print('direct Weyl test', p, len(bins))


def reject(record, reason):
    try:
        v.check(record)
    except ValueError as exc:
        if str(exc) == reason:
            return
        raise
    raise RuntimeError('mutation accepted')


if __name__ == '__main__':
    data = json.loads((v.ROOT/'witnesses.json').read_text())
    total = 0
    for rec in data:
        p, z = rec['p'], rec['support']
        v.require(len(z) == p//6+2+int(p in (7, 11)), 'support size')
        rows = triples(p, z)
        v.require(list(rows) == list(v.representatives(p)), 'ratio representatives')
        v.require(list(rows.values()) == list(v.polynomials(p, z)), 'coefficients')
        total += sum(map(len, rows.values()))
        if p <= 23:
            direct(rec)
    print('matched monomials', total)
    hand()
    four()
    for n in range(5, 32, 2):
        fourier(n)
    print('Fourier identity PASS, odd moduli 5 through 31')
    r = data[0]
    reject(dict(r, center=[r['center'][0]+v.R//100, r['center'][1]]), 'motion')
    reject(dict(r, C=[[0, 0], r['C'][1]]), 'derivative')
    print('two negative controls PASS')
