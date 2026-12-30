"""Second certificate proof. No imports from verify.py, no stored inverse."""
import json
from pathlib import Path

D = 10**34
W = 10**40
L = 10**16


def ratios(p):
    # Closure under two transpositions of the three coefficients.
    covered = set()
    for i in range(1, p-1):
        if i in covered:
            continue
        yield i
        stack = [i]
        while stack:
            s = stack.pop()
            if s not in covered:
                covered.add(s)
                stack.extend((p-1-s, pow(s, p-2, p)))


def equations(p, support, x, cols):
    # All ordered pairs with a fixed shift, indexed by twice their midpoint.
    lines = [{} for _ in range(p)]
    for u, i in enumerate(support):
        for v, j in enumerate(support):
            lines[(j-i) % p][(i+j) % p] = (u, v)
    F, J, H = [], [], 2*len(cols)
    for s in ratios(p):
        count = total = 0
        grad = [0]*len(x)
        for a, first in enumerate(lines):
            second = lines[s*a % p]
            third = lines[(-1-s)*a % p]
            lookup = {((s+1)*h) % p: uv for h, uv in third.items()}
            for h, uv in first.items():
                for k, ij in second.items():
                    mn = lookup.get((h+s*k) % p)
                    if mn is None:
                        continue
                    count += 1
                    # Differentiate each uncollected term by the product rule.
                    seq = uv + ij + mn
                    left = [1]
                    for j in seq:
                        left.append(left[-1]*x[j])
                    total += left.pop()
                    right = 1
                    for j in reversed(seq):
                        grad[j] += left.pop()*right
                        right *= x[j]
        F.append((p+2)*total-3*D**6)
        J.append([(p+2)*grad[i] for i in cols])
        H = max(H, (p+2)*count*30)
    F.append((sum(i**2 for i in x)-D**2)*D**4)
    J.append([2*x[j]*D**4 for j in cols])
    return F, J, H


def precondition(J):
    # Approximate Gauss-Jordan at scale W. The subsequent proof checks
    # the resulting integers, regardless of accuracy or rounding convention.
    n = len(J)
    aug = [[v*W//D**5 for v in row]+[W*int(i == j) for j in range(n)]
           for i, row in enumerate(J)]
    for j in range(n):
        k = max(range(j, n), key=lambda i: abs(aug[i][j]))
        aug[j], aug[k] = aug[k], aug[j]
        pivot = aug[j][j]
        aug[j] = [v*W//pivot for v in aug[j]]
        for i in range(n):
            if i != j:
                factor = aug[i][j]
                aug[i] = [a-factor*b//W for a, b in zip(aug[i], aug[j])]
    return [row[n:] for row in aug]


def certify(p, record):
    s, x, cols = (record[k] for k in ('support', 'center', 'active'))
    n = p//6+2
    if not (type(record['p']) is int and p == record['p'] and
            all(type(a) is list for a in (s, x, cols)) and
            all(type(a) is int for a in s+x+cols) and
            len(s) == len(x) == len(set(s)) and set(s) <= set(range(p)) and
            len(cols) == len(set(cols)) == n and set(cols) <= set(range(len(s))) and
            all(D//L < abs(v) < D-D//L for v in x)):
        raise ValueError('bad data')
    f, J, H = equations(p, s, x, cols)
    if len(f) != n:
        raise ValueError('dimension')
    B = precondition(J)
    # Check each row separately. Both scaled errors must be below 1/3.
    for i, row in enumerate(B):
        if 3*L*abs(sum(row[k]*f[k] for k in range(n))) >= W*D**6:
            raise ValueError('residual')
        defect = [W*D**5*int(j == i) for j in range(n)]
        for v, r in zip(row, J):
            for j, t in enumerate(r):
                defect[j] -= v*t
        if 3*(L*sum(map(abs, defect))+D**5*H*sum(map(abs, row))) >= W*L*D**5:
            raise ValueError('Lipschitz')
    return H


if __name__ == '__main__':
    data = json.loads(Path(__file__).with_name('witnesses.json').read_text())
    primes = sorted(set(range(5, 258)) - {a*b for a in range(2, 17) for b in range(2, 130)})
    if len(data) != 53 or len(primes) != 53:
        raise ValueError('inventory')
    for p, row in zip(primes, data):
        print(p, certify(p, row))
    print('PASS', len(data))
