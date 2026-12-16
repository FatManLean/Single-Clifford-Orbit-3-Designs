"""Check all digits of the dense residuals and selected Jacobians through 31
by a direct triple sum with the third input eliminated. No convolution."""
from pathlib import Path
from math import prod
from itertools import product
import json
from check_dense import row, representatives, require


def brute(p, x, active, s, D):
    value, grad = 0, [0]*p
    inv = pow(s+1, -1, p)
    for a, i, j in product(range(p), repeat=3):
        k = (i+s*j+(1+s+s*s)*a)*inv % p
        slots = [i, j, k, (i+a) % p, (j+s*a) % p, (k-(1+s)*a) % p]
        term = prod(x[t] for t in slots)
        value += term
        for t in slots:
            grad[t] += term//x[t]
    return (p+2)*value-3*D**6, [(p+2)*grad[t] for t in active]


if __name__ == '__main__':
    cases = 0
    for data in json.loads(Path(__file__).with_name('centers.json').read_text()):
        p, x, D, active = (data[k] for k in ('p', 'x', 'D', 'active'))
        if p <= 31:
            for s in representatives(p):
                require(brute(p, x, active, s, D) == row(p, x, D, active, s), 'mismatch')
                cases += 1
    require(cases == 30, 'case count')
    print('PASS', cases, 'sextic rows and all selected partial derivatives, primes 5 through 31')
