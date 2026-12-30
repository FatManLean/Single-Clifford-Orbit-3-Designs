"""Integer routines adapted from the FatManLean dense verifier, Apache 2.0."""
from itertools import permutations

L = 10**12  # box radius 1/L
W = 10**32  # integer preconditioner scale


def require(ok, what):
    if not ok:
        raise ValueError(what)


def representatives(p):
    for s in range(1, p-1):
        if all(s <= b*pow(a, -1, p) % p for a, b, _ in permutations((1, s, p-1-s))):
            yield s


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
