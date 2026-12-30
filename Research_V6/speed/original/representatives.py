"""One representative s for each class of line tests: v_s = (1, s, -1-s) up to permutation and scaling, s != 0, -1.
Same classes as representatives() in verify.py at the repository root."""
from itertools import permutations
def reps(p):
    todo = set(range(1, p - 1)); R = []
    while todo:
        s = min(todo); R.append(s)
        todo -= {b * pow(a, -1, p) % p for a, b in permutations((1, s, p - 1 - s), 2)}
    return R
