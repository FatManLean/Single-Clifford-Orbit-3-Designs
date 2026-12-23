"""Quintic phase with two point changes (at 0 and at x0, or a symmetric pair +-x0): does the 3-class collapse survive?"""
import sys, numpy as np
from common import *
from fastnewton3 import setup, evaluate
rng = np.random.default_rng(3)
for p in map(int, sys.argv[1:]):
    S = reps(p); ctx = setup(p); j = np.arange(p)
    base = np.exp(-2j*np.pi*np.array([pow(int(t), 5, p) for t in j])/p)
    for desc, mods in [('0 only, imag', lambda a, b: {0: 1j*a}),
                       ('0 and 1, imag', lambda a, b: {0: 1j*a, 1: 1j*b}),
                       ('0 and +-1, imag', lambda a, b: {0: 1j*a, 1: 1j*b, p-1: 1j*b}),
                       ('+-1 conj pair', lambda a, b: {1: a+1j*b, p-1: a-1j*b}),
                       ('0 imag, +-1 opposite', lambda a, b: {0: 1j*a, 1: 1j*b, p-1: -1j*b})]:
        cnt = []
        for _ in range(2):
            a, b = rng.normal(size=2); z = base.astype(complex).copy()
            for k, v in mods(a, b).items(): z[k] += v
            z /= np.linalg.norm(z); F = evaluate(z, p, S, ctx, jac=False)[0]; cnt.append(len(np.unique(np.round(F, 9))))
        print(p, f'{desc:24s}', cnt, 'of', len(S), flush=True)
