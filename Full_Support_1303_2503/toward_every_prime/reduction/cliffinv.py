"""Usage: cliffinv.py p1 p2 ... [hd dump files].  Is each line test F_v invariant under the Clifford group (not just the set of them)?  Generators: shift, modulation,
chirp e(j^2/p), dilation j -> r j, Fourier transform.  Also: trace of the horizontal Hessian at the quartic phase = -36 F_v."""
import sys, numpy as np
from common import *
from fastnewton3 import setup, evaluate
primes = [int(a) for a in sys.argv[1:] if not a.endswith('.npz')]; dumps = [a for a in sys.argv[1:] if a.endswith('.npz')]
for p in primes:
    S = reps(p); ctx = setup(p); j = np.arange(p); rng = np.random.default_rng(7)
    x = rng.normal(size=p) + 1j*rng.normal(size=p); x /= np.linalg.norm(x)
    F0 = evaluate(x, p, S, ctx, jac=False)[0]
    om = np.exp(2j*np.pi/p); Fm = np.array([[om**(a*b) for b in range(p)] for a in range(p)])/np.sqrt(p)
    gens = {'shift': np.roll(x, 1), 'modulation': om**j*x, 'chirp': om**((j*j) % p)*x, 'dilation r=2': x[(2*j) % p], 'Fourier': Fm @ x}
    print(f'p={p}: ' + ', '.join(f'{k} {np.abs(evaluate(y, p, S, ctx, jac=False)[0] - F0).max()/np.abs(F0).max():.1e}' for k, y in gens.items()), flush=True)
for path in dumps:
    d = np.load(path); tr = np.einsum('vkk->v', d['Hh'].astype(float))
    print(path.split('/')[-1], 'max |tr H_v + 36 F_v| / max|tr H_v|:', f'{np.abs(tr + 36*d["F"]).max()/np.abs(tr).max():.1e}')
