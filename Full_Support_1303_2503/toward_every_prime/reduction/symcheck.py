"""Symmetry of the quartic phase and the effective dimension seen by the Jacobian.  For p = 1 (mod 4), w(i j) = w(j) with i^2 = -1;
for p = 1 (mod 8), also w(z j) = conj w(j) with z^4 = -1.  F is invariant under dilations and (we check) under the antiunitary map,
so J kills the non-invariant directions.  Prints |J(z - g z)| / |J z| and the rank of J.  The second loop checks the dilation
by -1 at the quartic phase and x -> conj x(-j) at the quintic phase."""
import sys, numpy as np
from common import *
from fastnewton3 import setup, evaluate
for p in map(int, sys.argv[1:]):
    S = reps(p); ctx = setup(p); j = np.arange(p)
    w = np.exp(-2j*np.pi*(j**4 % p)/p)/np.sqrt(p); F, J = evaluate(w, p, S, ctx, jac=True)
    vec = lambda z: np.r_[z.real, z.imag]
    rng = np.random.default_rng(1); z = rng.normal(size=p) + 1j*rng.normal(size=p)
    out = [f'p={p} (mod 24: {p % 24})']
    g = next(r for r in range(2, p) if pow(r, (p - 1)//2, p) == p - 1)       # primitive-ish: a non-residue
    if p % 4 == 1:
        i = pow(g, (p - 1)//4, p); zi = z[(i*j) % p]
        out.append(f'dilation by i: {np.linalg.norm(J @ vec(z - zi))/np.linalg.norm(J @ vec(z)):.1e}')
    if p % 8 == 1:
        e8 = pow(g, (p - 1)//8, p); ze = np.conj(z[(e8*j) % p])
        out.append(f'antiunitary j->zeta8 j: {np.linalg.norm(J @ vec(z - ze))/np.linalg.norm(J @ vec(z)):.1e}')
    s = np.linalg.svd(J, compute_uv=False); r = int((s > 1e-8*s[0]).sum())
    out.append(f'n = {J.shape[0]}, rank J = {r}')
    print('; '.join(out), flush=True)
# Quintic phase (p not 1 mod 5): antiunitary x(j) -> conj x(-j); quartic: dilation by -1.
for p in map(int, sys.argv[1:]):
    S = reps(p); ctx = setup(p); j = np.arange(p); vec = lambda z: np.r_[z.real, z.imag]
    rng = np.random.default_rng(2); z = rng.normal(size=p) + 1j*rng.normal(size=p)
    w4 = np.exp(-2j*np.pi*(j**4 % p)/p)/np.sqrt(p); _, J4 = evaluate(w4, p, S, ctx, jac=True)
    msg = f'p={p}: quartic, dilation by -1: {np.linalg.norm(J4 @ vec(z - z[(-j) % p]))/np.linalg.norm(J4 @ vec(z)):.1e}'
    if p % 5 != 1:
        w5 = np.exp(-2j*np.pi*np.array([pow(int(t), 5, p) for t in j])/p)/np.sqrt(p); _, J5 = evaluate(w5, p, S, ctx, jac=True)
        msg += f'; quintic, x -> conj x(-j): {np.linalg.norm(J5 @ vec(z - np.conj(z[(-j) % p])))/np.linalg.norm(J5 @ vec(z)):.1e}'
    print(msg, flush=True)
