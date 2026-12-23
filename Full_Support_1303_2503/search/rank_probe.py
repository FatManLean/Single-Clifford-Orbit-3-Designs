"""How many independent functions of s do the line tests R_s produce on states with dilation symmetry?
z(0)=alpha, z(x)=Z[coset of x in F_p^*/(k-th powers)]. Compare with generic states."""
import sys, numpy as np
def gen(p):
    for g in range(2, p):
        if all(pow(g, (p-1)//q, p) != 1 for q in range(2, p) if (p-1) % q == 0 and all(q % r for r in range(2, int(q**.5)+1))): return g
def tables(p):
    w = np.exp(2j*np.pi*np.arange(p)/p); return w
def Fmat(z, p, w):
    F = np.empty((p, p), complex)
    for a in range(p):
        v = np.conj(np.roll(z, -a)) * z          # conj z(x+a) z(x)
        F[a] = p*np.fft.ifft(v) * w[(a*np.arange(p)*((p+1)//2)) % p]
    return F
def Rvec(z, p, w, S):
    F = Fmat(z, p, w); A, B = np.meshgrid(np.arange(p), np.arange(p), indexing='ij')
    out = []
    for s in S:
        t = (-(1+s)) % p
        out.append((F*F[(s*A) % p, (s*B) % p]*F[(t*A) % p, (t*B) % p]).sum().real/p)
    return np.array(out)
def reps(p):
    todo = set(range(1, p-1)); R = []
    while todo:
        s = min(todo); R.append(s)
        todo -= {b*pow(a, -1, p) % p for a, b in __import__('itertools').permutations((1, s, p-1-s), 2)}
    return R
if __name__ == '__main__':
    p = int(sys.argv[1]); ks = [int(k) for k in sys.argv[2].split(',')]
    w = tables(p); g = gen(p); ind = np.zeros(p, int)
    x = 1
    for e in range(p-1): ind[x] = e; x = x*g % p
    S = reps(p); rng = np.random.default_rng(1)
    print(f'p={p} classes={len(S)}')
    for k in ks:
        if (p-1) % k: continue
        rows = []
        for _ in range(min(3*len(S), 400)):
            Z = rng.standard_normal(k) + 1j*rng.standard_normal(k); al = rng.standard_normal() + 1j*rng.standard_normal()
            z = np.where(np.arange(p) == 0, al, Z[ind % k]); z /= np.linalg.norm(z)
            rows.append(Rvec(z, p, w, S))
        sv = np.linalg.svd(np.array(rows), compute_uv=False)
        print(f'  k={k}: numerical rank {(sv > 1e-9*sv[0]).sum()} of {len(S)}   sv tail {sv[(sv > 1e-9*sv[0]).sum()-1]:.1e} -> {sv[min(len(sv)-1,(sv > 1e-9*sv[0]).sum())]:.1e}')
