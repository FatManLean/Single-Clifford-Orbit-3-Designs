"""Memory-light, faster version of ope.OneParticle for larger d (same equations).
Pairs are processed in blocks of u-rows; the Jacobian uses the partial sums
    A_O(u)  = (1/|O|) sum_{(u,v) in O} chi(v) conj(chi(u+v)) phase,
    A'_O(v) = (1/|O|) sum_{(u,v) in O} chi(u) conj(chi(u+v)) phase,
    A''_O(w)= (1/|O|) sum_{(u,v) in O, u+v=w} chi(u) chi(v) phase,
so that dF_O = sum_u dchi(u) A_O(u) + sum_v dchi(v) A'_O(v) + sum_w conj(dchi(w)) A''_O(w): O(d^4) per Jacobian."""
import numpy as np, os, subprocess
HERE = os.path.dirname(os.path.abspath(__file__))
class FastOP:
    def __init__(self, d, block=None):
        self.d = d; d2 = d * d
        cache = os.path.join(HERE, 'cache'); os.makedirs(cache, exist_ok=True)
        f = os.path.join(cache, 'labels_%d.bin' % d)
        if not os.path.exists(f):
            subprocess.run([os.path.join(HERE, 'orbit_labels'), str(d), f], check=True, capture_output=True)
        self.lab = np.fromfile(f, dtype=np.uint32)
        self.B = int(self.lab.max()) + 1
        self.size = np.bincount(self.lab, minlength=self.B).astype(float)
        self.a, self.b = np.divmod(np.arange(d2), d)
        self.block = block or max(1, int(4e6 // d2))
        self.root = np.exp(2j * np.pi * np.arange(d) / d)
        # Haar values from one representative per orbit
        first = np.full(self.B, -1, dtype=np.int64)
        idx = np.arange(len(self.lab), dtype=np.int64)
        first[self.lab[::-1]] = idx[::-1]
        i, j = np.divmod(first, d2)
        A, Bc, C, E = self.a[i], self.b[i], self.a[j], self.b[j]
        u0 = (A == 0) & (Bc == 0); v0 = (C == 0) & (E == 0); w0 = ((A + C) % d == 0) & ((Bc + E) % d == 0)
        num = d ** 3 * (u0 & v0) + d ** 2 * (w0.astype(float) + u0 + v0) + d + d * self.root[(E * A - Bc * C) % d]
        self.h = num / (d * (d + 1) * (d + 2))
    def chi_from(self, phi, psi):
        d = self.d
        s = np.conj(np.stack([np.roll(phi, -k) for k in range(d)])) * psi[None, :]
        return (np.fft.ifft(s, axis=1) * d).ravel()
    def _blocks(self):
        d = self.d; d2 = d * d
        for i0 in range(0, d2, self.block):
            i1 = min(d2, i0 + self.block)
            I = np.arange(i0, i1)[:, None]; J = np.arange(d2)[None, :]
            ai, bi = self.a[I], self.b[I]; aj, bj = self.a[J], self.b[J]
            W = ((ai + aj) % d) * d + (bi + bj) % d
            ph = self.root[(-bi * aj) % d]
            lab = self.lab[i0 * d2:i1 * d2].astype(np.int64).reshape(i1 - i0, d2)
            yield I, J, W, ph, lab
    def G(self, psi):
        c = self.chi_from(psi, psi)
        F = np.zeros(self.B, complex)
        for I, J, W, ph, lab in self._blocks():
            T = (c[I] * c[J] * np.conj(c[W]) * ph).ravel(); L = lab.ravel()
            F += np.bincount(L, weights=T.real, minlength=self.B) + 1j * np.bincount(L, weights=T.imag, minlength=self.B)
        return F / self.size - self.h * np.vdot(psi, psi).real ** 3
    def G_and_jac(self, psi):
        d = self.d; d2 = d * d; B = self.B
        c = self.chi_from(psi, psi)
        F = np.zeros(B, complex)
        A1 = np.zeros(B * d2, complex); A2 = np.zeros(B * d2, complex); A3 = np.zeros(B * d2, complex)
        for I, J, W, ph, lab in self._blocks():
            cu, cv, cw = c[I], c[J], np.conj(c[W])
            T = cu * cv * cw * ph
            L = lab.ravel()
            F += np.bincount(L, weights=T.real.ravel(), minlength=B) + 1j * np.bincount(L, weights=T.imag.ravel(), minlength=B)
            for A, key, val in ((A1, lab * d2 + I, cv * cw * ph), (A2, lab * d2 + J, cu * cw * ph), (A3, lab * d2 + W, cu * cv * ph)):
                k = key.ravel(); v = np.broadcast_to(val, lab.shape).ravel()
                A += np.bincount(k, weights=v.real, minlength=B * d2) + 1j * np.bincount(k, weights=v.imag, minlength=B * d2)
        A1 = A1.reshape(B, d2) / self.size[:, None]; A2 = A2.reshape(B, d2) / self.size[:, None]; A3 = A3.reshape(B, d2) / self.size[:, None]
        n2 = np.vdot(psi, psi).real
        Gv = F / self.size - self.h * n2 ** 3
        Jm = np.zeros((B, 2 * d), complex)
        dC = np.zeros((d2, 2 * d), complex)
        for k in range(2 * d):
            dpsi = np.zeros(d, complex); dpsi[k % d] = 1 if k < d else 1j
            dC[:, k] = self.chi_from(dpsi, psi) + self.chi_from(psi, dpsi)
        Jm = (A1 + A2) @ dC + A3 @ np.conj(dC)
        dn = 2 * np.concatenate([psi.real, psi.imag])
        Jm -= np.outer(self.h * 3 * n2 ** 2, dn)
        return Gv, Jm
