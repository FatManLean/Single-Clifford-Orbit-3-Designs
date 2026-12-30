"""Test values F_v(x) = V_s(x) - 3p/(p+2) |x|^6, V_s = sum_u F(u) F(su) F(tu), F(a,b) = e(ab/2) sum_x conj x(x+a) x(x) e(bx),
in log coordinates H[d,i] = F(g^i, g^(i+d)) (same formula as fastnewton3.evaluate, without the Jacobian).
Memory 16 (p-1)^2 bytes; the triple sums run in C (tri.c)."""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.path.insert(0, os.path.dirname(HERE))
import ctypes, subprocess, numpy as np
from representatives import reps
from closedJ import logs
SO = os.path.join(HERE, 'libtri.so')
if not os.path.exists(SO):
    subprocess.run(['gcc', '-O3', '-march=native', '-fopenmp', '-shared', '-fPIC', '-o', SO, os.path.join(HERE, 'tri.c')], check=True)
lib = ctypes.CDLL(SO)
P = ctypes.POINTER(ctypes.c_double); PL = ctypes.POINTER(ctypes.c_long)
lib.tri.argtypes = [ctypes.c_long, P, P, ctypes.c_int, PL, PL, P]
class Evaluator:
    def __init__(self, p):
        self.p = p; self.m = p - 1; self.S = reps(p); self.g, self.E, self.L = logs(p)
        self.sg = np.array([self.L[s] for s in self.S], np.int64)
        self.tg = np.array([self.L[(-1 - s) % p] for s in self.S], np.int64)
        self.Hr = np.empty((self.m, self.m)); self.Hi = np.empty((self.m, self.m))
    def __call__(self, x, blk=384):
        p, m, E = self.p, self.m, self.E; k = np.arange(p, dtype=np.int64); h2 = (p + 1)//2
        c0 = np.empty(m, complex)
        for i0 in range(0, m, blk):
            i1 = min(m, i0 + blk); A = E[i0:i1]
            V = np.conj(x[(A[:, None] + k[None, :]) % p]) * x[None, :]
            Fb = p*np.fft.ifft(V, axis=1) * np.exp(2j*np.pi*(((A[:, None]*k[None, :]) % p)*h2 % p)/p)
            c0[i0:i1] = Fb[:, 0]
            cols = E[(np.arange(i0, i1)[:, None] + np.arange(m)[None, :]) % m]
            vals = np.take_along_axis(Fb, cols, axis=1)
            self.Hr[:, i0:i1] = vals.real.T; self.Hi[:, i0:i1] = vals.imag.T
        ax2 = np.abs(x)**2; f00 = ax2.sum(); r0 = (p*np.fft.ifft(ax2))[E]
        out = np.zeros(len(self.S))
        lib.tri(m, self.Hr.ctypes.data_as(P), self.Hi.ctypes.data_as(P), len(self.S),
                self.sg.ctypes.data_as(PL), self.tg.ctypes.data_as(PL), out.ctypes.data_as(P))
        R = lambda a, s: np.roll(a, -s)
        Fv = np.empty(len(self.S))
        for r in range(len(self.S)):
            sg, tg = int(self.sg[r]), int(self.tg[r])
            tot = f00**3 + (r0*R(r0, sg)*R(r0, tg)).sum() + (c0*R(c0, sg)*R(c0, tg)).sum()
            Fv[r] = tot.real + out[r] - 3*p/(p + 2)*f00**3
        return Fv
