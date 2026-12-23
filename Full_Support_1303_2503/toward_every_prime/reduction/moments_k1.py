"""All quantities the reduction needs with moments up to order 2 (k = 1), in the character basis.
V = [v_1, v_chi2, v_chi3, v_chi3bar] (the four exceptional characters on S, unnormalized), A = I + E K_S,
C = coupling of the isotropic and repeated rows to the ordinary rows, D = their 2x2 block.
Printed: M_m = V^* A^m V / p (m = 0, 1, 2), C^T A^m C (m = 0, 1, 2), V^* A^m C / sqrt(p) (m = 0, 1), D."""
import sys, json, numpy as np
from gram_large import build
def vecs(B, p):
    lT = B['lT']; n = B['n']
    return np.c_[np.ones(n), B['Ed'], np.exp(2j*np.pi*lT/3), np.exp(-2j*np.pi*lT/3)]
def Amv_c(B, X):
    return np.column_stack([B['Amv'](X[:, j].real) + 1j*B['Amv'](X[:, j].imag) for j in range(X.shape[1])])
def quantities(p):
    B = build(p); V = vecs(B, p); C = B['C']
    AV = Amv_c(B, V); A2V = Amv_c(B, AV); AC = Amv_c(B, C.astype(complex)).real; A2C = Amv_c(B, AC.astype(complex)).real
    q = dict(p=p, n=B['n'])
    q['M0'] = V.conj().T @ V/p; q['M1'] = V.conj().T @ AV/p; q['M2'] = V.conj().T @ A2V/p
    q['CC'] = C.T @ C; q['CAC'] = C.T @ AC; q['CA2C'] = C.T @ A2C
    q['VC'] = V.conj().T @ C/np.sqrt(p); q['VAC'] = V.conj().T @ AC/np.sqrt(p); q['D'] = B['DX']
    return q
if __name__ == '__main__':
    for a in sys.argv[1:]:
        q = quantities(int(a))
        out = {k: (np.round(v.real, 5).tolist() if np.allclose(np.imag(v), 0, atol=1e-9) else [np.round(v.real, 5).tolist(), np.round(v.imag, 5).tolist()]) if isinstance(v, np.ndarray) else v for k, v in q.items()}
        print(json.dumps(out), flush=True)
