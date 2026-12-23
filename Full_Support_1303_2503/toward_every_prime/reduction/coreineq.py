"""Core inequality (no states, no Jacobians): phi(x) = x(x-1)^2, g(y) = #phi^{-1}(y) - 1, S = {T : #phi^{-1}(1/T) = 3},
Q = nonzero squares.  c(p) = lambda_min(W W^T)/p with W[T, s] = g(s/T), T in S, s in Q.
The universal existence for p = 7,19 (mod 24) needs c(p) >= c0 > 0 (plus a curvature bound).  Floating point."""
import sys, json, time, numpy as np
for p in map(int, sys.argv[1:]):
    t0 = time.time(); x = np.arange(p); N = np.bincount((x*(x-1)**2) % p, minlength=p); g = N - 1.0
    inv = np.zeros(p, np.int64); inv[1:] = [pow(int(t), -1, p) for t in range(1, p)]
    S = np.array([T for T in range(1, p) if N[inv[T]] == 3]); Q = np.array(sorted(set((np.arange(1, p)**2 % p).tolist())))
    W = g[(Q[None, :]*inv[S][:, None]) % p]
    lam = np.linalg.eigvalsh(W @ W.T)/p
    print(json.dumps(dict(p=p, mod24=p % 24, n=len(S), c=float(lam[0]), c_second=float(lam[1]), top=float(lam[-1]),
                          predicted_edge=float((np.sqrt(5/12) - np.sqrt(1/12))**2), s=round(time.time() - t0, 1))), flush=True)
