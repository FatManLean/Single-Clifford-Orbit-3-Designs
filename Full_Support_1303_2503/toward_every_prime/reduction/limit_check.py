"""The reduction of Proposition 3 with moments up to order 2 (k = 1), evaluated at the limiting moments:
  orthonormal character vectors e_k on S (k = 0..5, order dividing 6), A = I + E K_S:
    e^* e = I,  e^* A e = I + (2/3) E00 + (x/6) E24 + (xbar/6) E42,  e^* A^2 e = (41/36) I + (5/3) E00 + (x/3) E24 + c.c.,
  x = chi3(2) (a cube root of unity; the result does not depend on it),
  Z (negative part kept) acts on k = 0, 3 by (1/6)[[-4, 1], [1, 0]] and on k = 2, 4 by -(1/6) I,
  border: isotropic column (theta e_1 + thetabar e_5)/sqrt(6), repeated column f/sqrt(6) with f a unit vector orthogonal to the e_k,
  with A-moments (1, mu1, mu2) (measured), D = diag(2, 1).
Then perturbs every moment matrix by up to eps (random Hermitian, operator norm eps) to see how much error is tolerated."""
import os, sys, numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import reduction2 as R2
def limit_moments(x=1.0, mu1=1.0, mu2=41/36):
    E = lambda i, j: np.outer(np.eye(6)[i], np.eye(6)[j])
    m0 = np.eye(6, dtype=complex); m1 = np.eye(6) + (2/3)*E(0, 0) + (x/6)*E(2, 4) + (np.conj(x)/6)*E(4, 2)
    m2 = (41/36)*np.eye(6) + (5/3)*E(0, 0) + (x/3)*E(2, 4) + (np.conj(x)/3)*E(4, 2)
    Zc = np.zeros((6, 6)); Zc[np.ix_([0, 3], [0, 3])] = np.array([[-4, 1], [1, 0]])/6; Zc[2, 2] = Zc[4, 4] = -1/6
    w, v = np.linalg.eigh(Zc); neg = w < -1e-12; Uc = v[:, neg]*np.sqrt(-w[neg])      # U = e Uc
    momU = [Uc.conj().T @ M @ Uc for M in (m0, m1, m2)]
    # border: G_O moments equal A moments on these vectors (they are orthogonal to the span of Z)
    ciso = lambda M: (2/6)*M[1, 1].real                     # theta phases drop out because e_1, e_5 moments are diagonal
    momC = [np.diag([ciso(M), r/6]) for M, r in zip((m0, m1, m2), (1.0, mu1, mu2))]
    return [np.real_if_close(X) for X in momU], momC, np.diag([2.0, 1.0])
def lam_bound(momU, momC, D, a, k=1, shift=1.0):
    mU = [momU[0]]; mC = [momC[0]]
    # convert raw moments X_m = U^T A^m U to shifted ones U^T (A - c)^m U, c = shift
    mU = [momU[0], momU[1] - shift*momU[0], momU[2] - 2*shift*momU[1] + shift**2*momU[0]]
    mC = [momC[0], momC[1] - shift*momC[0], momC[2] - 2*shift*momC[1] + shift**2*momC[0]]
    b1, _ = R2.bound(mU, a, k, shift, lambda Q, lam: np.linalg.eigvalsh(Q)[-1] < 1, 0.0)
    b2, _ = R2.bound(mC, b1, k, shift, lambda Q, lam: np.linalg.eigvalsh(D - lam*np.eye(2) - Q)[0] > 0, 0.0)
    return b1, b2
if __name__ == '__main__':
    mu1, mu2 = float(sys.argv[1]), float(sys.argv[2])
    for x in (1.0, np.exp(2j*np.pi/3)):
        mU, mC, D = limit_moments(x, mu1, mu2)
        for a in (0.22, 0.2546):
            print(f'chi3(2) = {np.round(x, 3)}, a = {a}: limit bounds lambda_min(G_O) >= {lam_bound(mU, mC, D, a)[0]:.4f}, lambda_min(G) >= {lam_bound(mU, mC, D, a)[1]:.4f}', flush=True)
    rng = np.random.default_rng(1); mU, mC, D = limit_moments(1.0, mu1, mu2)
    for eps in (0.002, 0.005, 0.01, 0.02):
        worst = 1
        for trial in range(20):
            def pert(X):
                H = rng.normal(size=X.shape) + 1j*rng.normal(size=X.shape)*(np.iscomplexobj(X)); H = (H + H.conj().T)/2
                return X + eps*H/np.linalg.norm(H, 2)
            pU = [pert(X) for X in mU]; pC = [pert(X) for X in mC]; pD = pert(D)
            worst = min(worst, lam_bound(pU, pC, pD, 0.22)[1])
        print(f'moments perturbed by operator norm {eps}: worst lambda_min(G) bound over 20 trials = {worst:.4f}', flush=True)
