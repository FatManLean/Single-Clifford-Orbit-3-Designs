"""Check m(chi) = const * chi(a) * G(chi psi3) G(chi psi3bar) / (G(chi psi6) G(chi psi6bar)) for generic chi.
Characters chi_j(g0^k) = e(jk/(p-1)); psi3 = chi_{(p-1)/3}, psi6 = chi_{(p-1)/6}.  The ratio m/pred should be C * e(j*la/(p-1))."""
import sys, numpy as np
from common import logs, gfun
for p in map(int, sys.argv[1:]):
    g0, E, L = logs(p); m1 = p - 1; k = np.arange(m1); gy = gfun(p)
    gh = np.fft.ifft(gy[E])*m1                               # gh[j] = sum_k g(g0^k) e(jk/m1)
    Gs = np.fft.ifft(np.exp(2j*np.pi*E/p))*m1/np.sqrt(p)     # G[j] = sum_k e(jk/m1) e(g0^k/p) / sqrt p
    h = m1//2; t3 = m1//3; t6 = m1//6; J = np.arange(m1)
    m = np.conj(gh)*gh[(J + h) % m1]/p
    pred = Gs[(J + t3) % m1]*Gs[(J - t3) % m1]/(Gs[(J + t6) % m1]*Gs[(J - t6) % m1])
    good = [j for j in range(m1) if all((a*j) % m1 for a in (1, 2, 3, 6)) and all(((j + s) % m1) for s in (t3, -t3, t6, -t6, h))]
    r = m[good]/pred[good]
    # fit r_j = C * e(j*la/m1): la from the phase step between consecutive good j
    ph = np.angle(r); best = None
    for la in range(m1):
        resid = np.angle(r*np.exp(-2j*np.pi*np.array(good)*la/m1)); spread = np.ptp(np.unwrap(resid))
        if best is None or spread < best[0]: best = (spread, la, np.exp(1j*resid.mean()))
    print(p, '|r| range', np.round([np.abs(r).min(), np.abs(r).max()], 9), '; best a = g0^%d -> a = %d, phase spread %.2e, C = %s' % (best[1], E[best[1]], best[0], np.round(best[2], 6)))
