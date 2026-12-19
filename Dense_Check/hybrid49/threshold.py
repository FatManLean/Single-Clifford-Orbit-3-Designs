"""When can a single orbit be a REGULAR solution?  At a single-orbit solution the derivative of
psi -> (orbit equations) has rank at most 2d-2 (radial and phase directions are in the kernel), so a regular
single orbit needs m = M(d)-1 <= 2d-2, i.e. M(d) <= 2d-1.  For J orbits: M(d) <= J(2d-1).
M(d) = (1/36) sum_{c,c'} |c||c'| prod_{q||d} h_q(c,c') with local tables h_q (classes e, (12), (123)).
Local tables: computed ones (htables_*.json, sampling method), and for primes p >= 5 not computed the formula
h_p = [[2p+1, 1, e], [1, 3, 1], [e, 1, p+(1+e)/2]], e = 3 if p = 1 mod 3, e = -1 if p = 2 mod 3
(verified for every prime 5 <= p <= 43; marked CONJ where used)."""
import json, glob, sys
from math import prod
T = {}
for f in glob.glob('htables_*.json'):
    for q, t in json.load(open(f)).items(): T[int(q)] = t
SZ = {'e': 1, 't': 3, 'c': 2}
def factor(n):
    out = []; p = 2
    while p * p <= n:
        if n % p == 0:
            k = 0
            while n % p == 0: n //= p; k += 1
            out.append((p, k))
        p += 1
    if n > 1: out.append((n, 1))
    return out
def table(p, k):
    q = p ** k
    if q in T: return T[q], False
    if k == 1 and p >= 5:
        e = 3 if p % 3 == 1 else -1
        return {'ee': 2 * p + 1, 'et': 1, 'ec': e, 'te': 1, 'tt': 3, 'tc': 1, 'ce': e, 'ct': 1, 'cc': p + (1 + e) // 2}, True
    return None, False
def M(d):
    tabs = []; conj = False
    for p, k in factor(d):
        t, c = table(p, k)
        if t is None: return None, None
        tabs.append(t); conj |= c
    tot = sum(SZ[a] * SZ[b] * prod(t[a + b] for t in tabs) for a in 'etc' for b in 'etc')
    assert tot % 36 == 0
    return tot // 36, conj
def gamma(d): return prod(k + 1 + k / p for p, k in factor(d))
if __name__ == '__main__':
    # consistency with the numerical-rank values for d <= 40
    known = {2:1,3:2,4:3,5:2,6:3,7:3,8:5,9:5,10:4,11:3,12:9,13:4,14:5,15:7,16:10,17:4,18:10,19:5,20:11,21:10,22:7,23:5,24:19,25:8,26:8,27:11,28:15,29:6,30:18,31:7}
    for d, m in known.items():
        assert M(d)[0] == m, (d, M(d), m)
    print('factorized formula reproduces the numerical-rank M(d) for all d <= 31')
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 100000
    first = None; viol = []; skipped = 0; conjused = 0
    for d in range(2, N + 1):
        m, conj = M(d)
        if m is None: skipped += 1; continue
        conjused += bool(conj)
        if m > 2 * d - 1:
            viol.append(d)
            if first is None: first = d
    print('d <= %d: %d values skipped (prime power factor without a table), %d used the prime formula' % (N, skipped, conjused))
    print('number of d <= %d with M(d) > 2d-1 (no regular single orbit possible): %d' % (N, len(viol)))
    print('smallest such d: %s' % first)
    for d in viol[:25]:
        m, conj = M(d)
        print('  d=%-6d %-22s M=%-6d 2d-1=%-6d M/(2d-1)=%.3f gamma=%.1f M/(d*gamma/36)=%.3f%s' %
              (d, '*'.join('%d^%d' % (p, k) if k > 1 else str(p) for p, k in factor(d)), m, 2 * d - 1, m / (2 * d - 1), gamma(d), 36 * m / (d * gamma(d)), ' CONJ' if conj else ''))
    # skipped d below the first violator?
    sk = [d for d in range(2, (first or N) + 1) if M(d)[0] is None]
    print('d below the first violator lacking a local table: %d (largest prime-power factors involved: %s)' % (len(sk), sorted({max(p ** k for p, k in factor(d)) for d in sk})[:12]))
    # J_reg growth along primorials and highly composite numbers
    print('\nRegular-solution lower bound J >= M/(2d-1) along products of the first primes:')
    d = 1
    for p in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]:
        d *= p; m, conj = M(d)
        print('  d=%-20d M=%-14d M/(2d-1)=%-9.3f gamma=%.1f%s' % (d, m, m / (2 * d - 1), gamma(d), ' CONJ' if conj else ''))
