"""Line tests at the 42 certificate centers from 4297 through 5011 with line_tests.py (no repository code).
Prints p, K, phase, number of tests, largest |V_s - 3p/(p+2)| after normalization, sqrt(p) times the distance from the
quartic phase, and sqrt(p) times the smallest amplitude.  Floating point, a cross-check of the exact verifier."""
import glob, json, os, time
import numpy as np
from line_tests import classes, isp, tests, HERE
D = os.path.join(HERE, '..', '..', 'Full_Support_1303_2503', 'certs')
want = [p for p in range(4297, 5023) if isp(p) and p % 3 == 1]; worst = 0
for p in want:
    t = time.time(); c = json.load(open(os.path.join(D, f'cert_{p}.json'))); assert c['p'] == p == len(c['X'])
    x = np.array([complex(*v) for v in c['X']]) / 2.0**c['K']; x /= np.linalg.norm(x)
    S = classes(p); assert len(S) == len(c['active']) == (p + 5)//6
    r = np.abs(tests(x, S) - 3*p/(p + 2)).max(); worst = max(worst, r); k = c['c']
    w = np.exp(-2j*np.pi*(k*np.array([pow(j, 4, p) for j in range(p)]) % p)/p)/np.sqrt(p)
    d = np.linalg.norm(x*np.exp(-1j*np.angle(np.vdot(w, x))) - w)*p**.5
    print(p, c['K'], k, len(S), '%.2e' % r, '%.4f' % d, '%.3f' % (abs(x).min()*p**.5), '%.1fs' % (time.time() - t), flush=True)
print(len(want), 'primes, largest residual %.2e' % worst)
