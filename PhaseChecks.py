"""Reproduce checks for Cubic and quartic phases for Clifford orbit 3-designs.

Run with Python 3.10+ and NumPy. No network or input files are needed.
The rational and modular sections use exact arithmetic. The comparisons of
the analytic identities are floating-point diagnostics and cannot certify a
uniform sign. The Weyl derivative and leading pairs are adapted from the
FatManLean project (continuation.py and rank/curves.py).
"""
# MIT License
# 
# Copyright (c) 2026 FatManLean
# 
# Permission is hereby granted, free of charge, to any person obtaining a copy
# of this software and associated documentation files (the "Software"), to deal
# in the Software without restriction, including without limitation the rights
# to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
# copies of the Software, and to permit persons to whom the Software is
# furnished to do so, subject to the following conditions:
# 
# The above copyright notice and this permission notice shall be included in all
# copies or substantial portions of the Software.
# 
# THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
# IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
# FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
# AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
# LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
# OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
# SOFTWARE.

import os
os.environ['OPENBLAS_NUM_THREADS'] = '1'
if not __debug__:
    raise RuntimeError("Run with assertions enabled")

# Sections 4-6 and Appendix A7. Square roots rounded up throughout.
from fractions import Fraction as R
from math import isqrt
def sqrt(t):
  t=R(t)*10**36
  return R(isqrt(t.numerator//t.denominator)+1,10**18)
p=R(1213)
x=sqrt((p+5)/(6*p))
A=6*sqrt(1+R(50)/6)+9*sqrt(2+R(26)/6)+18/(p+2)*sqrt(R(1)/6)
B=30+30*sqrt(1/p)
Q=sqrt(A*A+B*B)
eps=R('1.637')
r=R('.062')
assert Q<R('51.31')
assert Q+x*(32*r+4*r*r+6*r**3/34+2*r**4/1213)<54
assert x*4<eps
# Section 4, equation (3). The eigenvalue bound decreases for p >= 1213.
b_p = 2*sqrt(R(1,6))*(1+sqrt(1/p))
gram_bound = 2+R(1,6)+sqrt(R(1,36)+b_p*b_p)+1/(p-1)
assert gram_bound < R('3.024')
# Use exact L_d in eta. Only the displayed L_d column is rounded up.
for d, shown, umax, gain, ratio in [
        (1, '108.87', '.060', '.0420', '.958'),
        (2, '217.73', '.062', '.0304', '.970'),
        (4, '435.46', '.056', '.0195', '.981')]:
    L = 36*d*R('3.024')
    assert R(shown)-R(1,100) < L <= R(shown)
    eta = 1/(L+2*54*eps)
    assert sqrt(L)*eps*eta < R(umax) <= r
    assert 12*eta > R(gain) and 1-R(gain) <= R(ratio)
    print(d,float(eta),float(12*eta))
print('OK')
for h,d,r,s,l0,l1 in [(16,1,'.06','5.576','5.045','4.377'),(32,2,'.05','4.477','4.240','3.631'),(80,4,'.04','4.338','3.366','2.897')]:
 r=R(r)
 x=R(1,34*h)
 A=sqrt((6*sqrt(1+50*x)+9*sqrt(2+26*x)+R('.002'))**2+(30+R(30,34))**2)
 assert 18*sqrt(x)/(p+2)<R('.002')
 assert 4*sqrt(x)/r+A*r+sqrt(x)*(32*r**2+4*r**3+6*r**4/34+2*r**5/1213)<R(l0)<R(s)
 assert 2*A*r+sqrt(x)*(96*r**2+16*r**3+30*r**4/34+12*r**5/1213)<R(l1)<R(s)
 assert R(s)**2<36*(1-(R('2.18')+12*(d-1))/h)
print('Appendix OK')
import numpy as np
from math import isqrt
from itertools import permutations

def prime(p):
 return p >= 2 and all(p % k for k in range(2,isqrt(p)+1))

def reps(p):
 seen=set()
 for s in range(1,p-1):
  if s in seen:continue
  seen.update(b*pow(a,-1,p)%p for a,b,c in permutations((1,s,-1-s)))
  yield s
def system(z):
 p=len(z); x=np.arange(p)
 a=x[:,None]; b=x[None,:]
 h=(p+1)//2
 zc=z.conj()[(a+b)%p]
 ph=np.exp((2j*np.pi/p)*(a*b*h%p))
 f=np.fft.ifft(zc*z[None,:],axis=1)*ph*p
 def fc(c):
  return f[(a*c)%p,(b*c)%p]
 R=[]; G=[]
 for s in reps(p):
  u=p-1-s
  si=pow(s,-1,p); ui=pow(u,-1,p)
  g=fc(s)*fc(u)+fc(si)*fc(u*si%p)+fc(ui)*fc(s*ui%p)
  R.append((g*f).sum().real/3)
  G.append((2*p*np.fft.ifft(g*ph,axis=1)*zc).sum(axis=0))
 n=np.linalg.norm(z)**2
 G=np.array(G)-6*3*p/(p+2)*n**2*z.conj()
 return np.array(R)-3*p/(p+2)*n**3, np.column_stack([G.real,-G.imag])

def test(ok, subject):
    if not ok:
        raise ArithmeticError(subject)
def coefficients(p):
    # Return the leading pairs, up to nonzero factors common to each
    # block and a common scaling of the two columns within a pair.
    r=(p-1)//6
    F=[1]
    for j in range(1,p): F.append(F[-1]*j%p)
    I=[pow(x,-1,p) for x in F]
    def pair(l,k):
        f=p-1-l-k*2*r
        A=B=0
        for q in (p-1-3*l//2,(p-1)//2-3*l//2):
            if 0<=q<=f:
                t=(-1 if q%2 else 1)*F[f]*I[q]*I[f-q]%p
                A+=t
                B+=t*q
        return A%p,B*pow(f*(3*l+1)*(3*l+2),-1,p)%p
    return pair

def condition(p):
    a=(p-1)//12
    test(p%24==1,'class')
    pair=coefficients(p)
    failed=[]
    for j in range(3*a//2):
        x,y=pair(2*j,0)
        z,t=pair(2*j+(2*a if 2*j<a else -a),1)
        if (x*t-y*z)%p==0:failed.append(j)
    return failed

def pair_check(p):
    a=(p-1)//12
    t=1
    fail=[]
    for j in range(3*a//2):
        n,d=(-(6*j+1)*(16*j+5),2*(3*j+1)*(8*j+1)) if j<a//2 else ((6*j+1)*(16*j+5),2*(3*j+1)*(16*j+11))
        if (t*d-n)%p==0:fail.append(j)
        t=t*(3*j+1)*(3*j+2)*4*pow((6*j+1)*(6*j+5),-1,p)%p
    h=condition(p)
    if fail!=h:print('ERROR',p,fail,h);raise AssertionError
    return len(fail)
from collections import Counter

def identity_check(p):
    """Compare direct Weyl derivatives, plane sums, and the root counts."""
    rows = list(reps(p))
    x = np.arange(p, dtype=np.int64)
    y = x[:, None]
    psi = np.exp(2j * np.pi / p * (x * pow(6, -1, p) % p))
    B, counts, planes = [], [], []
    cubic = np.bincount(x*(x-1)**2 % p, minlength=p)
    for s in rows:
        U, V = (s*s+s+1) % p, (-s*(s+1)) % p
        P = (1+(x**3-U*x)*pow(V,-1,p)) % p
        hist = np.bincount(P, minlength=p)
        assert hist[2] == hist[0] == 3 - int(s == 1)
        # The z = 1 column has two extra roots precisely for nonzero squares.
        if U:
            chi2 = 1 if pow(U, (p-1)//2, p) == 1 else -1
            assert hist[1]-1 == 1+chi2
            T = U**3 * pow(V,-2,p) % p
            assert np.all(hist[x!=1] == cubic[(x[x!=1]-1)**2*pow(T,-1,p) % p])
        else:
            assert hist[1] == 1
        counts.append(hist)
        Q = (-V*x*y*(x+y)) % p
        h = ((s+2)*x + (1+2*s)*y) % p
        fibers = np.bincount((p*Q+h).ravel(), minlength=p*p).reshape(p,p)[1:]
        B.append(fibers @ psi)
        if p in (13,37,61,73,97,109,193):
            planes.append(fibers)
    B = np.array(B)
    counts = np.array(counts)
    r = (p-1)//6
    column = counts[:,1]-1
    assert 2*np.count_nonzero(column) <= r
    assert column @ column <= 2*r
    D = counts[:,1:] - counts[:,1:].mean(axis=1)[:,None]
    b = 2-p*(counts[:,0] == 2).astype(float)
    L = np.column_stack([D/np.sqrt(p), b/(p*np.sqrt(p-1))])
    coeff = np.zeros(p)
    coeff[1], coeff[-1] = np.sqrt(p)/2, -p/(2*np.sqrt(p-1))
    assert np.max(abs(L @ coeff-1)) < 1e-11
    G = L @ L.T
    from_sums = B @ B.conj().T/p**2
    seen, grams = set(), []
    for c in range(1,p):
        if c in seen:
            continue
        seen.update(sign*c*pow(i,4,p) % p for i in range(1,p) for sign in [-1,1])
        w = psi[-6*c*(x**4 % p) % p]/np.sqrt(p)
        f,j = system(w)
        for v in (w, 1j*w):
            vreal = np.r_[v.real,v.imag]
            j -= np.outer(j @ vreal, vreal)
        grams.append(j @ j.T/36)
    err = max(np.max(abs(G-from_sums)),np.max(abs(G-np.mean(grams,axis=0))))
    assert err < 1e-10
    ray_error = 0.
    if planes:
        M = np.array(planes)
        t = next(g for g in range(2,p) if len({pow(g,j,p) for j in range(p-1)}) == p-1)
        z = np.zeros(p,complex)
        for j in range(p-1):
            z[pow(t,j,p)] = (1j)**j
        for k in ([1,2,3] if p%8 == 1 else [2]):
            char = z**k
            S = np.einsum('iqk,jqk,q->ij',M,np.roll(M,1,axis=2),char[1:],optimize=True)
            F = (B*char[1:]) @ B.conj().T
            ray_error = max(ray_error, np.max(abs(F-S*(psi @ char**3))) / p**1.5)
            assert np.max(abs(S)) <= 12*p
        assert ray_error < 1e-9
    print('p',p,'Gram discrepancy',float(err),'surface discrepancy',
          float(ray_error) if planes else 'not tested',flush=True)

# The cubic construction. First use integer counts for the polynomial in q.
# A and B are triples. The unreduced third power sum selects the integer
# weights for the average over nonzero phase coefficients.
from math import comb

def check_polynomial(p):
    a, i, j = np.indices((p, p, p), dtype=np.int64)
    for s in range(1, p-1):
        k = (i+s*j+(1+s+s*s)*a)*pow(s+1,-1,p) % p
        left = (i,j,k)
        right = ((i+a)%p,(j+s*a)%p,(k-(s+1)*a)%p)
        delta = sum(x**3-y**3 for x,y in zip(right,left)) % p
        weights = np.where(delta == 0, p-1, -1)
        na = sum((x == 0).astype(int) for x in left)
        nb = sum((y == 0).astype(int) for y in right)
        coeff = [0]*7
        for u in range(4):
            for v in range(4):
                m = int(weights[(na == u) & (nb == v)].sum())
                for h in range(u+1):
                    for k in range(v+1):
                        coeff[h+k] += m * comb(u,h) * comb(v,k) * (-1)**k
        # The list is in powers of i*sqrt(q), with the average scaled by p-1.
        assert coeff == [(p-1)*c for c in (2*p*p,0,-9*p,0,3,0,-1)], (p,s,coeff)

def cubic_formula_check(p):
    # Numerical cross-check by Weyl operators, independent of the triples.
    lo, hi = 0., float(p)
    for _ in range(75):
        q = (lo+hi)/2
        if (p-1)*q**3-6*(p-1)*q**2+18*p*q-p*p*(p-4)>0:
            hi=q
        else:
            lo=q
    j=np.arange(p,dtype=np.int64)
    vals=[]
    classes=set()
    for c in range(1,p):
        if c in classes:
            continue
        classes.update(c*pow(t,3,p)%p for t in range(1,p))
        z=np.exp((-2j*np.pi/p)*((c*j**3)%p))
        z[0]+=1j*np.sqrt(q)
        z/=np.sqrt(p+q)
        vals.append(system(z)[0])
    assert len(vals)==(1 if p%3==2 else 3)
    err=float(np.max(np.abs(np.mean(vals,axis=0))))
    assert err < 1e-9
    print('Cubic phase',p,'orbits averaged',len(vals),'maximum residual',err)

for p in (5,7,11,13,17,19,23,29,31,37,41,43):
    check_polynomial(p)
print('Integer cubic coefficients passed in 12 prime dimensions')
for p in (5,7,11,13,17,19,23,29,31,37,41,43,263,269):
    cubic_formula_check(p)

for p in (7,13,19,31,37,43,61,67,73,79,97,103,109,127,193,277,331,409,433,577):
    identity_check(p)
results = Counter(pair_check(p) for p in range(25,30000,24) if prime(p))
print('Number of failed pairs -> number of primes',results)
assert results == {0:343,1:40,2:2}
print('All comparisons passed')
