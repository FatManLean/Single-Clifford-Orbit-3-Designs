"""Exact check of the two-coordinate fiducial at p = 7: x = (sqrt2, 1, 0, 0, 0, 0, 0)/sqrt3.
For every s in F_7 minus {0, -1}, sum over T_v of x_A1 x_A2 x_A3 x_B1 x_B2 x_B3 (x is real) must equal 3/(p+2) = 1/3,
where T_v = {(A, B) : B - A = a v, v.(A + B) = 0}, v = (1, s, -1-s) (the criterion of PhaseDesigns.pdf, P1).
A term with k indices equal to 0 is (sqrt2)^k / 27; the sum is written exactly as a + b sqrt2 with rational a, b.
Standard library only.  Expected last line: PASS two-coordinate fiducial at p = 7"""
from fractions import Fraction as Fr
p = 7
ok = True
for s in range(1, p - 1):
    v = (1, s, (-1 - s) % p); rat = irr = Fr(0); count = 0
    for a in range(p):
        for A1 in range(p):
            for A2 in range(p):
                A3 = (-(2*(v[0]*A1 + v[1]*A2) + a*(v[0]**2 + v[1]**2 + v[2]**2))) * pow(2*v[2], -1, p) % p
                A = (A1, A2, A3); B = tuple((A[j] + a*v[j]) % p for j in range(3)); count += 1
                idx = A + B
                if all(i in (0, 1) for i in idx):
                    k = idx.count(0); val = Fr(2**(k // 2), 27)
                    if k % 2: irr += val
                    else: rat += val
    assert count == p**3
    print(f's={s}: {rat} + {irr} sqrt2')
    ok &= (rat == Fr(3, p + 2) and irr == 0)
print('PASS two-coordinate fiducial at p = 7' if ok else 'FAIL')
