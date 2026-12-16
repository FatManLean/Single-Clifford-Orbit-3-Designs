# Exact check of 53 full-support Clifford orbit candidates

**Supplementary research note, 16 December 2026.** The vectors and coordinate selections come from Claude's archive supplied by FatManLean. ChatGPT wrote this separate verification. The exact result concerns the finite list of primes. It neither certifies the archive's composite candidates nor proves a universal orbit bound.

## Reproduce

Use Python 3.10 or later in this directory. Only the standard library is needed.

~~~sh
python3 -B crosscheck.py
python3 -B check_dense.py
~~~

An optional positive integer after the second command specifies the number of worker processes. The default is two. The run can take several minutes. The last line should be **PASS 53**. Each prime is printed only after it passes. The file results.txt contains reference output, which the verifier never reads.

The separate direct sum in crosscheck.py verifies the integer residuals and selected Jacobian entries for all 30 sextic rows through prime 31. The main check uses convolution for efficiency.

## Data and scope

The coordinates in centers.json are exact dyadic rational representations of the binary64 vectors in the archive's astra/prime_solutions directory. The text and NumPy copies agreed at binary64 precision in all 53 cases. For each record, divide x by D componentwise to obtain the center. The selected zero-based columns are the variables field from astra/prime_certificates_5_257.json. No floating-point certificate, singular value, precomputed inverse, or library trigonometric accuracy assumption enters the proof.

The optional script compare_source.py reads the original ZIP with Python's standard library, compares every stored number with its exact binary64 rational value, and checks the selected columns. It does not execute code from the ZIP. The ZIP is not needed to verify existence.

The main reference is [One Clifford orbit in 53 prime dimensions](https://github.com/FatManLean/Single-Clifford-Orbit-3-Designs/blob/main/Prime-Orbits.pdf), equations (1) through (5). See also [Zhu, Mao and Yi, Proposition 6](https://arxiv.org/html/2410.13575v1). This supplement uses different vectors from the sparse witnesses in the main paper. It supplies a second set of existence certificates. The sparse support and minimum-support assertions in the paper have separate arguments.

## What the calculation proves

For each listed prime $p$, write $m=\lfloor p/6\rfloor+2$. The center is $x/D$ in $\mathbb R^p$. Fix the unselected coordinates and vary the $m$ listed coordinates in a closed maximum-norm box of radius $\rho=10^{-12}$. Every center coordinate has absolute value greater than $\rho$, so every point of the box has full support.

For the ratio representatives of the paper let $F_s=(p+2)R_s-3$, with the normalization equation $\|z\|_2^2-1$ last. This is equivalent at a zero to the normalized system in Claude's archive. The paper proves that a zero gives the required single-orbit complex projective 3-design.

### Evaluation by cyclic convolution

For shift $a$ and each of $u=1,s,-1-s$, place $x_i x_{i+ua}$ at residue $u(2i+ua)$, with indices modulo $p$. This is a permutation of positions since $2u$ is nonzero. In equation (4) the three residues sum to zero. Thus the weighted sum for fixed $a$ is the coefficient at zero of a cyclic convolution of three integer arrays. The contributions of $a$ and $-a$ coincide by reversing each pair. For a derivative in coordinate $j$, differentiate one of the three arrays at a time. The two contributions there have $i=j$ and $i=j-ua$ and are counted separately even if equal. The complementary two slots supply their convolution evaluated at the negated residue.

To multiply two arrays $A,B$, add $O=D^2$ to each entry. All shifted entries are in $[0,2O)$ by the coordinate check. Encode the arrays as digits of two integers in base $b$, the smallest power of 256 greater than $4pO^2$. Each cyclic product digit is at most $p(2O-1)^2 < b-1$, so multiplication modulo $b^p-1$ gives the cyclic convolution without carries or an ambiguous all-maximal digit string. Subtract $O(\sum A+\sum B+pO)$ from each output digit. This restores the signed convolution exactly. The program evaluates $D^6 F$ and $D^5 J$ where $J$ is the selected Jacobian.

### Derivative bound throughout the box

The verifier checks $\|x/D\|_2^2\le1.01$ and $m\rho\le0.01$. Thus $\|z\|_2\le\sqrt{1.01}+0.01<1.02$ and $\|z\|_2^4<2$. In particular the following bound avoids a very large count of dense monomials.

For two vectors $v,w$, let $f_{v,w}(u)=v^\dagger D_u w$. By unitarity and orthogonality of the displacement basis,

$$
\max_u |f_{v,w}(u)|\le\|v\|_2\|w\|_2,\qquad
\sum_u |f_{v,w}(u)|^2=p\|v\|_2^2\|w\|_2^2.
$$

The second statement follows by expanding the rank-one matrix $wv^\dagger$ in that basis. Multiplication by any of the three line coefficients permutes the labels. Bound one factor of the line sum by its maximum, apply Cauchy–Schwarz to the other two and divide by $p$. The six-slot multilinear version of $R_s$ on real vectors is bounded by the product of the six Euclidean norms. This argument also underlies the curvature estimate in Claude's note.

Differentiating in two directions gives 30 ordered choices of slots. For directions of maximum norm at most one, restricted to $m$ coordinates, each Euclidean norm is at most $\sqrt m$. Each row's second differential is therefore bounded by $H=60m(p+2)$ in those directions. This also bounds the normalization row, which needs only $2m$. Integration along a line segment gives $\|DF(y)-J\|_\infty\le H\rho$ for the induced maximum row-sum norm.

### Existence by contraction

Integer elimination chooses a matrix $C$ at denominator $W=10^{32}$. No assumption about its accuracy is used. Exact products verify

$$
\|CF(y_0)\|_\infty<\rho/4,\qquad
\|I-CJ\|_\infty+\|C\|_\infty H\rho<1/2 .
$$

The last two output columns bound these two left sides, rounded upward in units of $10^{-18}$ and $10^{-9}$ respectively. The map $y\mapsto y-CF(y)$ is a strict contraction, taking the closed box into itself because the center motion plus half the radius is less than the radius. The defect bound implies $CJ$ is invertible and hence $C$ is invertible. The fixed point solves $F=0$ exactly. Its selected Jacobian is nonsingular by the same bound. This proves an exact full-support real solution within maximum distance $10^{-12}$ of each supplied center.

## Other material

- [Second-Certificates.pdf](Second-Certificates.pdf) is the two-page mathematical supplement. The editable source is included.
- [mixed-tests.md](mixed-tests.md) gives a proof of the mixed-test criterion for odd squarefree dimensions. That statement concerns completeness of a test family only.
- To check provenance separately, run `python3 -B compare_source.py path/to/one_particle_research_v2.zip`. The script expects the exact original archive. The data alone suffice for the mathematical proof.
