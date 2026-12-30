# Exact projective 3-designs from a single Clifford orbit

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25695471.svg)](https://doi.org/10.5281/zenodo.25695471)

**One Clifford orbit suffices for every prime from 5 through 5022 and for every larger prime $p \equiv 2 \pmod 3$.** In each such dimension, start with a suitable pure state of one qudit and give each distinct ray in its Clifford orbit equal weight. The ensemble has exactly the same third moment as a Haar-random pure state.

[Infinite family and proof](PhaseDesigns.pdf) · [Lean proof for p ≡ 2 (mod 3)](Lean/README.md) · [Original certificate method](Prime-Orbits.pdf) · [55 additional certificates](witnesses_ext.json) · [22 more from 1009](witnesses_ext2_part1.json) · [229 exact certificates from 1303](Full_Support_1303_2503/README.md) · [The open cases](Every_Prime/README.md) · [Final status](Universal-Proof-Status.pdf) · [Run the checks](#replay-the-sparse-certificates)

**Project status (30 December 2026): work on this repository has stopped.** The [final status report](Universal-Proof-Status.pdf) records what is proved, what is proved in Lean, and exactly what a proof for every prime still needs.

**A complete computer-assisted proof for every prime from 5 through 5022:** 359 integer certificates checked by exact verifiers, and the analytic cubic construction for the 312 primes $p \equiv 2 \pmod 3$ not already certified (see the [table](#which-primes-are-covered)). **Research draft.** Independent mathematical review is pending. Among primes $p \ge 5$, the first case this project leaves open is **5023**. Existence for every prime remains an open goal.

**What changed on 30 December 2026**

- Astra's research notes [Transfer I, III, IV and V](Every_Prime/transfer/README.md) are archived with their scripts and logs, all rerun here. Transfer V gives, on paper, a directional version of the conditional theorem for $p \equiv 7, 19 \pmod{24}$ that starts at $p = 5023$: given its curvature input, existence follows from two inequalities at one explicit state. One passes in exact arithmetic at all 24 primes of these classes from 5011 through 5779; neither is proved for every prime, and the theorem is not in Lean. The [final status report](Universal-Proof-Status.pdf) explains where this fits.
- A [Lean 4 proof](Lean/README.md), checked with Mathlib, that for every prime $p \ge 5$ with $p \equiv 2 \pmod 3$ one explicit unit vector passes every line test of [Theorem 1](PhaseDesigns.pdf), with $p$ a variable. It uses only Lean's standard axioms. The criterion that turns the line tests into the 3-design property is the published one of Zhu et al., cited and not formalized.
- The existence step of [Toward every prime](Every_Prime/Every-Prime.pdf), page I7, is also [proved in Lean](Lean/README.md#local-existence-for-every-prime) for every prime: explicit bounds at one state give an exact fiducial. This is the first piece of a conditional theorem for $p \equiv 1 \pmod 3$.
- [Part K's Theorem 3](Lean/README.md#part-k-theorem-3), the six-column transfer test, is proved in Lean as well.
- The [conditional theorem for $p \equiv 7, 19 \pmod{24}$](Lean/README.md#the-conditional-theorem-for-p--7-19-mod-24) is assembled in Lean from pages I2, I7, K5 and K6, for the paper's own map $F$. It reduces existence at these primes to three open inequalities (Theorem 3's tests with the core bound, $N_{4/5} \le .38$ and $R \le 16/625$) and to inputs the paper proves that are not yet formalized, each a named hypothesis.
- Further inputs of that theorem are now proved in Lean: the quartic residual $F(w_c) = \delta\mathbf 1$, the derivative at $w_c$ in the paper's basis, $JJ^\top = 36\bar G$ for $p \equiv 3 \pmod 4$, the [Gram identity](Lean/README.md) expressing $\bar G$ through cubic point counts with Gauss sums and Dirichlet characters, and page I3's explicit correction $h_0$ with $F(w_c) + Jh_0 = (\delta/2)a$ and $\sqrt p\,\lVert h_0\rVert < 1/3$. At $h_0$ the linear hypothesis of Theorem 1 holds with constant 1.225 by counting rows, with no curve estimate, so [`exists_fiducial_h0`](Lean/README.md) needs neither Theorem 1 input, for $p \ge 15625$ (or $p \ge 8464$ with the transfer note's curvature). The curvature input is now proved in Lean at the center $w_c$ ($\lVert D^2F(w_c)\rVert \le 131\sqrt p$ on the horizontal space, with no Weil bound). Its extension to the surrounding ball is the next step. Astra's Transfer v2 Lean files are included: a certificate-to-zero framework, the cases $p = 2, 3$, and the reduction of all primes to a certificate for each split prime.

**What changed on 29 December 2026**

- 42 more primes, 4297 through 5011, with a [much faster generator and exact verifier](Full_Support_1303_2503/engine/README.md).
- [PhaseDesigns](PhaseDesigns.pdf) has a new Part III. It proves that the averaged derivative has full rank at every prime $p \equiv 1 \pmod 3$, and it lowers the error left after one explicit step from .958, .970, .981 to .927, .954, .971.
- A new paper, [Toward every prime](Every_Prime/Every-Prime.pdf), collects the tests that would settle the open cases and says which parts are proved. Its Part K proves the exact form of the Gram matrix behind the hardest remaining inequality, and turns the last condition at the explicit corrected state into quantities that can be computed. Parts L and M add a proposed proof that the spectrum of that matrix follows the predicted law, a new way to finish the existence argument, and the project's first [Lean 4 proof](Every_Prime/lean/README.md).

**Cite this work:** FatManLean (2026), *Exact projective 3-designs from a single Clifford orbit*, Zenodo, [doi.org/10.5281/zenodo.25695471](https://doi.org/10.5281/zenodo.25695471). This DOI always leads to the newest archived version. Version 1.0.0 (27 December 2026, every prime through 4296) has its own DOI, [10.5281/zenodo.25695472](https://doi.org/10.5281/zenodo.25695472). Everything, code included, is Apache 2.0; see [LICENSE](LICENSE).

## Which primes are covered?

The table counts each prime from 5 through 5022 once.

| Prime dimensions | Count | How the single orbit is obtained |
| --- | ---: | --- |
| 5 through 257, both residue classes | 53 | [Sparse certificates](witnesses.json) and a second set of [full-support certificates](Dense_Check/Second-Certificates.pdf) |
| 271 through 997 with $p \equiv 1 \pmod 3$ | 55 | [Additional sparse certificates](witnesses_ext.json) checked by [the extension verifier](verify_extension.py) |
| 1009 through 1297 with $p \equiv 1 \pmod 3$ | 22 | Second-extension certificates ([part 1](witnesses_ext2_part1.json), [part 2](witnesses_ext2_part2.json)) checked by [verify_extension2.py](verify_extension2.py) |
| 1303 through 4296 with $p \equiv 1 \pmod 3$ | 187 | [Full-support certificates](Full_Support_1303_2503/README.md) checked in exact arithmetic by [verify_exact.py](Full_Support_1303_2503/verify_exact.py) |
| 4297 through 5022 with $p \equiv 1 \pmod 3$ | 42 | Full-support certificates in the same folder, checked in exact arithmetic by the [fast verifier](Full_Support_1303_2503/engine/README.md) |
| Above 257 and below 5,023 with $p \equiv 2 \pmod 3$ | 312 | [Cubic construction](PhaseDesigns.pdf), Theorem 1 |
| **All primes from 5 through 5022** | **671** | **359 with integer certificates and 312 more by the analytic construction** |

The analytic theorem covers all 340 primes in its residue class in this range, including 28 of the original 53. The full-support data cover the original 53 again. Neither overlap increases the total.

## The infinite family

For every prime $p \ge 5$ with $p \equiv 2 \pmod 3$, [Theorem 1](PhaseDesigns.pdf) gives a single orbit. Its line-test computation is [checked in Lean 4](Lean/README.md) for all these primes at once. When $p \equiv 1 \pmod 3$, the same formula gives an exact equal mixture of three orbit measures, one from each cubic coset. The single-orbit results in this second class come from the certificates.

The cubic construction changes the amplitude at zero and fixes its size using the unique positive root of a cubic polynomial. When $p \equiv 2 \pmod 3$, every nonzero field element is a cube. A Clifford permutation therefore takes any choice of the nonzero cubic coefficient to any other. The average over coefficients reduces to one orbit. For comparison, [Zhu, Mao and Yi, §X.C, equations (223)–(224) of the PDF](https://arxiv.org/pdf/2410.13575v1#page=41) combine a stabilizer orbit and a magic orbit in this case.

**Part II** studies quartic phases for $p \equiv 1 \pmod 3$. It gives a first-order correction in two residue classes and a one-step reduction in the error norm for every prime in this family with $p \ge 1213$. **Part III** proves that the derivative, averaged over the phases, has full rank at every prime of the family, and proves the constants in that reduction. For $p \equiv 1 \pmod{24}$ it also gives full rank at every single phase when $p<256441$. Convergence to an exact single-orbit solution remains open. [Toward every prime](Every_Prime/README.md) lists sufficient tests. The most concrete one, for $p \equiv 7, 19 \pmod{24}$, asks for two inequalities at one state given by a formula. [Numerical evidence](Full_Support_1303_2503/README.md#toward-every-prime-numerical) up to $p=9973$ is in the full-support folder. A [conditional theorem](Full_Support_1303_2503/toward_every_prime/reduction/Reduction-Note.pdf) reduces every remaining prime to one affine-invariant Kantorovich inequality at the quartic (or quintic) phase. Its measured value falls like $1/\sqrt p$ in every residue class. It is not proved.

## Check the phase calculations

Run the commands from the repository root with Python 3.10 or later. Install NumPy in your Python environment if needed.

```sh
python3 -m pip install numpy
python3 -B PhaseChecks.py
```

[PhaseChecks.py](PhaseChecks.py) needs no external data. It checks polynomial coefficients by integer enumeration, tests the third-moment formula numerically, and checks constants and identities used in Part II. The last line should read `All comparisons passed`. The “failed pairs” count reports exceptions to a sufficient rank test. The comparison checks that two methods identify the same exceptions. These tests do not establish a proof for every prime.

## Extension to 55 additional primes

**Theorem B of the extension.** For each prime $p \equiv 1 \pmod 3$ from 271 through 997 there is a real unit vector with exactly $m+10$ nonzero coordinates, where $m=\lfloor p/6\rfloor+2$. Its Clifford orbit is an exact complex projective 3-design. The selected $m$ columns of the Jacobian are independent at the solution. The minimum support for these primes remains undetermined here.

**Computer-assisted proof.** Use the equations $F$ and the contraction argument of [Sections 3–4 of the original paper](Prime-Orbits.pdf). For each record, vary the $m$ active coordinates and fix the other ten on the support. At $p=997$ this means 168 equations on 168 variables and a support of size 178. Put $J=DF(y_0)$ at the center, $C$ equal to the scaled preconditioner in the record and $\rho=10^{-16}$. Use the maximum vector norm and the maximum absolute row sum for matrices.

The [verifier](verify_extension.py) first requires exactly the expected primes. For each record, [verify.py](verify.py) checks the support, the box and the inequalities in integer arithmetic. Across all 55 records, its upward-rounded bounds satisfy

$$
\|CF(y_0)\|\le 10^{-30},\qquad
\|I-CJ\|\le 10^{-28},\qquad
\|C\|H\rho\le 0.000023892105.
$$

Here $H$ bounds the absolute sum of Hessian entries in each equation as in Section 4. The first bound is below $\rho/4$ and the last two sum to less than $1/2$. Thus $y\mapsto y-CF(y)$ contracts the closed box of radius $\rho$ into itself. The bound $\|I-CJ\|<1$ makes both $CJ$ and $C$ invertible, so the fixed point solves $F=0$. The box preserves the support and the selected Jacobian remains invertible there. The orbit criterion gives the claim.

[Midpoint verification](midpoint.py) constructs a fresh preconditioner and proves contraction again. The [coefficient audit](audit.py) independently enumerates the sextic terms and compares every coefficient. These checks use the same mathematical criterion. The rounded centers alone are insufficient to prove existence.

## Second extension: 22 primes from 1009 through 1297

**Theorem C.** For each prime $p \equiv 1 \pmod 3$ from 1009 through 1297 there is a real unit vector with exactly $m+10$ nonzero coordinates, where $m=\lfloor p/6\rfloor+2$. Its Clifford orbit is an exact complex projective 3-design.

The records in [witnesses_ext2_part1.json](witnesses_ext2_part1.json) (1009 through 1153) and [witnesses_ext2_part2.json](witnesses_ext2_part2.json) (1171 through 1297) have the same format, support size, scaling and radius $\rho=10^{-16}$ as Theorem B, and the proof is the same. [verify_extension2.py](verify_extension2.py) requires exactly these 22 primes and runs [verify.py](verify.py), [midpoint.py](midpoint.py) and the [coefficient audit](audit.py) on each record. Across all 22 records the upward-rounded bounds satisfy

$$
\|CF(y_0)\|\le 7.8\cdot 10^{-24},\qquad
\|I-CJ\|\le 1.1\cdot 10^{-9},\qquad
\|C\|H\rho\le 0.0001385433.
$$

The first bound is below $\rho/4$ and the last two sum to less than $1/2$, so the contraction argument of Theorem B applies unchanged. These preconditioners are less polished than those of Theorem B, which only changes the size of the first two bounds. At $p=1297$ this means 218 equations on 218 variables and a support of size 228. The full output is in [extension2.txt](extension2.txt). This left $1303$ as the first open prime; the [full-support certificates](Full_Support_1303_2503/README.md) continue from there. The certificates do not give a proof for every prime.

[find_certificates.py](find_certificates.py) shows how the records were found (NumPy and SciPy, not needed for the proof). Each support is a random subset chosen by a seed, so the supports carry no structure, and each center is one point of a solution family of dimension $p-m$.

**Numerical diagnostics.** [diagnostics_ext.json](diagnostics_ext.json) and [diagnostics_ext.csv](diagnostics_ext.csv) record, for all 77 extension certificates from 271 through 1297, the support pattern, coefficient sizes, the singular values of the square and full Jacobians at the center, the float residual and the contraction margins. [diagnostics_ext-summary.txt](diagnostics_ext-summary.txt) fits each quantity to a power of $p$. Rerun with `python3 diagnostics_ext.py diagnostics_ext witnesses_ext.json witnesses_ext2_part1.json witnesses_ext2_part2.json --rows extension2.txt --seeds seeds_ext2.json` (NumPy and SciPy). These numbers are not part of the proof.

## Third extension: 229 primes from 1303 through 5011

**Theorem D.** For each prime $p \equiv 1 \pmod 3$ from 1303 through 5022, there is a unit vector, with all $p$ coordinates nonzero, whose Clifford orbit is an exact complex projective 3-design.

Each certificate in [Full_Support_1303_2503/certs](Full_Support_1303_2503/certs) gives an integer center near a Newton solution started at the quartic phase of Part II, and $n=(p+5)/6$ active real coordinates. [verify_exact.py](Full_Support_1303_2503/verify_exact.py), or the faster [engine/verify.py](Full_Support_1303_2503/engine/README.md) for even centers, computes the test values and the $n\times n$ Jacobian at the center **exactly**, by the Chinese remainder theorem over primes below $2^{50}$, and checks the same kind of contraction inequalities in rational arithmetic. Floating point only proposes the preconditioner. No rounding-error model is used. Across the 229 primes the margin below $1/2$ is between 0.3006 and 0.4996. At $p=5011$ this means 836 equations on 836 variables. The folder keeps its original name; the certificates from 2521 on were added after the first 77. The prime 4297 also has a [separate proof](Every_Prime/README.md#programs) by three explicit corrections. The [note](Full_Support_1303_2503/Full-Support-Certificates.pdf) gives the proof and the bounds behind the modular arithmetic.

From the folder `Full_Support_1303_2503` run `python3 -B direct_check.py` (seconds), `python3 -B engine/kernel_test.py` (under a minute) and `python3 -B engine/verify_all.py`. The last needs NumPy, GCC and a processor with AVX-512 IFMA, and takes about a day on two cores. Its last line should read `PASS 229 primes: 1303 to 5011; minimum margin 0.300683; all coordinates nonzero`. One prime alone: `python3 -B engine/verify.py certs/cert_4297.json`, or `python3 -B verify_exact.py certs/cert_1303.json`, which also runs on other processors by a slower portable path. These checks are separate from `replay.py`.

## Original certificates for 53 primes

[Original manuscript](Prime-Orbits.pdf) · [LaTeX source](Prime-Orbits.tex) · [Verification table](verification.txt) · [Full-support supplement](Dense_Check/Second-Certificates.pdf)

The one-qutrit case $p=3$ was already known. [Gross, Nezami and Walter, §6, equation (6.4)](https://arxiv.org/abs/1712.08628) give the fiducial family. See also [Zhu, Mao and Yi, §X.C, equations (225)–(228)](https://arxiv.org/pdf/2410.13575v1#page=42). Page 4 of [the original manuscript](Prime-Orbits.pdf) checks the one-qutrit specialization directly. All counts in the table start at 5.

The orbit criterion is equivalent to Proposition 6 of [Zhu, Mao and Yi](https://doi.org/10.1007/s00220-026-05583-8), *Communications in Mathematical Physics* **407**, article 242 (2026), with numbering from [arXiv v1](https://arxiv.org/abs/2410.13575v1). The original manuscript derives it in Weyl coordinates and supplies sparse certificates, local solution families and support bounds. The result concerns a state orbit. It does not imply a unitary 3-design for the entire group.

### Additional finite results

- Each certificate has a nonsingular Jacobian minor at the exact solution. The implicit function theorem gives a real family of dimension p − floor(p/6) − 2. Nearby solutions include full-support vectors with trivial projective Clifford stabilizer.
- The witnesses use floor(p/6) + 2 coordinates for p = 5 and for primes 13 through 257. At 7 and 11 they use four. The 257-dimensional certificate uses 44.
- Minimum computational support, including complex vectors, is 2 for 5 and 7, 4 for 11, 13 and 17, and 5 for 19 and 23. The two-coordinate example at 7, $(\sqrt2,1,0,\dots,0)/\sqrt3$, is analytic and separate from the regular four-coordinate witness. [two_coordinate_check.py](two_coordinate_check.py) checks every line test for it in exact arithmetic (standard library only). The paper gives a general support bound and rules out four coordinates for every prime at least 19.
- The odd-modulus Fourier identity alone does not establish the result for composite dimensions. The finite certificates do not settle a universal orbit bound. The proof is independent of the many-particle project. For two or more qudits, and for one system of squarefree composite dimension from 6 through 57, see [Multi-Qudit-Clifford-Orbit-Designs](https://github.com/FatManLean/Multi-Qudit-Clifford-Orbit-Designs).

## Replay the sparse certificates

Use Python 3.10 or later from the root of the complete repository. The sparse proofs need only the standard library. To verify **all 130** prime dimensions with integer certificates, run

~~~sh
python3 -B replay.py --extension
~~~

The command runs the original 53 certificates followed by the 55 and then the 22 additional ones. Its last line should read `PASS 130 distinct prime dimensions with integer certificates.` The extension is the longer step. It prints one row per completed prime.

To run only the extension, use `python3 -B verify_extension.py`. The last line should read `PASS 55 primes: 271 to 997`. For a short test of three primes (271, 277 and 283), use `python3 -B verify_extension.py witnesses_ext.json 271 283`. A range checks only the primes in that interval. For the second extension alone, use `python3 -B verify_extension2.py`. Its last line should read `PASS 22 primes: 1009 to 1297`.

For the **original 53** alone, run

```sh
python3 -B replay.py
```

On Windows use `py -3 -B replay.py` with a suitable Python version. The final line should read

```text
All checks passed for 53 primes from 5 through 257.
```

The runner checks [SHA256SUMS](SHA256SUMS), including all four witness files, every verification driver, the phase PDF, source and script, and the [full-support manifest](Dense_Check/SHA256SUMS). It runs the three sparse programs below in fresh interpreters and compares their output with the reference logs. Run the phase and full-support calculations separately. Text file digests use LF endings. Checksums detect accidental changes. They do not authenticate the source. To audit an edited version, run the programs separately. They read the witnesses directly and do not rely on logs or checksums.

| Command | What it checks | Output |
| --- | --- | --- |
| `python3 -B verify.py` | Exact integer contraction tests from collected sextics and stored preconditioners, and the support sizes stated above | [verification.txt](verification.txt) |
| `python3 -B midpoint.py` | Separate enumeration by doubled midpoints, product-rule derivatives and new preconditioners computed from scratch | [midpoint.txt](midpoint.txt) |
| `python3 -B audit.py` | Coefficient comparison, sparse examples, four-point exclusions at 19 and 23, Fourier checks, direct small-prime Weyl sums and two negative controls | [audit.txt](audit.txt) |

The first two programs each verify the existence inequalities. They share the same centers and mathematical reduction. The third is a cross-check. Running both programs checks the implementation. Independent mathematical review remains necessary.

## Full-support certificates and composite dimensions

The [supplement](Dense_Check/Second-Certificates.pdf) uses a second set of 53 real, full-support vectors. From the repository root run the following commands with the same Python installation.

~~~sh
python3 -B Dense_Check/compare_source.py
python3 -B Dense_Check/crosscheck.py
python3 -B Dense_Check/check_dense.py
~~~

The three checks cover input transcription, 30 directly evaluated sextic rows and the 53 exact contraction tests, respectively. See [Dense_Check](Dense_Check/README.md) for outputs and details. No external research archive is needed.

The [odd squarefree criterion](Dense_Check/mixed-tests.md) and the [optional dimension-49 numerical experiment](Dense_Check/hybrid49/README.md) are separate from the prime proofs. The dimension-49 experiment requires NumPy and a C compiler.

## Reading the certificates

The [original witnesses](witnesses.json), the [extension witnesses](witnesses_ext.json) and the second-extension witnesses ([part 1](witnesses_ext2_part1.json) and [part 2](witnesses_ext2_part2.json), split to stay under GitHub's upload limit) use the same format. Use a parser with arbitrary-precision integers. Converting the data through floating-point JSON software can destroy the certificates.

| Field | Meaning |
| --- | --- |
| `p` | Prime dimension |
| `support` | Ordered computational indices, numbered from zero |
| `center` | Real center numerators on that support, denominator 10^34. Other coordinates vanish |
| `active` | Ordered positions in the support array, numbered from zero, varied in the square system |
| `C` | Matrix of integer numerators, denominator 10^34. Columns follow increasing least ratio representatives with the norm equation last. Rows follow active positions |

The center generally does **not** solve the equations exactly. The proof identifies an exact root within 10^−16 in maximum coordinate norm with the other entries fixed. The rounded centers, supports, matrices, scales and logs in this release belong together. Earlier draft counts and inverse files are unnecessary.

The original [verification table](verification.txt) and the first eight columns of the extension output report dimension, support size, number of equations including normalization, collected monomial count excluding normalization, Hessian bound H, and three upward-rounded integer bounds. Multiply the last three columns by 10^−30, 10^−28 and 10^−12 respectively for motion, inverse defect and derivative variation. The original [midpoint log](midpoint.txt) reports p and H. Extension rows also show the midpoint H and the coefficient comparison. At 257 the second verifier recomputes a 44 by 44 preconditioner without reading any entry of C.

## Audit details for the original 53

For ordered input and output triples with equal sums and sums of squares and nonzero first shift a, divide the second shift by a to recover s. Equal sums determine the last shift. Equal sums of squares give the midpoint constraint after dividing by a. For zero first shift the line test requires identical triples. Then i + sj = (1 + s)k determines s unless j = k, which forces i = j = k. This gives a third enumeration of all 221,222 collected terms.

The direct small-prime check uses integer coefficient histograms in powers of a primitive pth root. For each pair orbit subtract its Haar target, then subtract the final coefficient from every bin using the vanishing sum of all p roots. The sum of absolute coefficients bounds the absolute error. For each orbit average at the rounded centers through 23 the bound is below 10^−27. Only the contraction arguments upgrade rounded data to existence.

The two negative controls perturb the first center and zero a preconditioner row in memory. They must fail the motion and derivative tests respectively. No data file is modified.

## Building the papers

All manuscripts include their LaTeX source. Use TeX Live with Latin Modern. Build in a separate copy so regenerated PDF metadata will not affect checksum verification. For the phase manuscript run

```sh
pdflatex -halt-on-error PhaseDesigns.tex
pdflatex -halt-on-error PhaseDesigns.tex
```

Use the same two passes for [Prime-Orbits.tex](Prime-Orbits.tex) from the root and [Second-Certificates.tex](Dense_Check/Second-Certificates.tex) from inside `Dense_Check`. Build [Every-Prime.tex](Every_Prime/Every-Prime.tex) the same way from inside `Every_Prime`. [Universal-Proof-Status.tex](Universal-Proof-Status.tex) uses `fontspec`, so build it with `xelatex` (two passes).

## Research contributions

FatManLean directed the project. The supplied extension credits Claude with the cubic construction (its Theorem A) and the 55 new certificates (its Theorem B). This repository includes those records unchanged. Claude also produced the 22 certificates of Theorem C and adapted verify_extension.py as verify_extension2.py. Claude produced the full-support certificates of Theorem D through 4273 and at 4297, their exact verifier and the numerical study toward every prime in [Full_Support_1303_2503](Full_Support_1303_2503/README.md), and addressed the floating-point concerns in ChatGPT's review of an earlier draft. ChatGPT (GPT-6 Astra) produced the 41 certificates from 4327 through 5011, the fast generator and verifier, the separate proof at 4297, Part III of the phase manuscript and the ten parts of [Toward every prime](Every_Prime/README.md). Claude [reviewed](Every_Prime/README.md#review) that work and merged it into this repository, and wrote the [Lean 4 proof](Lean/README.md) for $p \equiv 2 \pmod 3$. The extension's parameter is $u_{\mathrm{ext}}=p/(p+q)$ in the notation of [the phase manuscript](PhaseDesigns.pdf). Writing the earlier state as $\psi(x)=\sqrt{1-u_{\mathrm{ext}}}\,\mathbf{1}_{x=0}+i\sqrt{u_{\mathrm{ext}}/p}\,\exp(2\pi i x^3/p)$ gives $z_{1,q}=i\overline{\psi}$. Complex conjugation preserves the design property because it normalizes the Clifford group and fixes the Haar moment.

Claude also generated the full-support numerical inputs, selected variable indices and contributed the exploratory mixed tests. ChatGPT developed the derivation in the phase manuscript, the quartic analysis, the original sparse certificates, verification programs and manuscript drafts. ChatGPT adapted the extension driver to check coverage and integrated it into the replay command. See [submission notes](SUBMISSION.md) for the contribution record and review checklist.

## Reuse and release

Everything in this repository, including the papers, notes, data and code, is licensed under [Apache License 2.0](LICENSE). Anyone may use, copy, modify and distribute it for any purpose under the terms of that license, with credit. Suggested attribution: FatManLean (2026), Exact projective 3-designs from a single Clifford orbit, https://doi.org/10.5281/zenodo.25695471, Apache 2.0. The [arXiv checklist](SUBMISSION.md) covers author identification, AI disclosure, responsibility and endorsement.
