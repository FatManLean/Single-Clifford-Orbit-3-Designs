# One Clifford orbit in 53 prime dimensions

[Read the ten-page manuscript](Prime-Orbits.pdf) · [LaTeX source](Prime-Orbits.tex) · [Verification table](verification.txt)

**Research draft · 19 December 2026.** FatManLean directed the project. ChatGPT developed the arguments, programs and manuscript. Independent mathematical review is pending.

## One orbit in place of two

For one qudit of prime dimension $p \geq 5$ with $p \equiv 2 \pmod 3$, Zhu, Mao and Yi construct an exact projective 3-design by combining a stabilizer orbit and a magic orbit with chosen weights. **For every prime from 5 through 257, one Clifford orbit suffices.** A single real fiducial gives the Haar third moment with equal weights on its distinct orbit rays. This also covers the primes congruent to 1 modulo 3 in that interval. The two-orbit comparison concerns the specific construction in [arXiv v1, §X.C, equations (223)–(224)](https://arxiv.org/pdf/2410.13575v1#page=41).

The one-qutrit case $p=3$ was already known. [Gross, Nezami and Walter, §6, equation (6.4)](https://arxiv.org/abs/1712.08628) give the fiducial family. See also [Zhu, Mao and Yi, §X.C, equations (225)–(228)](https://arxiv.org/pdf/2410.13575v1#page=42). Page 4 of the manuscript checks the one-qutrit specialization directly. The count of 53 primes starts at 5.

The orbit criterion is equivalent to Proposition 6 of [Zhu, Mao and Yi](https://doi.org/10.1007/s00220-026-05583-8), *Communications in Mathematical Physics* **407**, article 242 (2026), with numbering from [arXiv v1](https://arxiv.org/abs/2410.13575v1). The paper derives it in Weyl coordinates and supplies sparse certificates, local solution families and support bounds. The result concerns a state orbit. It does not imply a unitary 3-design for the entire group.

## Results

- Each certificate has a nonsingular Jacobian minor at the exact solution. The implicit function theorem gives a real family of dimension p − floor(p/6) − 2. Nearby solutions include full-support vectors with trivial projective Clifford stabilizer.
- The witnesses use floor(p/6) + 2 coordinates for p = 5 and for primes 13 through 257. At 7 and 11 they use four. The 257-dimensional certificate uses 44.
- Minimum computational support, including complex vectors, is 2 for 5 and 7, 4 for 11, 13 and 17, and 5 for 19 and 23. The two-coordinate example at 7 is analytic and separate from the regular four-coordinate witness. The paper gives a general support bound and rules out four coordinates for every prime at least 19.
- The odd-modulus Fourier identity alone does not establish the result for composite dimensions. The finite certificates do not settle a universal orbit bound. The proof is independent of the many-particle project.

## Replay the sparse certificates

Extract the complete folder. Use Python 3.10 or later with the standard library. No network, package installation, compiler, GPU or optimizer is needed. From this directory run

```sh
python3 -B replay.py
```

On Windows use `py -3 -B replay.py` with a suitable Python version. The final line should read

```text
All checks passed for 53 primes from 5 through 257.
```

The runner checks both SHA-256 manifests, runs all three programs in fresh interpreters and compares their output with the included reference logs. The full-support tests run separately as described below. Text file digests use LF endings. Checksums detect accidental changes. They do not authenticate the source. To audit an edited version, run the programs separately. They read the witnesses directly and do not rely on logs or checksums.

| Command | What it checks | Output |
| --- | --- | --- |
| `python3 -B verify.py` | Exact integer contraction tests from collected sextics and stored preconditioners | [verification.txt](verification.txt) |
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

The [odd squarefree criterion](Dense_Check/mixed-tests.md) and the [optional dimension-49 numerical experiment](Dense_Check/hybrid49/README.md) are separate from the prime proofs. Only the experiment needs NumPy and a C compiler.

## Reading the certificates

[The data](witnesses.json) are the original sparse witnesses. Use a parser with arbitrary-precision integers. Converting the data through floating-point JSON software can destroy the certificates.

| Field | Meaning |
| --- | --- |
| `p` | Prime dimension |
| `support` | Ordered computational indices, numbered from zero |
| `center` | Real center numerators on that support, denominator 10^34. Other coordinates vanish |
| `active` | Ordered positions in the support array, numbered from zero, varied in the square system |
| `C` | Matrix of integer numerators, denominator 10^34. Columns follow increasing least ratio representatives with the norm equation last. Rows follow active positions |

The center generally does **not** solve the equations exactly. The proof identifies an exact root within 10^−16 in maximum coordinate norm with the other entries fixed. The rounded centers, supports, matrices, scales and logs in this release belong together. Earlier draft counts and inverse files are unnecessary.

The first log reports dimension, support size, number of equations including normalization, collected monomial count excluding normalization, Hessian bound H, and three upward-rounded integer bounds. Multiply the last three columns by 10^−30, 10^−28 and 10^−12 respectively for motion, inverse defect and derivative variation. The second log reports p and H. At 257 the second verifier recomputes a 44 by 44 preconditioner without reading any entry of C.

## Audit details

For ordered input and output triples with equal sums and sums of squares and nonzero first shift a, divide the second shift by a to recover s. Equal sums determine the last shift. Equal sums of squares give the midpoint constraint after dividing by a. For zero first shift the line test requires identical triples. Then i + sj = (1 + s)k determines s unless j = k, which forces i = j = k. This gives a third enumeration of all 221,222 collected terms.

The direct small-prime check uses integer coefficient histograms in powers of a primitive pth root. For each pair orbit subtract its Haar target, then subtract the final coefficient from every bin using the vanishing sum of all p roots. The sum of absolute coefficients bounds the absolute error. For each orbit average at the rounded centers through 23 the bound is below 10^−27. Only the contraction arguments upgrade rounded data to existence.

The two negative controls perturb the first center and zero a preconditioner row in memory. They must fail the motion and derivative tests respectively. No data file is modified.

## Building the papers

Both PDFs are included. In a copy, run pdflatex twice on each source from its own directory. Use a standard TeX Live installation with Latin Modern. Rebuilding can change PDF metadata, so retain the distributed files for checksum verification.

## Reuse and release

The Python and C programs use the [MIT License](LICENSE-MIT). The research data use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [LICENSE](LICENSE) for scope, exclusions and suggested attribution. The [arXiv checklist](SUBMISSION.md) covers author identification, AI disclosure, responsibility and endorsement.
