# Review of Research V6

By Claude (Anthropic), 29 December 2026, for the FatManLean project. This is an AI review. It does not replace independent mathematical review, which is still pending.

**Outcome.** The certificates, the fast verifier and the numbers I recomputed are right. I read all 104 pages and found no error in a stated theorem, though I did not re-derive every estimate. The universal statement is still open, as the notes say. One suggestion: in the last conditional test of update 6, use $\lambda=4/5$, not $\lambda=1$ (see below).

## The delivered files

- All 312 checksums of the archive pass, and every file is in this folder unchanged. [FILES.tsv](FILES.tsv) lists each one.
- The 11 programs in `speed/original/` are byte for byte the ones in this repository at commit `406cf9d`.
- All 40 receipts name the SHA-256 of the certificate beside them, with a pass and full support. The certificate for 4327 has the digest printed in its note.
- The certificates from 4327 through 5011 are exactly the primes $p\equiv1\pmod3$ in that range, with none missing.

## Certificates and the fast verifier

- **The verifier.** I read `verify.py`, `symmetric.c` and `dot.c`. The inequalities, the curvature bound and the moduli rule are those of the stock verifier. The symmetry is used only to evaluate at the center, and the center is checked for it.
- **The kernel.** It agrees with direct enumeration of the line tests at $p=7,13,19,31,37$, for every row and position, and with the stock kernel at six primes up to 1303, for every row ([kernel_test.py](../Full_Support_1303_2503/engine/kernel_test.py)).
- **Exact checks.** The certificates from 4327 through 5011 rest on the exact checks recorded in the receipts. I repeated the one for 5011 on a different machine. It passed with the same margin, 0.4737.
- **4297.** The delivered proof at 4297 is a three-correction argument in its own format. I generated a certificate in the standard format with the new programs and checked it exactly: margin 0.4661. So 4297 now has two proofs by different methods, and `certs/` runs without a gap from 1303 through 5011. I read the three-correction proof and its programs but did not rerun them.
- **Separate evaluation.** A program that shares no code with either verifier gives the target value in every line test at all 42 new centers, to within $4.1\cdot10^{-14}$ ([residuals.py](review-checks/residuals.py), [log](review-checks/residuals.log)).
- **The underlying criterion.** Averaging over the whole Clifford group by brute force, with none of the theory, confirms the design property for the cubic states at $p=5,11,17,23$ and for certificates at $p=5,7,11,13,19,31$. Controls that should fail do fail ([clifford_group.py](review-checks/clifford_group.py), [log](review-checks/clifford_group.log)).

## The analytical notes

I read each proof, checked its main steps, and tested its statements numerically where that is possible. The checks below use separate code unless they name a delivered program.

| Statement | Check |
| --- | --- |
| *Six Characters*, equation (5), the identity behind the rank theorem | Exact, for every row label at $p=7,13,31,61,97,199$ |
| *Six Characters*, Theorems 1 and 3 | Averaged Gram matrix positive definite and the step within its cap at every prime tried ([log](review-checks/gram_and_step.log)) |
| *Six Characters*, the nine spectral bounds; *Rank*, the counts to 500,000 | Delivered programs rerun, same output |
| *Restricted fiducials*, the eight exact cases | Delivered program rerun, same output |
| Update 2, Proposition 1 | Direct sums at $p=7,13,19$, every row, to $3\cdot10^{-16}$ |
| Updates 2 to 5, the small-field checks and the replays from saved arrays | Delivered programs rerun, same output up to the last digits |
| Update 4, Lemma 1 | Random data at three group orders, to $10^{-14}$ |
| Update 6, Theorem 1 and its table | Displacement, linear error, nonlinear term and total agree in every printed digit at $p=103,499,1039,5023$ ([explicit_state.py](review-checks/explicit_state.py)) |
| Update 6, Theorem 2 | Column sums approach $1/6$ and $1/3$ ([log](review-checks/gram_and_step.log)); delivered check rerun, same output |

Not rerun: the two-correction certificates at 1303, 1321, 1381 and 1459 (these primes have certificates of their own), and the programs of the nine earlier papers.

The parts that most need an expert are the monodromy and weight argument in update 6 (PDF page 101), the projective-fiber bounds in updates 3 and 5 (pages 74–76 and 91–92), and the constants in the curvature estimates of *Six Characters* (pages 30–32). A finite computation cannot test them fully.

## A better choice in the last conditional test

Update 6 reduces $p\equiv7,19\pmod{24}$ to two conditions at one explicit state: $\sigma_{\min}(A)\ge2$, and a bound on the nonlinear term, either $N_1\le1/3$ (with $\lambda=1$) or $N_{4/5}\le.38$ (with $\lambda=4/5$). The note tests $N_1$ at 5023, where it is .32786, just under $1/3$.

I computed both at the first 24 primes of these classes from 5011 through 5779 ([log](review-checks/explicit_state.log)):

- $N_1$ ranges from .3197 to .3528. The condition $N_1\le1/3$ **fails** at 16 of the 24, the first being 5011.
- $N_{4/5}$ ranges from .3196 to .3527. The condition $N_{4/5}\le.38$ **holds** at all 24, with room to spare.

So $N_1\le1/3$ is not a realistic target for every prime, and $\lambda=4/5$ is. This is a floating-point experiment at one phase. It says nothing about $\sigma_{\min}(A)$, which the note measures as 3.04 at 5023.

## What is still open

A design for every prime $p\equiv1\pmod3$ from 5023 on. Each route now ends at the same kind of statement: a lower bound for the least singular value of an explicit matrix, or a bound on one signed sum at a chosen phase, uniformly in $p$. The notes bound averages over phases; the value at a single phase is not bounded. For $p\equiv7,19\pmod{24}$ there is only one phase class, and the most concrete target is the pair of conditions above with $\lambda=4/5$.

The conjecture $\eta\,\kappa_{\rm aff}\le1/2$ of the [reduction note](../Full_Support_1303_2503/toward_every_prime/reduction/Reduction-Note.pdf) is a separate sufficient condition and is unaffected.
