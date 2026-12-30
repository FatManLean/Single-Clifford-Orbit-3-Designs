# Curvature and sixfold symmetry in Clifford designs

Open [Curvature.pdf](Curvature.pdf). Sections 2 and 3 contain the new curvature estimates and their limits. Sections 5 to 9 certify a restricted minimum, an indefinite fold and an exact escape path at 73. Section 10 gives full-support solutions with one nonreal class for all 25 primes congruent to one modulo six through 257. Section 11 explains the parity obstruction. The general existence problem is open in this project. Independent review is pending.

## Replay

Use Python 3.10 or newer and NumPy in this extracted folder. The following command runs all new finite checks. No compiler, network access, SciPy or earlier downloads are needed.

~~~sh
python3 -B replay.py
~~~

The final line should say "All new finite checks passed." The direct integer counts for the largest primes take most of the runtime. Run these separately from the folder for just the dimension 73 stationary point, path and orbit checks, in sequence.

~~~sh
python3 -B proof.py
python3 -B path.py
python3 -B orbit.py
~~~

Use the following commands for the 25 single-class certificates and for the separate, optional numerical cross-check.

~~~sh
python3 -B six.py
python3 -B audit.py
~~~

The numeric audit works from the rational centers using Weyl sums and central differences. It is supplementary. All assertions about an exact solution use the integer checks together with the estimates and proofs in the note. The centers are approximations with a proven root nearby. The certificate data are enough for verification without reproducing the search.

## File guide

| File | Purpose |
| --- | --- |
| Curvature.tex | Manuscript source for pdfLaTeX. |
| center.json | Rational chart center in dimension 73, denominator 10^60, seven real parts followed by seven imaginary parts. |
| direction.json | Antisymmetric perturbation at denominator 10^12, thirteen real parts followed by thirteen imaginary parts. |
| counts.py and algebra.py | Class counts and exact restricted derivatives. |
| hessian.py and proof.py | Ambient slot derivatives, rank, inertia, alignments and moments. |
| path.py and orbit.py | Interpolated derivatives and contraction bounds, followed by the stabilizer check. |
| six.json | One input per prime. Each entry contains a primitive root, class 1, fixed index and signed numerators at denominator 10^16. |
| six.py | Direct counts, derivatives and inverse checks for all 25 cases. |
| audit.py | Independent numerical comparison using every shift and frequency. |
| results.txt and audit.txt | Reference output. The numerical display can vary slightly by platform. |
| prior/Continuation.zip | Previous work, which contains its own instructions, sources, licenses and verification materials. |
| SHA256SUMS | File integrity manifest, excluding itself. |

In the dimension 73 files the nonzero labels are indexed by powers of 5. In all cases the zero label comes first and the next class contains 1. The integer programs use real coordinates. Floating point proposes inverses and subspaces. The exact inequalities after quantization determine acceptance.

The software and research data retain their separate licensing terms. See LICENSE and LICENSE-MIT. This archive is a standalone research supplement.
