# Degree tests for single Clifford orbit designs

[Degree.pdf](Degree.pdf) is the main paper. This is a research draft with computer-assisted results, pending independent review. The universal single-orbit existence proof remains open.

## Main claims

- In dimension 19 an integer degree of −12 permits an arbitrary starting vector outside the four-dimensional real sixfold subspace to be corrected by adding a vector in that subspace.
- In dimensions 7, 13 and 19 fixed asymmetric real subspaces allow completion of every nonzero imaginary part before normalization. Section 3 gives a sufficient determinant sign condition for all split primes.
- Sections 6 and 7 exclude an origin change to the fifth-power phase in the stated prime classes.
- Sections 8 to 11 certify the six-entry phase family at 1039, 1051, 1063, 1069, 1087 and 1093. Combined with earlier work this covers all primes through 1109. These six certificates do not assume the degree condition.

## Replay

Use Python 3.10 or newer and NumPy. Run commands inside this extracted folder. For the degree, determinant and quintic checks use the following.

~~~sh
python3 -B replay.py --small
~~~

For all new finite proof checks use the following. It also needs g++ with C++20 and signed 128-bit integer support. The evaluator is compiled in a temporary directory.

~~~sh
python3 -B replay.py
~~~

For the large-prime certificates alone use the command below. Pass a prime such as 1039 to restrict the run to that case.

~~~sh
python3 -B check.py
~~~

The optional numerical comparison runs separately with the following command. Use --audit on replay.py to include it in a full run.

~~~sh
python3 -B audit.py
~~~

## Contents

| Files | Role |
| --- | --- |
| Degree.tex | Paper source for pdfLaTeX. |
| degree.py, slices.json, degree.txt | Exact polynomial interpolation check, Bernstein subdivision and reference face counts. Each asymmetric record holds a real slice matrix and output basis change. |
| sign.py, sign.txt | Exact determinant signs at 7 and 13 and modular nonsingularity at 19. At 19 the product sign uses the independent degree calculation. |
| quintic.py | Direct counts checking the analytic fifth-power argument in ten example primes. |
| centers.json | Each record contains a primitive root and signed numerators at denominator 2^60. The first coordinate is the singleton, followed by the cosets in exponent order and then the imaginary amplitude on the class of 1. |
| check.py, count.cpp, results.txt | Directed bounds and rational inequalities for all six large cases. Use the Python driver to supply validated input to the evaluator. |
| audit.py, audit.txt | Independent full Weyl grid evaluation at the rounded centers. This check uses floating point. |
| prior/Curvature.zip | Previous work and its earlier archives with their own notices and instructions. |
| SHA256SUMS | Integrity manifest excluding itself. |

The large centers are dyadic approximations. The fixed-point estimates prove nearby exact solutions. The proof does not depend on the random search that located the centers. Printed decimal diagnostics are for convenience. The current replay checks this supplement only.

Everything in this folder, programs included, is licensed under Apache 2.0; see LICENSE.
