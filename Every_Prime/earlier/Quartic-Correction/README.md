# Can the quartic state always be corrected?

Read [Quartic-Correction.pdf](Quartic-Correction.pdf) first. This research draft tests the proposed one-qudit Clifford orbit construction. It awaits independent mathematical review.

**The general existence question is unresolved.** In dimension 577, the fixed minimum-norm inverse fails the proposed ball test. The exact adaptive minimum-norm Newton sequence converges from the exact quartic starting state. A counterexample to the ball test does not imply divergence of the fixed iteration from its center.

There are five new complex existence certificates at 541, 547, 571, 577 and 601. Together with the earlier work they cover every prime through 601, plus every prime congruent to 2 modulo 3 beyond that range. The last five trials listed in experiment.txt use floating point only.

## Run the checks

Extract the archive, open the folder containing this README and run the following with Python 3.10 or newer.

~~~sh
python3 -B replay.py
~~~

This verifies the file hashes, then checks the integer inequalities from the stored rows with only the Python standard library. The rows themselves are inputs to this quick test. SHA-256 detects accidental changes and does not authenticate the source.

For a full proof replay, install g++ with C++17 support and the GMP development libraries including gmpxx. The following command compiles in a temporary directory, discards the saved row cache from that working copy and recomputes all eleven evaluations from the centers. This is the computationally expensive step.

~~~sh
python3 -B replay.py --recompute --jobs 4
~~~

For a separate comparison with the original Weyl sums, install NumPy and append --modular to either command. The modular comparison checks every row value and one directional derivative per row. Compare the numerical lines with [checks.txt](checks.txt). Use --part path or --part five to restrict the checks to the 577 analysis or the five separate existence certificates, respectively. No network access or numerical optimizer is needed for the proofs.

## How to inspect the evidence

| File under quartic/ | Purpose |
| --- | --- |
| failure.py and direction.json | Signed rational direction and endpoint for the fixed-map counterexample. The vector a has denominator 10¹⁵ and x has denominator 2⁵⁷. |
| adaptive.py and steps.json | Control of the exact first four Newton steps and the convergent tail. The four comparison centers have denominator 2⁵⁷. |
| verify.py, centers.json and results.txt | Separate contraction certificates for five more primes. Each center is specified by its numerator x, denominator D and selected real coordinates active. |
| arithmetic.py and complex_rows.cpp | Integer preconditioners and full or selected shared-coordinate derivatives from packed Gaussian-integer cyclic products. |
| audit.py | Independent comparison using Weyl sums over auxiliary finite fields. |
| rows.json.gz | Optional cache of the exact integer evaluations, in the format emitted by complex_rows.cpp. |

The coordinates are indexed by increasing distinct least nonnegative residues of fourth powers. Real parts come first. In the full gradient test a shared partial derivative is divided by its class size before use in the Euclidean Jacobian. The initial point and the first four steps are distinct from the independent existence certificate at 577. No uniqueness across those two constructions is claimed.

## Numerical work and references

The optional command below reproduces the numerical tests of the condition in Theorem A. It needs NumPy. Last digits can vary by platform. The last column is 224 times p times the minimum-norm step length divided by the smallest singular value at the tested iterate.

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B experiment.py
~~~

The optional discovery program quartic/search.py also uses SciPy. All certificate inputs are already supplied. The paper is typeset with pdfLaTeX from [Quartic-Correction.tex](Quartic-Correction.tex).

The prior/ folder contains the earlier manuscript and its unmodified verification package, including the 53-prime data from [FatManLean's repository](https://github.com/FatManLean/Single-Clifford-Orbit-3-Designs/tree/be94faa9bbb1348565289c967c9135f7405657ff). The present verifier adapts the earlier code. Everything here is under Apache 2.0; see LICENSE. The earlier package has its own instructions. Its files are unnecessary for running the new checks.

FatManLean directed the work. ChatGPT developed the mathematical arguments, programs and manuscript. Wolfram Language checked selected constants. The source paper and additional references are listed in the manuscript. Replaying the calculations is separate from independent mathematical review.
