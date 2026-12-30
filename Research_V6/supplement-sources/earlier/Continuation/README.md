# Can a singular point stop the quartic correction?

[Continuation.pdf](Continuation.pdf) is the main paper. Read Sections 2 and 3 for the explicit singular states in dimensions 13 and 7, Section 4 for the necessary curvature condition, and Sections 6 to 11 for the 41 computer-assisted path proofs. Independent mathematical review is pending.

The paths start at the exact quartic phase and end at a full-support pure state whose uniform Clifford orbit has the exact Haar third moment. In particular, dimension 1033 raises the cumulative coverage to all 174 primes through 1033. The first prime outside the combined proof is 1039. The general single-orbit existence question is unresolved. Rank loss alone cannot establish a barrier to a solution.

## Reproduce the evidence

Extract the archive. From the folder containing this README, run the following with Python 3.10 or newer and SymPy for the small exact examples. This needs no compiler.

~~~sh
python3 -B replay.py --algebra-only
~~~

For the 41 complete path proofs, use Python 3.10 or newer, NumPy and a C++20 compiler supporting signed 128-bit integers. The default compiler is g++. The executable is built in a temporary directory. No external input or network connection is needed.

~~~sh
python3 -B replay.py --jobs 4
~~~

For only the newly covered dimension and an independent numerical comparison at all ten of its sample vectors, use the following. The comparison recalculates the integer rows, so it takes longer.

~~~sh
python3 -B replay.py --prime 1033 --audit --jobs 2
~~~

Use --prime 7 for a small test. Adding --symbolic also runs the algebra checks. Without --prime the --audit option compares dimension 1033 after checking all paths. SHA-256 detects changes to files and does not authenticate their origin.

## What the files contain

| File | Purpose |
| --- | --- |
| symbolic.py | Direct counts, the derivative and minimum formulas, and the full exact Hessian in dimension 7. |
| paths.json | Degree-five curve coefficients. Each numerator has denominator 2^60. Entries follow increasing distinct fourth powers, real coordinates before imaginary coordinates. The constant term is obtained by anchoring at the quartic. |
| matrix.py and centers.py | Exact phase tables and rounded evaluation nodes with integer input checks. |
| transform.cpp | Signed integer Weyl evaluation and derivatives using a chirp convolution. Invoke through the Python checks. |
| bridge.py and validate.py | Bounds on the entire interval including coefficient tails and arithmetic errors. The floating-point proposal for the linear map must pass exact inequalities. |
| results.txt | Reference path results. Numerical columns are rounded for display. The verifier makes all decisions before display rounding. |
| compare.py and comparison.txt | Extra numerical comparisons using the full Weyl grid. The reference log covers 84 nodes including all nodes at 7, 13, 73, 241 and 1033, plus node zero at 409 and 577. |
| seek.py | Optional numerical proposal for the degree-five guide. Run python3 -B seek.py 73 to print an example. Differences in last digits between platforms are expected. |
| prior/Quartic-Rank.zip | Earlier manuscripts and their verification packages with their own instructions and notices. |

The results columns give the prime, number of test rows, number of nodes, upper bound on the norm of B, derivative defect, residual bound, two polynomial tail bounds, curvature bound, distance from the quartic scaled by the square root of p before normalization, and a lower bound on the least singular value before normalization. The independent comparison columns give the prime, node index, row count and maximum errors for the values and for one directional derivative per row.

The proof verifies existence of a continuous analytic path. It does not require exact equality of the rounded guides or identify this path with a specific continuous Newton flow. The new states may have complex amplitudes. All earlier data are separated under prior/. See LICENSE for software and data reuse.
