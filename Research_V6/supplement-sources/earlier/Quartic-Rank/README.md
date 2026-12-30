# One Clifford orbit in prime dimension

Read **[Quartic-Rank.pdf](Quartic-Rank.pdf)** first for the analytic result. [Prime-Designs.pdf](Prime-Designs.pdf) gives the 31 additional existence certificates, orbit sizes, arithmetic obstruction and exact mixture. These are research drafts awaiting independent review.

The quartic starting point has full derivative rank at every prime congruent to 7, 13 or 19 modulo 24. The remaining class 1 modulo 24 has a sufficient test and finite checks. All primes congruent to 1 modulo 3 through 2048 pass a rank proof. Full rank allows a strict local improvement in the common error. It does not establish how far that improvement can go.

The exact single-orbit design results cover all 173 primes through 1031 and all primes congruent to 2 modulo 3. They allow complex amplitudes. The earlier real-fiducial coverage reaches 523. The first prime outside the combined single-orbit proof is 1033. A new result for the original 53 dimensions gives designs of exactly half the maximum size in 25 cases and exactly one quarter in 11 of those. No claim of minimality is made.

## Run the checks

Extract the ZIP. In the directory containing this README, use Python 3.10 or newer with NumPy. No network or private input files are required. The short command verifies file hashes, the rank and symmetry calculations, counts and phase schedules, including the independent comparisons. It skips the 31 large Newton calculations.

~~~sh
python3 -B replay.py --short --audit
~~~

The following command also compiles the integer evaluator and recomputes all 31 convergence certificates. Use a C++20 compiler supporting signed 128-bit integers. The default is g++. The executable and intermediate files are built in a temporary directory.

~~~sh
python3 -B replay.py --jobs 4 --audit
~~~

Omit --audit for just the proof calculations. Add --prime 673 to run only that prime in the Newton stage. The SHA256SUMS manifest detects accidental changes and does not authenticate the archive. The verification procedure covers the new work. The older certificates and their separate replay instructions are included in prior/Quartic-Correction.zip, which in turn contains the preceding project's verification package.

## Read the evidence

| Files | What they establish |
| --- | --- |
| rank/curves.py, rank/curves.txt | Leading coefficients, fourth-class test and direct ranks over auxiliary fields for 409, 601 and 1873. |
| rank/crosscheck.py, rank/crosscheck.txt | Independent numerical comparison with Weyl derivatives and exact projective-line check of the leading terms. |
| slots.py, enumerate_slots.py, histograms.txt | Exact polynomial identities for the equal-slot sampler and 155 direct histogram checks. |
| symmetry.py, symmetry.txt, symmetry_audit.py | Separation of the quartic ray from other symplectic images in ten small primes, followed by an independent Fourier comparison. |
| inputs.json, matrix.py, transform.cpp, check.py | Dyadic centers, certified roots, integer moment and derivative evaluator and exact Newton inequalities. |
| results.txt, audit.py, audit.txt | Upper bounds for 31 primes and a separate numerical comparison on the full Weyl grid. |
| coverage.py | Counts and residue classes for the distinct results. |
| prior/ | Earlier drafts and the nested replay archive with its own notices. |

For an exact example of the finite phase sampler, run the following. The output is a list of preparations and integer multiplicities. Draw a uniform slot and then a fresh uniform Clifford. The 1033 sampler uses multiple orbits.

~~~sh
python3 -B slots.py 1033
~~~

The Newton input contains three lists of integer numerators per prime, with denominator 2^60. The index runs over increasing distinct fourth-power residues, real coordinates followed by imaginary coordinates. The verifier reconstructs the first center from the defining formula. Floating point is used to propose witnesses. Acceptance is determined by integer inequalities. The numeric table in results.txt gives conservative upper bounds in the units in its header. The first two entries are the prime and number of equations, followed by the preconditioner norm, inverse defect, three step norms, linear residual and final center distance from the first scaled by the square root of the prime. The audit log gives the prime, counts of values and directional derivatives, and their maximum absolute discrepancies. Last digits of numerical comparisons can vary.

Optional discovery is separate. To regenerate proposed centers in a new directory, run the following. The published inputs remain untouched. Numerical libraries can produce slightly different proposals.

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B seek.py trial 4 607 1021
~~~

Code and research data are covered separately in LICENSE. Manuscripts are outside those grants.
