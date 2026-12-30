# Real solutions and the Clifford design resultant

Read [Incidence.pdf](Incidence.pdf). This is a research draft awaiting independent review. The universal single-orbit existence question remains open.

## Main conclusions

- Sections 1 to 8 give a dimension theorem for both complexified polynomial systems at every prime p = 6r + 1. For p at least 37 the complete intersections are reduced.
- Sections 9 and 10 prove that the normalized resultant of the full system is negative somewhere precisely when a nonzero physical solution with full derivative rank exists. The universal step still needed is to force that negative sign or otherwise produce a physical zero.
- Sections 11 and 11A show that r + 1 real correction directions suffice for every prescribed nonzero imaginary part in all 95 split primes through 1201. Fewer directions fail for almost every imaginary part at every split prime. Existence of the optimal subspace is proved without giving a matrix for each prime.
- Sections 12 to 14 certify 49 additional real solutions from 541 through 1201. Six primes extend the previous existence range. The combined work covers all 197 primes through 1201, with 1213 the next unresolved case in this project.

## Reproduce the checks

Extract the folder. From inside it use Python 3.10 or newer with NumPy. This first command checks the file digests, inputs, marked derivatives and difference matrices.

~~~sh
python3 -B replay.py --structure
~~~

The following command checks the same material and all 49 new integer certificates. It requires g++ supporting C++20 and signed 128-bit integers. The verifier builds its executable in a temporary directory. Lower the job count to reduce memory use.

~~~sh
python3 -B replay.py --jobs 4
~~~

To run a single proof choose its prime. The optional audit command evaluates the full Weyl grids numerically for all 49 centers.

~~~sh
python3 -B check.py 1117
python3 -B audit.py
~~~

A separate derivative diagnostic uses the ordinary product rule on the full Weyl grid and compares one direction with the integer derivative. This optional command requires the compiler's undefined behavior sanitizer. By default it runs at 541 and 1117.

~~~sh
python3 -B derivative.py
~~~

The scripts need no online input. The 49 centers specify dyadic starting points. Exact inequalities and analytic error estimates prove full-rank zeros nearby. Floating point proposes right inverses and provides a separate diagnostic. It is also used in displaying rounded summaries. The structural checks are tests of the formulas and do not replace the proofs in the paper.

## Contents

| Files | Purpose |
| --- | --- |
| Incidence.pdf, Incidence.tex | Research note and pdfLaTeX source. |
| structure.py, structure.txt | Independent direct marked-triple calculation on small cases and difference-matrix comparison through 1201. |
| centers.json | Each record has the primitive root, subgroup order and real class numerators over 2^60. Coordinate zero is first, followed by cosets in exponent order. |
| check.py, count.cpp, results.txt | Integer certificate verification and reference output. Columns give the prime, test count, upper bound on the inverse norm, residual allowance, contraction bound and coordinate radius. |
| audit.py, audit.txt | Separate floating-point comparison using every shift and frequency. |
| derivative.py, derivative.txt | Numerical comparison of one directional derivative per sampled dimension and runtime checks in the integer kernel. |
| replay.py, SHA256SUMS | Verification driver and integrity manifest excluding itself. |
| prior/Degree.zip | Previous note and nested earlier research archives, each with its own verification instructions and notices. The new driver checks the prior archive digest. Prior numerical proofs are separate. |
| LICENSE, LICENSE-MIT | Terms for software and research data. |
