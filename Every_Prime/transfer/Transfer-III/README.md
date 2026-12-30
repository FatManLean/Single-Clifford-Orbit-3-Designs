# Transfer III · Reproduction guide

The PDF contains S1–S11. The TeX source is included. S1–S4 concern Task 1, S5–S7 concern Task 2 and S8–S11 concern Task 3. The conditional theorem still needs uniform estimates. These are research proofs for review, with no new Lean code. The older Lean files in the parent directory are preserved for continuity.

## Replay

Run from this directory using Python 3.10 or later, NumPy and conventional IEEE binary64 CPU BLAS. Leave Python assertions enabled. The original outputs are the adjacent log files. No network or access to previous files is needed. To rebuild the note, run pdflatex twice on Transfer-III.tex with Latin Modern, microtype, fancyhdr, amsmath, amssymb, xcolor, hyperref, booktabs and geometry installed.

```sh
python3 -B constants.py
python3 -B counts.py
python3 -B rays.py
python3 -B phase.py
python3 -B upper.py
python3 -B compare.py
```

- constants.py checks the scalar comparisons by rational arithmetic. counts.py checks the ratio identities using direct finite counts. Its last column of numbers gives the energy multiplied by p squared.
- rays.py checks the marked derivative using integer polynomial multiplication. Each of the first four output quantities is a norm, the last is the fourth moment R. All five are floored in units of 1/100000000. These small primes test the formulas only.
- phase.py checks lower bounds at all 34 phase classes. To replay one prime, use e.g. `python3 -B phase.py 5113`. The fourth column gives b at scale 2^40. The last column gives the lower bound for the smallest eigenvalue of the normalized Gram in millionths.
- upper.py checks upper bounds via the same integer enclosure and integer Rayleigh vectors. norm2 and top are the squared vector norm and the quadratic form of A. The final column gives the upper bound in millionths. Factorizations and proposed vectors may vary across numerical libraries. Acceptance is determined by the integer checks and the proven error budget.
- compare.py reads phase.log. It uses an independent multiplicative Fourier evaluation of the columns with the same cubic row definition and checks the average against the count matrix. It is numerical only.

The reference definitions are in [the Lean project](https://github.com/FatManLean/Single-Clifford-Orbit-3-Designs/tree/main/Lean). The phase tests concern the derivative at the starting phase, and do not certify the existence or nonexistence of a design.

All new work in this directory is licensed under the Apache License, Version 2.0. See LICENSE.
