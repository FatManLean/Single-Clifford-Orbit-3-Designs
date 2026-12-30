Three quartic corrections and a certificate in dimension 4297
=============================================================

Run with Python 3.10+, NumPy and GNU g++ supporting C++20, signed
__int128 and OpenMP on 64-bit Linux. Run inside the extracted folder.

    sha256sum -c SHA256SUMS
    python3 -B replay.py

The replay recompiles both C++ programs in a temporary directory. No
other input data or network access are needed. Set OMP_NUM_THREADS to
control CPU use. The default is 8. SANITIZE=1 enables undefined behavior
checks and will slow the transform. The full replay is CPU intensive.

The published replay log records the integer run. constants.py was also
checked separately. Numerical proposals can change in the last digits
with other BLAS libraries. The integer criteria remain the same.

center1.json, center2.json and center3.json hold dyadic centers. Each
file is one flat array of signed numerators, real and then imaginary,
ordered by the increasing values of j^4 modulo 4297 including zero.
The common denominator is 2^60.

points.py constructs the rows and root tables. initial.cpp sums the
cubic fibers for J. weyl.cpp evaluates the three centers and the last
derivative. check.py tests the Gram and step enclosures. constants.py
checks the scalar margins. All acceptance checks are exact. audit.py is
a separate optional numerical diagnostic for selected rows. To invoke it
after a replay, run the command below in place of the normal replay.

    AUDIT=1 python3 -B replay.py

The code is adapted from the FatManLean project. See LICENSE-MIT.
The manuscript source is Three-Corrections.tex. A standalone build
with page numbers can use pagestyle{fancy} in place of pagestyle{empty}
and pdflatex twice. PDF headers and the attachment were added at export.
The comparison K = 128 is from the earlier Six-Characters.tex draft
in background/. The dimension-specific certificate does not use it.

No result is claimed for the universal inequality beyond the statements
in the manuscript. The number 4297 has already appeared in this project.
