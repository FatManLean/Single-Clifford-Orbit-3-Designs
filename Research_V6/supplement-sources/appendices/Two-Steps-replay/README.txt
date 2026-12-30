Two corrections and a trace test for Clifford orbit 3-designs

The full replay uses 64-bit Python 3.10+, NumPy and GNU g++ with C++20,
OpenMP, signed 128-bit integers and undefined-behavior checks. Run in
the extracted directory. No downloads or external data are required.

  sha256sum -c SHA256SUMS
  python3 -B replay.py

Use python3 -B replay.py 1321 for the hardest of the four cases.
AUDIT=1 python3 -B replay.py adds a floating-point cross-check.
It uses uncompressed Weyl labels, separate product differentiation
and a single reproducible random direction in the fixed subspace.
The audit checks implementation consistency only. It can take several
minutes in addition to replay. Run on a machine with ample memory.

The files y*.json encode auxiliary first-step points and x*.json encode
second-step points. These rounded points are centers, not exact roots.
Input format and error bounds appear in Sections 6 to 10.
Integer comparisons control acceptance. Floating-point solves supply
candidate factors and dual vectors. Different numerical proposals can
give slightly different printed upper bounds. The final caps stay fixed.
The verifier checks both a global Newton comparison (score below 2/3)
and the two-moment comparison (T below 1/20).
results.log records the integer and independent audit run. The
moment comparisons were added to the output after that run and checked
against its bounds separately. Run moment.py alone for arithmetic from
the stated caps. Full replay proves the caps as well.

The manuscript can be rebuilt without the attachment by running
pdflatex twice on Two-Steps.tex with Latin Modern and standard packages.
The code adapts FatManLean project sources. See LICENSE-MIT.
No claim is made that the four examples settle the remaining primes.
