An explicit correction at the chosen phase | Update 6

Read Explicit-Correction.pdf. Pages 2-3 describe the construction,
pages 4-6 give the elliptic curve argument and the uniform linear
bound, and pages 7-8 give the conditional test and data. Theorem 2
concerns the phase average for all split primes. Theorem 1 and the
one-step existence test concern p = 7 or 19 modulo 24 only.

Run from the extracted archive root with Python 3 and NumPy. Keep
assertions enabled. No online data are needed.

  python3 -B lift/construct.py 103 3019 5023 5059
  python3 -B lift/direct.py
  python3 -B lift/check.py

construct.candidate(p,c=1,lam=1) returns w and h. The trial state is w+h.
No equation solver is used. The script's array cap is an implementation
choice only. The trial state is not claimed to be a design.
direct.py compares the marked-slot derivative with the cubic-count
transform in all phases for p = 7,13,19,31,37,43, and four phases
each at p = 61,67,73,79,97,103. Where the correction applies, it
compares all three lambda values with the standalone generator.
check.py uses bounded-size integer arrays for the sample sizes in
the file, Python integers for larger products and rational scalar
comparisons. Its printed scaled R-column error uses the phase average.
At 5077 and 5113 this is not a single-phase residual.

Optional full nonlinear diagnostic on Linux in a fresh working copy
  unzip -q Clifford-Fast-4327.zip -d speed
  OPENBLAS_NUM_THREADS=2 python3 -B lift/selected.py 19 103 199 307 499 751 1039 1291 2011 3019 5023

Extract the toolkit just once. Requires NumPy, SciPy, GCC, g++, OpenMP
and libfftw3.so.3. This diagnostic adapts product/probe.py and uses
product/deriv.cpp and the included MIT toolkit. It deliberately computes
the full starting derivative for comparison. Only 103 and 5023 also
run the corrected derivative and two directional difference checks.
The centered and balanced records use lambda = 0 and 1 respectively.
Distance is sqrt(p) times displacement. Linear, nonlinear and R are
the scaled linear error, nonlinear remainder and total residual. The
next two fields give the scaled repeated component and norm of the
other components of the total. The last is p times unscaled residual
norm. Last digits may differ on other platforms.

The separate log files record the four runs. Rebuild the PDF with
two pdflatex runs in lift/. All numerical state evaluations use
floating point. None is an interval-arithmetic certificate.
