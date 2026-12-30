Phase averages and Newton directions | Update 3

Read Phase-Averages.pdf. Pages 1-4 give the exact fixed-input mean and
its sharp norm. Pages 5-8 give a dimension-independent root mean square
bound and explain why it does not control moving inputs at a single phase.
Page 9 compares the mean and centered parts in actual directions.
The universal proof is open. The finite coverage has not changed.

Run from the extracted archive root with Python 3 and NumPy. Avoid -O.
The full tensor tests are intended only for the small primes in the script.

  OPENBLAS_NUM_THREADS=1 python3 -B phase-mean/check.py
  OPENBLAS_NUM_THREADS=1 python3 -B phase-mean/channels.py
  OPENBLAS_NUM_THREADS=1 python3 -B phase-mean/covariance.py

check.py compares direct phase sums with mean.py, checks rational
inequalities and evaluates all the character blocks at four larger primes.
channels.py tests arbitrary two-variable inputs by constructing matrices
for all 15 pairs, checking the quotient fibers, singular estimates and
operator norms. covariance.py tests the moving-input identity for each
dilation and phase harmonic by a separate six-slot evaluation.

For the table on page 9 use SciPy and GCC with OpenMP as well. Extract
the toolkit once if speed/ has not already been created for update 2.

  unzip -q Clifford-Fast-4327.zip -d speed
  python3 -B phase-mean/probe.py 5113 5011 4441

The probe adapts the included toolkit (see speed/LICENSE-MIT). It never
writes a certificate. The log's uniform_mean_bound is the norm formula
times the scaled input norm product. Only p >= 5011 is covered by the
sharp norm proof. At 4441 that column is just a numerical comparison.
The cross column is twice the inner product of the mean and centered parts,
not the cross term among the individual nontrivial phase harmonics.
All log files are numerical checks. Last digits can vary by platform.
To rebuild the PDF run pdflatex Phase-Averages.tex twice in this folder.

The old root index and manifest are kept under history/v2. Use a clean
extraction of version 2 if replaying its manifest unchanged. The current
root SHA256SUMS covers every other file in the current ZIP.
