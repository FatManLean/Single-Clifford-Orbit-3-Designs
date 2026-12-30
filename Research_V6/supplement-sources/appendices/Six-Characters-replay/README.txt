Six characters and the quartic Clifford equations
Research draft. Independent review pending.

Run these commands in the extracted directory with Python 3 and NumPy.
  sha256sum -c SHA256SUMS
  python3 -B bounds.py
  OPENBLAS_NUM_THREADS=2 python3 -B check.py

bounds.py checks scalar inequalities using fractions. check.py checks (5)
at the applicable primes through 600 and verifies nine strictly positive
matrix margins. Each output row lists p, r, largest coset intersection,
maximum absolute row sum of the integer error, denominator, and outcome.
The error must be below 1/1000 times the denominator. The initial factor
is a numerical suggestion. The decision uses integers. Rounding the
proposal differently can change the exact error printed. These results
do not establish the existence of designs at the listed primes.

Optional floating-point experiments
  OPENBLAS_NUM_THREADS=2 python3 -B trial.py 61,1 271,1 313,1 1303,1
  OPENBLAS_NUM_THREADS=2 python3 -B trial.py 4297,5 4327,1

The second command can take many minutes and uses large arrays.
Use 64-bit Python and the indicated inputs. The trial assumes an
invertible initial row Gram matrix. Small cases compare the starting
derivative by two separate calculations. small.log records a sample run.
trial.log is a run of the same diagnostics before the additional
transfer and symmetric comparison output was enabled. It includes
the large 4297 case. The paper uses rounded diagnostics, including
results from a separate fast implementation. Last digits may vary.
Primes below 1213 in these logs are cross-checks of formulas only.

The manuscript source is Six-Characters.tex. Compile twice using
pdflatex with standard LaTeX packages including Latin Modern. This
produces the paper without the ZIP attachment. See the last page for
the project sources used in the proofs.
