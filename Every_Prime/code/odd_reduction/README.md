# Part M verification

This directory contains the 11 certificate inputs and all code for the exact
checks in Part M. The helpers in Every_Prime/checks (gram_and_step.py,
line_tests.py) and code/explicit_correction (construct.py) are used
only for the numerical search and the independent Fourier diagnostic.

## Replay the proof checks

Use Linux, Python 3.10 or newer, NumPy and g++ with C++17, OpenMP and
signed 128-bit integer support. Run from this directory.

    OMP_NUM_THREADS=4 python3 -B check.py 31
    OMP_NUM_THREADS=4 python3 -B check.py 19 31 37 43 61 67 73 79 97 103 139

With no arguments the checker reads every numbered JSON in data. A failed
assertion raises an exception with a nonzero exit status. All rows must pass.
The program builds a temporary shared library in a writable temporary
directory. It does not use a floating-point solver, numerical eigenspaces,
or a stored Hessian. Input files are witnesses, not rounded claims of exact
roots. The C++ kernel enumerates p cubed terms per row for each gradient.
The largest case takes most of the work. No network connection is required.

The check.log columns are p, a rounded upper estimate e of ||L F(y)||,
squared odd radius t, strong radius B, alpha/B, beta/t, Delta, mu and PASS.
The first two ratios certify a degree-two zero. Delta and mu certify the
separate curvature result at the implicit strong center. The printed decimals
are for display only. The decisions are made with rational bounds, including
a positive lower bound on the residual left by solving the strong equations.
Set DETAILS=1 to show additional diagnostic values and the radius search.
The log collects successful checks, ordered by p. At 37, 61 and 73 the
even-Hessian estimate (5) is enabled. A cruder run failed at 37 and 73
before the sixth-degree and even-Hessian refinements.

## Representation and arithmetic

Each file stores p, the even center y, all six odd columns Z, the even
columns E and two output blocks G and L. The denominators for y and Z are
2^20, and those for E, G and L are 2^32. In input space the first p entries
are real parts, followed by p imaginary parts. Columns 1 and 2 of Z are the
degree plane. All six are used to control the Schur Hessian. The output
order uses the least nonzero second entry s after scaling the first entry
of each permuted triple to one.

The first C++ routine returns the real uncentered gradient before the
factor p. Reversing the triples exchanges the two halves of the product.
An optional second routine differentiates two slots independently. The
Python wrapper checks integer bounds, then restores p and the centering
term. The Hessian, if used, must contract with y to five times the gradient.
For each square root the code takes the integer part at scale 10^16 and
adds one unit. Matrix spectral norm bounds use the square root of the
maximum absolute row sum of the smaller Gram matrix. Flattened tensors
use Frobenius bounds. Full output rank follows from nonzero determinant
modulo 1000000007. The witness search may fail or vary on another platform
without affecting the exact verification of the files here.

## Optional independent computations

    OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=1 python3 -B compare.py
    OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 -B make.py 31

Both also require gcc. compare.py compares all line values and all gradient
entries with the Weyl Fourier implementation at one mixed input per prime,
then uses a separate Python six-slot integer derivative at 19. See compare.log.
The numerical search make.py writes into data/ in the working directory.
Run it from a fresh directory using its absolute script path to preserve
supplied witnesses. Supply the desired primes as separate arguments.

At c=1 the search takes the bottom two left singular vectors of the original
quartic horizontal Jacobian. It starts from the four-fifths correction for
p = 7 or 19 modulo 24, otherwise from the quartic vector. A fixed even
basis from the other rows is used in a strong-only Newton iteration.
G normalizes those derivatives and L removes them from the two weak rows.
The search then fits two odd columns using minimum-norm linearized updates
with a norm penalty, followed by unpenalized updates. Their full quadratic
target has zero strong component and the two weak components of complex
squaring. Two further pairs fit only the weak components, in the nullspace
of the preceding weak mixed terms. Finally all inputs are rounded to
dyadic numbers. This entire search is outside the proof checks.

The paper uses the underlying project's line criterion as input. None of
these calculations establish an all-primes estimate or a new prime record.
