# Part L verification

Run commands from this directory on 64-bit Linux. Use Python 3 with
NumPy, SymPy and SciPy. The exact checks need no network. Do not use
Python -O. The line-test module compiles lines.c on import, so the
diagnostics need GCC and OpenMP. The derivative diagnostic also uses
g++ and the FFTW runtime libfftw3.so.3. Use a working copy.

## Exact and symbolic checks

    python3 -B blocks.py
    python3 -B constants.py
    python3 -B local.py
    python3 -B dual.py

Each program has a matching .log. blocks.py reproduces the inertia table
on L8 and stress-tests the L5 recurrence through nine stages. The induction
itself is on L4-L5. A pair j:k is an index j with block length k.
constants.py checks the L11 variational comparison over the rationals,
using q = 20000000. All decimals used to prove inequalities are exact.
local.py first checks the rational comparisons and quadrature moments on
L12-L13, then reports numerical quantities from the indicated logs.
dual.py needs dual-candidate.txt. The exact check uses all 31 unnormalized
words. No semidefinite package or optimization is needed for verification.

## Independent diagnostics

    export OPENBLAS_NUM_THREADS=1
    export OMP_NUM_THREADS=8
    python3 -B bulk.py
    python3 -B phase.py
    python3 -B fit.py
    python3 -B verifydata.py
    python3 -B edge.py

bulk.py evaluates cyclic correlations and checks the product of the two
Jacobi kernels away from exceptional characters. The exact small free
moments use free cumulants, with the even cumulant of order 2j equal to
(-1)^(j-1) Catalan(j-1)/6^(2j-1). Matrices in this file are centered.
phase.py compares the mask formula with the direct Weyl sums from
gram_and_step.py. It uses small examples solely for checking identities.

edge.py reruns the low-order positivity searches and eigenvector
experiments. It also regenerates the rounded 499 witness in the working
copy. Preserve the distributed witness for independent verification.
Floating solvers and rounded candidates may differ across installations.
For the inverse test, the features at T sum nu^j(x-b) nu^k(x-1) nu^k(T)
over roots x(x-1)^2=1/T, for j=1,2,3, k=0,1,3 and b=0,2,3. Inputs are
centered and a numerical orthonormal basis is used for each span.

## Rebuilding the numerical input logs

    python3 -B scan.py > fresh-scan.log
    cd ../../checks && python3 -B s4_scan.py 103 499 1039 2011 3019 4051 5023

The derivative commands are optional. The large runs need substantial
time and memory. fit.py uses the saved output of the separate evaluator
checks/explicit_state.py and the 24-prime checks/explicit_state.log. To
regenerate that last input, run from Every_Prime/checks

    python3 -B explicit_state.py $(cut -d' ' -f1 explicit_state.log)

The corrected state and derivative use floating point throughout.
local.py also reads code/core_transfer/probe80.log (Part K) and
checks/s4_scan.log. trial.log is the present small run. The shared helpers
(line_tests.py, gram_and_step.py, explicit_state.py in Every_Prime/checks,
construct.py in code/explicit_correction) are found through paths.py.
Logs may differ in the last digits across hardware.

The proof depends on the stated earlier results and published
middle convolution, weight and free compression theorems. No numerical
test verifies those inputs or replaces review of the proof. In particular,
the existence question remains open.
