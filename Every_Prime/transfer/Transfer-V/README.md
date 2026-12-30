# Transfer V · Repeated-row test

Read Transfer-V.pdf. D1 states the conditional implication, D2 proves it, D3 gives the analytical targets and D4 documents the finite checks. Transfer-V.tex builds with two runs of pdflatex.

Use Python 3.10 or later with NumPy and SymPy, with assertions enabled and ordinary binary64 CPU BLAS. Run `python3 -B check.py` here for the full spectral sample or `python3 -B check.py 5023` for one prime. The log includes the rational scalar check and the 24 finite spectral checks. The diagonal dominance margins can vary with the Cholesky proposal. Matrix multiplication uses bounded integer arithmetic as described on D4. The columns of margins refer to the direct comparison and to the core matrix, respectively.

These are spectral checks only. The joint derivative and nonlinear test has not been certified. The unconditional result here is the finite matrix comparison under the specified arithmetic model. The existence conclusion requires the remaining hypotheses. This is a mathematical handoff, with no new Lean code.

The input status report counts 359 certificates. Independently, there are 331 distinct primes equal to 1 modulo 3 in the range 7 through 5022. Counts of files or alternate proofs should be kept separate from distinct dimensions. No claim about the reason for the difference is made.

The new files in this directory are licensed under Apache 2.0.
