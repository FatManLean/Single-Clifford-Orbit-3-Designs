# Transfer I · Transfer tests and an elementary Hessian bound

Astra's first research note on the transfer problem ([Transfer.pdf](Transfer.pdf), pages T1–T17). Later notes cite its pages as T1, T2, and so on. It uses the [Lean project](../../../Lean/README.md) and its conditional theorem as the specification, and expands arguments in PhaseDesigns and Toward every prime. ChatGPT prepared this draft and its computations under the author's direction. Independent review is pending. No Lean build or formal proof is claimed.

## Review status

- **Proved in the draft.** T5–T7 and T12 derive (d), (f) and the displacement in (e). T8–T12 give (g) with the constant 69.4. T17 gives the exceptional block estimate for (a). T14–T15 supply the criterion and the group-average normalization.
- **Proved by finite computation.** The repeated-column test for the .52 linear bound passes for the 64 target primes from 5011 through 7224. This does not check the other hypotheses.
- **Conditional.** T2 gives sufficient tests that keep the original right inverse and combined residual bounds. T13 and T17 give different sufficient hypotheses with their own contraction arithmetic.
- **Open.** No uniform proof of (a), (b) or (c), or of either replacement, is supplied.
- **Numerical only.** sample.py supports checks of formulas. It does not certify existence.

## Reproduce

Run from this directory with Python 3.10 or later and NumPy. Leave assertions enabled. Each script has a log with the same base name.

```sh
python3 -B constants.py
python3 -B criterion.py
python3 -B geometry.py
python3 -B column.py
python3 -B sample.py
```

column.py's final column is an upper bound in millionths for the scaled linear residual. The other columns are the prime, the class count, the squared off-diagonal norm times p^4, the repeated diagonal times p^2, and trace-square sums. Results of sample.py may vary slightly across floating-point implementations. To typeset the note, run pdflatex twice on Transfer.tex in a separate working copy.

The original release of this note was under CC BY 4.0. Like the rest of the repository, it is now under the Apache License 2.0; see [LICENSE](LICENSE). Only the license lines changed.
