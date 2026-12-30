# Replay of the transfer notes, 30 December 2026

Every script was rerun from a copy of these folders with Python 3, NumPy and SymPy, assertions enabled, on Linux x86-64. Transfer IV's `mark.cpp` was compiled with g++ as in its `replay.sh`. "Identical" means byte for byte the same as the stored log.

| Note | Script | Result |
| --- | --- | --- |
| I | `constants.py`, `criterion.py`, `geometry.py`, `column.py` | Identical |
| I | `sample.py` | Numerical only. Every column identical except the last, a floating-point error of order $10^{-13}$ (here at most $4.6 \cdot 10^{-13}$, stored at most $1.1 \cdot 10^{-12}$) |
| III | `constants.py`, `counts.py`, `rays.py`, `phase.py`, `upper.py` | Identical, including the lower and upper eigenvalue bounds at all 34 phase classes |
| III | `compare.py` | Numerical only. Only the "mean error" lines differ, all of order $10^{-15}$ |
| IV | `bounds.py` | Identical |
| IV | `small.py` | Same three direct enumerations; one floating-point discrepancy differs in its third digit ($1.50$ against $1.55 \cdot 10^{-12}$). The new output also prints progress lines |
| IV | `driver.py` on `center5113-11-2.json`, then `verify.py` | `PASS 5113 phase 11`. Every acceptance quantity agrees with `verify.log`; three printed values differ after about twelve significant digits |
| V | `check.py` | Identical: all 24 primes $p \equiv 7, 19 \pmod{24}$ in $[5011, 5779]$ pass |

Transfer V was also checked independently:

- The arithmetic of its page D2 was redone in exact rational arithmetic. In particular $5.76 + 3.24x^2 - (1.713 + 1.287x)^2 = \tfrac{27}{10^6}(1-x)(104653 - 58653x) = (1-x)(2.825631 - 1.583631x)$, the value at $x = 1$ with the unrounded slope $401065/311828$ is $30122645958719/6077293849000000 > 0$, $\sigma_{\min}(A) \ge 2.4 - \sqrt{.32} > 1.834 > 83 \cdot .022 = 1.826$, and page D3's sum is $.16 + (.38 \cdot 1.637/(70.87 \cdot .022))^2 = .31918 < .32$.
- The Gram matrix that `check.py` builds from cubic counts agrees with the column formula in [`explicit_state.py`](../checks/explicit_state.py) to $3.1 \cdot 10^{-15}$ at $p = 5023$, $5419$ and $5779$. A floating-point eigenvalue computation there gives $\lambda_{\min}(G - .09\,ee^\top) = .2562$, $.2463$ and $.2563$, above the required $.16$.

These replays confirm the finite computations. They do not prove any of the open inequalities for all primes.
