# Astra's transfer notes

Research notes on the open cases $p \equiv 1 \pmod 3$, $p \ge 5023$, written by Astra (ChatGPT) under the author's direction between 29 and 30 December 2026. They are mathematical drafts for review, not Lean proofs. Each folder has its own README, sources, scripts and the logs of the original runs. Transfer II consisted of Lean files only; they are already in [Lean/](../../Lean/README.md#transfer-v2-astra).

| Note | Main content | Status |
| --- | --- | --- |
| [Transfer I](Transfer-I/README.md) | Transfer tests for the conditional theorem, an elementary Hessian bound (constant 69.4), the repeated-column test | Draft; finite checks rerun |
| [Transfer III](Transfer-III/README.md) | Trace bounds $.13k < \operatorname{tr}((L-I)^2) < .197k$, a bound on the number of small eigenvalues, a Stepanov bound for cubic character sums, exact forms of $N$ and $R$, and per-phase upper bounds showing that $G_c \succeq .16I$ fails at every phase for 5077 and 5113 | Draft; finite checks rerun |
| [Transfer IV](Transfer-IV/README.md) | Curvature constant 83, 95, 113 for $p \equiv 7/19$, 13, 1 (mod 24) by phase averaging; a two-moment transfer test certified at the single prime 5113 | Draft; finite checks rerun |
| [Transfer V](Transfer-V/README.md) | A directional contraction for $p \equiv 7, 19 \pmod{24}$ that starts at $p = 5023$ and needs two inequalities | Draft; proof arithmetic and finite checks verified |

## Transfer V in one paragraph

At the explicit correction $h_0$, the linear error lies on one output row, the repeated class $(1,1,-2)$. Transfer V bounds the image of the contraction ball direction by direction. Its Theorem D1: for every prime $p \ge 5023$ with $p \equiv 7, 19 \pmod{24}$, given Transfer IV's horizontal Hessian bound $83\sqrt p$ on a small ball, an exact single-orbit fiducial exists if (1) $G \succeq .16I + .09ee^\top$ and (2) $\Delta\Delta^\top + (p/t^2)mm^\top \preceq .32I$ at the corrected state, with $t = .022$. Inequality (2) follows from the earlier targets $R \le 16/625$ and $N_0 \le .38$. Inequality (1) passes in exact integer arithmetic at all 24 primes of these classes from 5011 through 5779. Neither inequality is proved for all primes, and D1 is not in Lean.

## Verification on 30 December 2026

- Transfer V: every constant on page D2 was rechecked in exact rational arithmetic, and the contraction argument was read line by line. `check.py` reproduces `check.log` byte for byte. Independently, its Gram matrix agrees with the formula in [explicit_state.py](../checks/explicit_state.py) to $3 \cdot 10^{-15}$, and floating-point eigenvalues give $\lambda_{\min}(G - .09ee^\top) \approx .256$, $.246$, $.256$ at $p = 5023$, $5419$, $5779$.
- Transfers I, III and IV: their scripts were rerun from these folders; see [VERIFY.md](VERIFY.md) for the results.

The status of the whole programme, including what remains for a Lean proof for every prime, is in [Universal-Proof-Status.pdf](../../Universal-Proof-Status.pdf).

All files here are under the Apache License 2.0.
