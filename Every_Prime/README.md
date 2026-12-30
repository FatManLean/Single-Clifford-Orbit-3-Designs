# Toward every prime

**Read [Every-Prime.pdf](Every-Prime.pdf).** One Clifford orbit is known to suffice for every prime from 5 through 5022 and for every larger prime $p\equiv2\pmod3$. The open cases are the primes $p\equiv1\pmod3$ from **5023** on. This paper collects what is proved about them and states exactly what is missing. Independent mathematical review is pending.

Nothing here proves the statement for every prime. The results that do hold at every such prime (full rank of the averaged derivative, the error left after one step) are in [PhaseDesigns](../PhaseDesigns.pdf), Part III.

## The most concrete target

For $p\equiv7,19\pmod{24}$, Part I gives a formula for a corrected state $y=w+h_{4/5}$, with proved bounds on its distance and its linear error. Part K reduces existence in dimension $p$ to three conditions at that state:

1. the core inequality $\lambda_{\min}(I+EK_S)\ge0.22$, together with a six-column matrix test (or $0.18$ with a fourth-order test);
2. $\lVert DF(y)|_W-DF(w)|_W\rVert_{S_4}\le0.4$, a bound on the change in the derivative;
3. $N_{4/5}\le0.38$, a bound on the nonlinear remainder.

Condition 1 passes in exact arithmetic at all 24 primes of these classes from 5011 through 5779. Condition 3 holds numerically at the same 24 primes. Condition 2 holds numerically at 4051 and 5023, not yet at 3019 or below (0.402 at 3019), and falls like $3p^{-1/4}$ ([log](checks/s4_scan.log)). None is proved for every $p$. The core inequality is the hard one.

Astra's [Transfer V](transfer/Transfer-V/README.md) sharpens this route on paper. At the explicit correction $h_0$ the linear error lies on the repeated row alone, so a contraction that bounds the image direction by direction needs only (1) $G\succeq .16I+.09ee^\top$ and (2) $\Delta\Delta^\top+(p/t^2)mm^\top\preceq .32I$, and it starts at $p=5023$. Condition (2) follows from the analogues of conditions 2 and 3 at $h_0$, namely $R\le16/625$ and $N_0\le.38$. Condition (1) passes in exact arithmetic at the same 24 primes. This and the earlier transfer notes are in [transfer](transfer/README.md).

Part L proposes a proof that the six-column test holds for every $p\ge4\cdot10^{14}$, and shows that above that bound the core inequality with $a=0.08$ plus four derivative estimates would suffice, with no separate condition 3. Part M gives a different way to finish: solve all but two equations, then use two odd directions and a degree argument.

## Contents

| Part | Subject | Status |
| --- | --- | --- |
| A | Rank near the quartic state | Proved |
| B | A test at one corrected state | Conditional |
| C | Two regularized steps and a trace test | Conditional; certified at 1303, 1321, 1381, 1459 |
| D | Three steps with one derivative | Conditional; certified at 4297 |
| E | Directional corrections | Averages proved; one phase open |
| F | Averages over the phase | Proved for fixed inputs |
| G | Signed character correlations | Identity proved; its step test is replaced by Part H |
| H | Joint residuals and cubic averages | Conditional; the cubic average is proved |
| I | An explicit correction, $p\equiv7,19\pmod{24}$ | Distance and linear error proved; existence conditional |
| J | Routes that fail, and results of earlier drafts | Exclusions and counterexample proved |
| K | Rank-four correction and spectral transfer | Exact formulas for the correction term and the elliptic kernel proved; existence conditional; starting bounds certified at 24 primes |
| L | Bulk law and six-column transfer | Proposed proofs, not yet checked by a specialist: the core spectrum follows the predicted free law, and the six-column test holds for $p\ge4\cdot10^{14}$. Single-phase formula for $p\equiv1,13\pmod{24}$ proved |
| M | Odd directions after the strong solve | Degree criteria for the last two equations proved; second proofs certified at 11 primes from 19 to 139 |

A separate route, the conjecture $\eta\,\kappa_{\rm aff}\le1/2$, is in the [reduction note](../Full_Support_1303_2503/toward_every_prime/reduction/Reduction-Note.pdf).

## Programs

All commands run from inside the named folder of [`code`](code). Use Python 3.10 or later with NumPy, and keep assertions on (no `-O`). The `.log` files are reference outputs. Last digits can differ between machines.

| Folder | For | Commands |
| --- | --- | --- |
| `six_characters` | PhaseDesigns, Part III, Theorems E and F, and Theorem B | `python3 -B bounds.py`, `python3 -B check.py` |
| `rank` | Part A, and Theorem G of PhaseDesigns (needs g++) | `python3 -B replay.py` |
| `two_steps` | Part C, exact certificates (needs g++ with C++20 and OpenMP) | `python3 -B replay.py`, or `python3 -B replay.py 1321` for one prime |
| `three_corrections` | Part D, exact certificate at 4297 (same compiler) | `python3 -B replay.py` |
| `directional` | Part E | `python3 -B check.py`, `python3 -B fibers.py`, `python3 -B directions.py 4441 --split` |
| `phase_averages` | Part F | `python3 -B check.py`, `python3 -B channels.py`, `python3 -B covariance.py`, `python3 -B probe.py 5113` |
| `signed` | Part G | `python3 -B lags.py`, `python3 -B replay.py`, `python3 -B test.py` |
| `joint_residuals` | Part H | `python3 -B aggregate.py`, `python3 -B cubic.py`, `python3 -B probe.py 97` |
| `explicit_correction` | Part I | `python3 -B construct.py 103 5023`, `python3 -B direct.py`, `python3 -B check.py`, `python3 -B selected.py 103` |
| `core_transfer` | Part K: exact formulas and the 24 integer tests (needs SymPy); `probe80.py` also needs SciPy, g++ and FFTW3 | `python3 -B verify.py 5023`, `python3 -B sweep.py` (all 24, slow), `python3 -B probe80.py 103 5023` |
| `spectral` | Part L: block table, rational comparisons, local tests and the exact dual witness; numerical diagnostics (needs SymPy and SciPy) | `python3 -B blocks.py`, `python3 -B constants.py`, `python3 -B local.py`, `python3 -B dual.py`; diagnostics in its README |
| `odd_reduction` | Part M: the 11 exact certificates (needs g++ with OpenMP and 128-bit integers) | `python3 -B check.py`, or `python3 -B check.py 31`; `python3 -B compare.py` |
| `character_space` | Part J, exact cases at eight primes and the moment example | `python3 -B character_span.py`, `python3 -B compare.py` |

`directions.py`, `probe.py` and `selected.py` also need SciPy and GCC with OpenMP. The programs `joint_residuals/probe.py` and `explicit_correction/selected.py` need g++ and FFTW3 as well. All of these use the kernel in [`../Full_Support_1303_2503/engine`](../Full_Support_1303_2503/engine). `signed/probe.py` rewrites the stored `run_*.npz` arrays, so run it only in a copy.

## Review

Claude (Anthropic) read all of the ChatGPT notes behind this paper and behind Part III of PhaseDesigns, and found no error in a stated theorem. Not every estimate was derived again. This is an AI review and does not replace an independent one. The programs in [`checks`](checks) share no code with the originals:

| Check | Result |
| --- | --- |
| [clifford_group.py](checks/clifford_group.py): average over the whole Clifford group by brute force | The cubic states at $p=5,11,17,23$ and certificates at $p=5,7,11,13,19,31$ are designs. Controls that should fail do |
| [residuals.py](checks/residuals.py): every line test at the 42 new centers | On target to $4.1\cdot10^{-14}$ |
| [gram_and_step.py](checks/gram_and_step.py): averaged Gram matrix, the first step, column sums | Positive definite and within the proved caps at every prime tried; column sums approach $1/6$ and $1/3$ |
| [explicit_state.py](checks/explicit_state.py): the state of Part I | The table on page I8 is reproduced in every digit at $p=103,499,1039,5023$. With `--lam 0` it evaluates the first correction $h_0$ ([log](checks/explicit_state_h0.log)) |
| [core_identities.py](checks/core_identities.py): Part K, Theorems 1 and 2, by brute-force counts | Exact at $p=31,37,103,199,409,601,1009,1303$, the diagonal of the kernel included; the correction term has rank four at each ([log](checks/core_identities.log)) |
| [partLM_checks.py](checks/partLM_checks.py): Parts L and M | Exact at 37, 61, 73, 97 for the single-phase formula of page L14; the factorization and multipliers of page L2 to $5\cdot10^{-15}$; the moment matrices of page L7 and the bulk moments of page L6 converge at the predicted rate; the sextic of page M6 equals the project's line function ([log](checks/partLM_checks.log)) |
| [s4_scan.py](checks/s4_scan.py): condition 2 of Part K at more primes | .968, .644, .530, .447, .402, .373, .353 at $p=103,\ldots,5023$, about $3p^{-1/4}$ ([log](checks/s4_scan.log)) |

**One correction.** The test on page I7 comes in two versions. The original note tried $\lambda=1$, which asks for $N_1\le1/3$. That fails at 16 of the 24 primes above, 5011 included. The version with $\lambda=4/5$ passes at all 24, so the paper now recommends it ([log](checks/explicit_state.log)).

The exact tests of Part K were rerun at 5023 and 5743 with identical output. Every exact program of Parts L and M reproduces its log, and the Lean file in [`lean`](lean) compiles with Lean 4.24.0. The middle-convolution arguments behind Theorems L1 and L2 (pages L3–L5 and L8–L10) were not checked; they need a specialist.

**What most needs an expert.** The monodromy and weight argument on pages I5–I6, the projective-fiber bounds on pages F6–F7 and H5–H6, and the curvature constants in PhaseDesigns, Part III, Sections 7–8. Finite computation cannot test these fully.

## Lean

[`lean/Radius.lean`](lean/Radius.lean) proves in Lean 4 the scalar step of the two-vector test on page M12: its conditions on the radius can be met exactly when $Ce<h(m-h)$ with $h=\min(d,m/2,CT)$. It was the first formal piece of the project. The geometric inputs and the all-primes bounds are not formalized. See its [README](lean/README.md).

The existence step of page I7 is proved in Lean, for every prime, in [`../Lean`](../Lean/README.md#local-existence-for-every-prime): explicit bounds at one state give an exact fiducial. Part K's Theorem 3, the six-column transfer test, is proved there too, for real matrices of any size. Both are connected, through the corollary on page K6, in a [conditional theorem for $p \equiv 7, 19 \pmod{24}$](../Lean/README.md#the-conditional-theorem-for-p--7-19-mod-24). It is stated for the map $F$ of page I2, and every input not proved in Lean is a named hypothesis. Since then $F(w_c) = \delta\mathbf 1$, the derivative $J$ at $w_c$, $JJ^\top = 36\bar G$ and the Gram identity of *PhaseDesigns* Part II, Section 2 have been proved in Lean too.

## Earlier drafts

[`earlier`](earlier) keeps nine drafts with their programs and data. Their prime counts are out of date; page J7 and Section 06 of Part J list the results that still matter. Some replay scripts expect the previous draft unpacked in a `prior` folder, in the order Prime-Phase-Designs, Quartic-Correction, Quartic-Rank, Continuation, Curvature, Degree, Incidence. The checksum list in a draft can name a `prior/*.zip` that is not here: it is the previous draft, already in the folder beside it. These older programs were not rerun when the folder was added.

| Draft | Subject |
| --- | --- |
| [Prime-Phase-Designs](earlier/Prime-Phase-Designs) | Cubic and quartic phases, real solutions through 523 |
| [Quartic-Correction](earlier/Quartic-Correction) | A fixed-inverse ball test that fails at 577 while Newton's method converges |
| [Quartic-Rank](earlier/Quartic-Rank) | Full derivative rank in three residue classes |
| [Continuation](earlier/Continuation) | 41 certified paths; singular points at 7 and 13 |
| [Curvature](earlier/Curvature) | Curvature at a positive minimum; sixfold symmetric solutions |
| [Degree](earlier/Degree) | Degree $-12$ at 19 and what it implies |
| [Incidence](earlier/Incidence) | Dimension of the solution set; when the resultant is negative |
| [Sign](earlier/Sign) | The negative resultant certified at 1213 |
| [Cancellation](earlier/Cancellation) | Selecting rows with a common zero; Hessian bounds |

The notes as they were delivered, before this reorganization, are in the Git history: folder `Research_V6` of commit `848d1ff`.

ChatGPT (GPT-6 Astra, OpenAI) wrote the thirteen parts and the Lean file and their programs under FatManLean's direction. Claude (Anthropic) reviewed, corrected and arranged them. The text and the code are under Apache 2.0 ([LICENSE](../LICENSE)).
