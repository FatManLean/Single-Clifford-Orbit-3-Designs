# Full-support certificates: 229 primes p ≡ 1 (mod 3) from 1303 through 5011

**Theorem.** For every prime $p \equiv 1 \pmod 3$ from 1303 through 5022, there is a unit vector whose orbit under the one-qudit Clifford group, with equal weights on distinct rays, is an exact complex projective 3-design.

[Statement and proof](Full-Support-Certificates.pdf) · [Fast generator and verifier](engine/README.md) · [LaTeX source](Full-Support-Certificates.tex) · [Replay log](exact_replay.jsonl) · [Toward every prime](#toward-every-prime-numerical)

**Research draft.** Independent review is pending. With the rest of this repository, every prime from 5 through 5022 has a single-orbit 3-design. The first open case is 5023. The folder keeps its original name; the certificates from 2521 on were added after the first 77, and the 42 from 4297 on came on 29 December 2026 with the [V6 research update](../Research_V6/README.md).

## Check it

You need Python 3.10 or later, NumPy and GCC. From this folder:

```sh
python3 -B direct_check.py                         # kernel against the definition of T_v, a few seconds
python3 -B verify_exact.py certs/cert_1303.json    # one prime, under 1.5 minutes
python3 -B engine/kernel_test.py                   # fast kernel against the definition, under a minute
python3 -B engine/verify.py certs/cert_4297.json   # one prime with the fast verifier, 5 to 10 minutes on two cores
python3 -B engine/verify_all.py                    # all 229
```

The last command first checks that `certs/` holds exactly the 229 primes. It uses the [fast verifier](engine/README.md) for the 56 certificates whose center is exactly even (all 42 from 4297 on) and `verify_exact.py` for the other 173. Its last line should read

```text
PASS 229 primes: 1303 to 5011; minimum margin 0.300683; all coordinates nonzero
```

The 187 certificates through 4273 take about 18 hours on two cores (estimated from four), and the 42 later ones about 4 to 5 more. `python3 -B verify_exact.py` with no argument checks all 229 with the stock verifier alone, which is several times slower on the last 42.

The fast kernel `exactV.c` needs an x86-64 processor with AVX-512 IFMA (Intel Ice Lake or later, AMD Zen 4 or later). On any other machine the verifier switches automatically to the scalar programs `exactS3.c` and `exactJ.c`. They give the same integers but take at least 20 times as long.

## What is checked

Each certificate gives $p$, $K$ (48 through $p=2683$, 46 from $p=2689$ through 4273, 52 from 4297 on), an integer center $X$ (the center is $X/2^K$) and $n=(p+5)/6$ active real coordinates. The verifier computes the $n$ test values and the $n \times n$ Jacobian at the center **exactly**, as integer polynomial values modulo primes recovered by the Chinese remainder theorem. It then checks the contraction inequalities in rational arithmetic. Floating point only proposes the preconditioner $C$, which is rounded to a dyadic matrix and used exactly. No rounding-error model is involved. It also checks that every coordinate stays nonzero on the certified box, so each zero has full support.

| Quantity | Over all 229 primes |
| --- | --- |
| Motion $\lVert CF(x_0)\rVert_\infty$ | at most 3.92×10<sup>-13</sup> |
| Defect $\lVert I-CJ\rVert_\infty$ | at most 7.38×10<sup>-12</sup> |
| Curvature term $\lVert C\rVert_\infty H\rho$ | at most 0.200 |
| Margin $\tfrac12-$ defect $-$ curvature term (must be positive) | 0.3006 (at 4957) to 0.4996 |

The [note](Full-Support-Certificates.pdf) derives $H=120p^4M^4+180pN^4$, proves that the inequalities give an exact zero, and explains the modular arithmetic and its bounds. The equations are those of the [orbit criterion](../PhaseDesigns.pdf) (P1), with the class representatives of [verify.py](../verify.py).

**Faster programs (29 December 2026).** [engine/](engine/README.md) holds a new generator and exact verifier for even centers. In the measured case, 4327, the search was 43 times faster and the exact check 5 times faster than the programs in this folder, and the check gave the same result to every digit. They produced the certificates from 4297 on.

**Faster stock kernel (23 December 2026).** `exactV.c` was rewritten for speed. It returns the same integers, and `verify_exact.py` uses the same inequalities and moduli rule. For most certificates from 2671 through 4273, the active coordinates lie in a window of consecutive positions narrow enough for the derivative step to use shorter transforms. On those it is about three times as fast as the earlier kernel. The exceptions are 2677, 3673, 3697, 3769 and the primes from 3793 through 4093, whose windows are too wide for this. Since 25 December 2026 the derivative step also runs only on the moduli the derivatives need (usually one fewer than the values need); the lifted integers are unchanged, checked on the certificates for 1303 and 3709, and the replay took 30% less time at 1303 and 18% less at 3709. The [note](Full-Support-Certificates.pdf) (Section 3) lists the comparisons between the two.

## Files

| File | Contents |
| --- | --- |
| `certs/cert_p.json` | `p`, `K`, the integer center `X` as `[re, im]` pairs, the `active` real coordinates (index `j < p` is Re of entry `j`, `j ≥ p` is Im of entry `j − p`). Some earlier files also hold `c`, the quartic class used in the search; the verifier ignores it |
| `verify_exact.py` | The proof check |
| `exactV.py`, `exactV.c` | Exact test values and Jacobian by the Chinese remainder theorem |
| `exactS3.c`, `exactJ.c` | Portable scalar versions of the same computation |
| `representatives.py` | One representative per class of line tests |
| `direct_check.py` | Compares the kernel with a direct enumeration of $T_v$ at small primes |
| `exact_replay.jsonl` | One line per prime for all 229: output of `verify_exact.py` through 4273 and of `engine/verify.py` from 4297 on |
| `engine/` | Fast generator and exact verifier for even centers, a driver for all 229 certificates and kernel tests |
| `search/` | How the centers were found (Newton's method from the quartic phase; `candidate.py` from 2671 through 4273; `engine/generate.py` from 4297 on). Not needed for the proof |

## What to review first

1. The orbit criterion and the equivalence of the implemented equations (P1 of [PhaseDesigns.pdf](../PhaseDesigns.pdf)).
2. The curvature bound $H$ and the contraction argument (Section 2 of the note).
3. The modular programs (Section 3 of the note). `direct_check.py`, `engine/kernel_test.py` and the portable programs are independent cross-checks.

## Toward every prime (numerical)

Section 6 of the note and the folder [toward_every_prime](toward_every_prime) collect floating-point evidence. **This is not a proof.** It uses the closed-form Jacobian at the quartic phase from Part II of [PhaseDesigns.pdf](../PhaseDesigns.pdf).

- At $p = 9973$, Newton's method from the quartic phase converges for both phase classes. With the curvature measured along two directions the Kantorovich ratio is 0.018, against a limit of 0.5 (`large_prime_checks.jsonl`). The worst case found by power iteration is about five times larger, which would put the ratio near 0.1.
- The smallest singular value of the Jacobian levels off with $p$: about 3.05 for $p \equiv 7, 19 \pmod{24}$, 2.3 to 2.4 for $p \equiv 13$ and 1.06 to 1.10 for $p \equiv 1$ (`sigma_scan_1mod24.log`).
- For $p \equiv 7, 19 \pmod{24}$ the whole spectrum matches an explicit limit law. Its lower edge gives $\sigma_{\min} \to 6\sqrt{1-\sqrt5/3} \approx 3.03$ (`limit_law.log`).

A proof for every prime in a residue class needs a uniform lower bound on that smallest singular value and a curvature bound. For $p \equiv 7, 19 \pmod{24}$ the note shows that a ratio of the two up to about 75 would be enough. Along two directions the measured ratio is about 4. **Correction:** an earlier version reported that as the ratio. Power iteration over all directions finds curvature about 60–70 at $p \le 409$, so the worst-case ratio is about 20–25, still well below 75. These bounds are open.

[toward_every_prime/reduction](toward_every_prime/reduction/README.md) reduces the spectral bound for $p \equiv 7, 19 \pmod{24}$ to one inequality for an explicit finite-field matrix, checked numerically for every prime of the class up to 30000 and at primes up to 10⁶. Its [note](toward_every_prime/reduction/Reduction-Note.pdf) states the conditional theorem. Its main result is conditional: if one affine-invariant Kantorovich inequality holds for every prime p ≡ 1 (mod 3) above the certified range, at the quartic phase (or the quintic phase when p ≢ 1 mod 5), then every prime has a single-orbit 3-design. The inequality needs no spectral gap of fixed size, and its measured value falls like 1/√p in every residue class. It is not proved.

The [V6 research update](../Research_V6/README.md) goes further by other routes: it proves that the averaged derivative has full rank at every prime p ≡ 1 (mod 3), gives several weaker sufficient tests at a corrected state, and, for p ≡ 7, 19 (mod 24), writes down an explicit correction whose linear error is bounded at every prime. The universal statement is still open.

Run `python3 -B check_large.py 9973` (about 17 minutes, 3.3 GB of memory), `python3 -B sigma_scan.py 9721` or `python3 -B limit_law.py 7759` inside that folder. They need NumPy and GCC with OpenMP.
