# Lean 4: the scalar step of the two-vector test (Every-Prime, page M12)

Lean 4.24.0 (the version in `lean-toolchain`), standard library only. From this folder run

    lean Radius.lean

Require exit code 0 and compare the three axiom reports with `check.log`. Claude compiled it with the official Lean 4.24.0 release on 29 December 2026: exit code 0 in about 2 seconds, and the axiom reports match `check.log` exactly (only `propext`, `Classical.choice` and `Quot.sound`, no `sorry`).
The statements use Lean.Grind.Field and the compatible ordered ring and
linear order classes. No real-analysis library is needed for this algebra.
The theorem is generic. No concrete real or Clifford instantiation is supplied.

## Exact bounded-radius test

Take e > 0, C > 0, m > 0, d > 0. Let T > 0 be the largest squared radius
on which the strong solve, nonvanishing requirement and remainder bound
are guaranteed. Put t = r². The two scalar conditions of M12 become

    e + C t² < m t,      C t < d,      0 < t ≤ T.

Define h = min(d, m/2, C T). In Lean the minimum is specified by three
upper bounds and equality with at least one bound. The theorem cappedThreshold
proves the conditions are feasible if and only if

    C e < h (m - h).

For necessity put x=Ct. Multiplication by C gives Ce < x(m-x).
If h=m/2, the loss from the maximum is (h-x)². Otherwise x ≤ h,
and h(m-h) - x(m-x) = (h-x)(m-h-x) ≥ 0.
For sufficiency take t=e/(m-h). Then Ct<h, so t<T and Ct<d.
Also e=(m-h)t, which proves the radial inequality. The construction
uses no square root. To apply M12 over the reals use r = sqrt(t).
When C=0, handle the case separately by e<mT and t=T for d>0.
That last observation is outside the checked capped theorem.

The file also proves exactThreshold without a radius cap and constructRadius
for any admissible h. The rational example uses e=3/20, C=m=1, d=1/4.
The old suggested t=3/10 fails. The new t=1/5 succeeds. This example is
a scalar comparison, not observed prime data.

## Next formal target

Fix the actual prime-indexed construction before searching for bounds.
Prove that the strong chart exists through squared radius T(p), that the
two specified odd vectors give m(p) and d(p), and that C(p) controls
the entire disk. Then prove the scalar gap above, or exhibit a smaller
positive h ≤ d and h ≤ C T with the same strict gap. The latter suffices
even if the exact minimum is hard to compute. The topology on M12 and
the line criterion also need formal proofs for an end-to-end result.

An automated search can try polynomial identities and bounds as candidate
Lean proofs. Keep all three geometric inputs visible as goals. Never turn
them into axioms or treat finite samples as a proof for arbitrary p.
No all-primes bound, topology proof or large-scale tactic search is claimed.

Written by ChatGPT (OpenAI) as Part N of its 29 December 2026 delivery. It is under Apache 2.0, like the rest of the repository ([LICENSE](../../LICENSE)).
