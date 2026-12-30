-- SPDX-License-Identifier: Apache-2.0
import CliffordOrbit.Formula
import CliffordOrbit.Three

namespace CliffordOrbit.Fast
noncomputable section
variable {p n : ℕ} [hp : Fact p.Prime]

/-- Encoded dyadic center. For a nearest rounding rule, ties may be chosen
by the caller. The formula below is over the exact reals. -/
def encode (rounder : ℝ → ℤ) (K : ℕ) (y : State p) (i : ZMod p) : ℤ × ℤ :=
  (rounder (2^K * (y i).re), rounder (2^K * (y i).im))

def values (rows : Fin n → ZMod p) (z : State p) : RVec n :=
  EuclideanSpace.equiv (Fin n) ℝ (paperMap rows z)

/-- B denotes the frozen correction operator including the minus sign.
The accumulator stays unrounded, while residuals after step one are
evaluated at rounded points. -/
def proposal (rows : Fin n → ZMod p) (c : ZMod p) (B : RVec n →L[ℝ] State p)
    (rounder : ℝ → ℤ) (K : ℕ) : ℕ → State p
  | 0 => seed c
  | j+1 =>
    let y := proposal rows c B rounder K j
    let v := if j = 0 then y else center K (encode rounder K y)
    y + B (values rows v)

theorem first_step (h5 : 5 ≤ p) (rows : Fin n → ZMod p)
    (valid : ∀ i, rows i ≠ 0 ∧ rows i ≠ -1) (c : ZMod p) (hc : c ≠ 0)
    (B : RVec n →L[ℝ] State p) (rounder : ℝ → ℤ) (K : ℕ) :
    proposal rows c B rounder K 1 =
      seed c + B (fun _ => 4*((p:ℝ)-1)/(p*(p+2))) := by
  have hval : values rows (seed c) = fun _ => 4*((p:ℝ)-1)/(p*(p+2)) := by
    funext i
    exact residual_seed h5 (rows i) c (valid i).1 (valid i).2 hc
  simp only [proposal,if_true,hval]

theorem seed_not_zero (h5 : 5 ≤ p) (s c : ZMod p) (hs : s ≠ 0) (hm : s ≠ -1)
    (hc : c ≠ 0) : 0 < (paperRow (vdir s) (seed c)).re := by
  rw [residual_seed h5 s c hs hm hc]
  have hp5 : (5:ℝ) ≤ p := by exact_mod_cast h5
  have : 0 < (p:ℝ)-1 := by linarith
  positivity

/-- A syntactically explicit all-primes target. At p=2 the line test is vacuous. -/
def AllLines : Prop := ∀ (p : ℕ) [Fact p.Prime], Good p

theorem all_primes_of_certificates (h : SplitCertificates) : AllLines := by
  intro q hq
  by_cases h5 : 5 ≤ q
  · exact all_ge_five h h5
  have hq2 := hq.out.two_le
  have h4 : q ≠ 4 := by
    intro he
    have ht := hq.out
    rw [he] at ht
    exact (by decide : ¬Nat.Prime 4) ht
  rcases (show q = 2 ∨ q = 3 by omega) with rfl | rfl
  · exact binary
  · exact ternary

end
end CliffordOrbit.Fast
