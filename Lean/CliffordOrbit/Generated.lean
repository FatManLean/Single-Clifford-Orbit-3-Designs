-- SPDX-License-Identifier: Apache-2.0
import CliffordOrbit.AllPrimes

namespace CliffordOrbit.Fast
noncomputable section
variable {p n : ℕ} [hp : Fact p.Prime]

/-- The exact correction constraint in physical coordinates. Minimality
is imposed in complex Euclidean norm among horizontal solutions. -/
def frozen (rows : Fin n → ZMod p) (c : ZMod p) (B : RVec n →L[ℝ] State p) : Prop :=
  let J := fderiv ℝ (values rows) (seed c)
  let horizontal := fun u : State p => ∑ i, (starRingEnd ℂ) (seed c i) * u i = 0
  ∀ v, horizontal (B v) ∧ J (B v) = -v ∧
    ∀ u, horizontal u → J u = -v → ‖B v‖ ≤ ‖u‖

/-- Exact cancellation in the first linearization. -/
theorem first_linear (rows : Fin n → ZMod p) (c : ZMod p) (B : RVec n →L[ℝ] State p)
    (hf : frozen rows c B) (rounder : ℝ → ℤ) (K : ℕ) :
    values rows (seed c) + fderiv ℝ (values rows) (seed c)
      (proposal rows c B rounder K 1 - seed c) = 0 := by
  simp only [proposal,if_true,add_sub_cancel_left,(hf (values rows (seed c))).2.1,add_neg_cancel]

/-- Precise extra obligation if the centers must come from the quartic iteration.
The analytic certificate itself does not need to know where a center came from. -/
def Generated (w : Witness p n) : Prop :=
  ∃ (c : ZMod p) (B : RVec n →L[ℝ] State p) (rnd : ℝ → ℤ) (steps : ℕ),
    c ≠ 0 ∧ (∀ i, w.rows i ≠ 0 ∧ w.rows i ≠ -1) ∧
    (∀ t, |(rnd t : ℝ) - t| ≤ 1/2) ∧ frozen w.rows c B ∧
    w.X = encode rnd w.K (proposal w.rows c B rnd w.K (steps+1))

def UniformRun : Prop :=
  ∀ (q : ℕ) [Fact q.Prime], 5 ≤ q → q % 3 = 1 →
    ∃ w : Witness q ((q+5)/6), Generated w

theorem all_primes_of_formula (runs : UniformRun) : AllLines := by
  apply all_primes_of_certificates
  intro q hq h5 h1
  obtain ⟨w,_⟩ := runs q h5 h1
  exact ⟨w⟩

end
end CliffordOrbit.Fast
