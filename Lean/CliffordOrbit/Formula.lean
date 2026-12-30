-- SPDX-License-Identifier: Apache-2.0
import CliffordOrbit.Seed
import CliffordOrbit.Fast

namespace CliffordOrbit.Fast
noncomputable section
variable {p n : ℕ} [hp : Fact p.Prime]

def seed (c : ZMod p) : State p :=
  (EuclideanSpace.equiv (ZMod p) ℂ).symm fun i =>
    ((Real.sqrt p)⁻¹ : ℝ) * quartic c i

lemma mass_seed (c : ZMod p) : massSq (p := p) (seed c) = 1 := by
  have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  change (∑ i, Complex.normSq (((Real.sqrt p)⁻¹ : ℝ) * quartic c i)) = 1
  simp only [quartic,Complex.normSq_mul,Complex.normSq_ofReal,normSq_psi,mul_one,
    Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,← sq, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg p),mul_inv_cancel₀ hp0]

theorem residual_seed (h5 : 5 ≤ p) (s c : ZMod p) (hs : s ≠ 0) (hm : s ≠ -1)
    (hc : c ≠ 0) :
    (paperRow (vdir s) (seed c)).re = 4*((p:ℝ)-1)/(p*(p+2)) := by
  have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hr : ((Real.sqrt p)⁻¹)^6 = ((p:ℝ)⁻¹)^3 := by
    rw [show ((Real.sqrt p)⁻¹)^6 = (((Real.sqrt p)⁻¹)^2)^3 by ring, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg p)]
  have ht : lineTest s (seed c) =
      (((((p:ℝ)⁻¹)^3)*(p*(3*p-2)) : ℝ) : ℂ) := by
    change lineTest s (fun i => ((Real.sqrt p)⁻¹ : ℝ) * quartic c i) = _
    rw [lineTest_smul,raw_quartic h5 s c hs hm hc,← hr]
    push_cast
    ring
  rw [paperRow_eq (two_ne h5) _ (by simp [vdir]), ← lineTest_eq_V, ht, mass_seed]
  have rr : (p:ℝ) * ((p:ℝ)⁻¹ ^ 3 * (p*(3*p-2))) - 3*p/(p+2) * (1:ℝ)^3 =
      4*((p:ℝ)-1)/(p*(p+2)) := by field_simp; ring
  refine Eq.trans (b := (((p:ℝ) * ((p:ℝ)⁻¹ ^ 3 * (p*(3*p-2))) - 3*p/(p+2) * (1:ℝ)^3 : ℝ) : ℂ).re) ?_ rr
  push_cast
  rfl

end
end CliffordOrbit.Fast
