-- SPDX-License-Identifier: Apache-2.0
import CliffordOrbit.Small
import CliffordOrbit.Paper

open Finset ComplexConjugate
namespace CliffordOrbit.Fast
noncomputable section
set_option maxHeartbeats 3000000 in
lemma sparse_eval (t : ℝ) :
    lineTest (1 : ZMod 3) (sparse t) = (1 + (t:ℂ)^3)^2 := by
  rw [lineTest_eq_V, lineTestV_eq_sum_aJ (by decide) _ (by simp [vdir])]
  simp only [sum_triples, sum3, Fin.sum_univ_three, Fin.prod_univ_three, vdir,
    Matrix.cons_val, sparse, div_eq_mul_inv, show (2:ZMod 3)⁻¹ = 2 by apply inv_eq_of_mul_eq_one_right; decide]
  simp (config := {decide := true})
  ring

theorem ternary :
    ∃ z : ZMod 3 → ℂ, ∑ i, Complex.normSq (z i) = 1 ∧
      ∀ s : ZMod 3, s ≠ 0 → s ≠ -1 → lineTest s z = 3 / ((3:ℂ)+2) := by
  let g : ℝ → ℝ := fun t => 3 * (1+t^2)^3 - 5 * (1+t^3)^2
  have hg : Continuous g := by fun_prop
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num)
    hg.continuousOn (show (0:ℝ) ∈ Set.Icc (g 0) (g 1) by constructor <;> norm_num [g])
  change 3 * (1+t^2)^3 - 5 * (1+t^3)^2 = 0 at ht
  let r := (Real.sqrt (1+t^2))⁻¹
  have hp : 0 < 1+t^2 := by positivity
  have hr : r^2 = (1+t^2)⁻¹ := by unfold r; rw [inv_pow,Real.sq_sqrt hp.le]
  have hm : (∑ i, Complex.normSq (sparse t i)) = 1+t^2 := by
    rw [sum3R]
    simp [sparse,Complex.normSq_ofReal,show (2:ZMod 3) ≠ 0 by decide,
      show (2:ZMod 3) ≠ 1 by decide,sq]
  refine ⟨fun i => (r : ℂ) * sparse t i,?_,?_⟩
  · simp only [Complex.normSq_mul, Complex.normSq_ofReal, ← Finset.mul_sum, hm]
    rw [← sq, hr, inv_mul_cancel₀ hp.ne']
  · intro s h0 h1
    have hs := (show ∀ x : ZMod 3, x ≠ 0 → x ≠ -1 → x = 1 by decide) s h0 h1
    rw [hs,lineTest_smul,sparse_eval]
    have eq : r^6 * (1+t^3)^2 = 3 / (3+2) := by
      rw [show r^6 = (r^2)^3 by ring, hr]
      field_simp
      linarith
    have e := congrArg Complex.ofReal eq
    push_cast at e
    exact e
end
end CliffordOrbit.Fast
