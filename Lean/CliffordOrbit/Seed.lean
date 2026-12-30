-- SPDX-License-Identifier: Apache-2.0
import CliffordOrbit.Paper

open Finset ComplexConjugate
namespace CliffordOrbit.Fast
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

def mid (s h b : ZMod p) : Fin 3 → ZMod p := fun j => h + b * wdir s j

/-- No non-isotropic hypothesis. The midpoint is always parametrized by two scalars. -/
lemma midpoint_sum (s : ZMod p) (h3 : (3 : ZMod p) ≠ 0) (f : (Fin 3 → ZMod p) → ℂ) :
    (∑ J, if ∑ i, vdir s i * J i = 0 then f J else 0) =
    ∑ b, ∑ h, f (mid s h b) := by
  rw [← Finset.sum_filter, ← Fintype.sum_prod_type (fun bh : ZMod p × ZMod p => f (mid s bh.2 bh.1))]
  symm
  refine Finset.sum_bij (fun bh _ => mid s bh.2 bh.1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro bh _
    simp only [mem_filter, mem_univ, true_and, Fin.sum_univ_three, mid, wdir, vdir,
      Matrix.cons_val]
    ring
  · rintro ⟨b,h⟩ _ ⟨d,k⟩ _ he
    have e1 := congrFun he 1
    have e2 := congrFun he 2
    simp only [mid, wdir, Matrix.cons_val] at e1 e2
    have e : 3 * (b-d) = 0 := by linear_combination e2 - e1
    have hb := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left h3)
    subst d
    have hk : h = k := by linear_combination e1
    rw [hk]
  · intro J hj
    have hj' := (mem_filter.mp hj).2
    simp only [Fin.sum_univ_three, vdir, Matrix.cons_val] at hj'
    let b := (J 2 - J 1) / 3
    have hb : 3 * b = J 2 - J 1 := by unfold b; field_simp
    refine ⟨(b,J 1 + b * (s+2)),mem_univ _,?_⟩
    funext i
    fin_cases i <;> simp [mid,wdir]
    · linear_combination (s+1)*hb - hj'
    · ring
    · linear_combination hb

lemma all_lines (h5 : 5 ≤ p) (s : ZMod p) (z : ZMod p → ℂ) :
    lineTest s z = ∑ a, ∑ b, ∑ h,
      (∏ j, z (Aof s h b a j)) * conj (∏ j, z (Bof s h b a j)) := by
  have h2 := two_ne (p := p) h5
  rw [lineTest_eq_V, lineTestV_eq_sum_aJ h2 _ (by simp [vdir])]
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft₀ 2 h2) _ _ fun a => ?_
  rw [midpoint_sum s (three_ne h5)]
  refine sum_congr rfl fun b _ => sum_congr rfl fun h _ => ?_
  rw [Finset.prod_mul_distrib, map_prod]
  congr 1 <;> refine Finset.prod_congr rfl fun i _ => ?_ <;>
    try (apply congrArg (starRingEnd ℂ))
  all_goals
    congr 1
    simp only [Aof, Bof, mid, Equiv.mulLeft₀_apply]
    field_simp

def quartic (c x : ZMod p) : ℂ := psi (-c * x ^ 4)

set_option maxHeartbeats 3000000 in
lemma phase (c s h b a : ZMod p) :
    (∏ j, quartic c (Aof s h b a j)) * conj (∏ j, quartic c (Bof s h b a j)) =
      psi (h * (c * 24 * (s * (-1-s)) * Dpoly b a)) := by
  simp only [Fin.prod_univ_three, quartic, conj_psi, ← psi_add]
  congr 1
  simp only [Aof, Bof, vdir, wdir, Matrix.cons_val, Dpoly]
  ring

theorem raw_quartic (h5 : 5 ≤ p) (s c : ZMod p) (hs : s ≠ 0) (hm : s ≠ -1)
    (hc : c ≠ 0) :
    lineTest s (quartic c) = (p:ℂ) * (3*p-2) := by
  have h24 : (24 : ZMod p) ≠ 0 := by
    rw [show (24 : ZMod p) = 2*2*6 by ring]
    exact mul_ne_zero (mul_ne_zero (two_ne h5) (two_ne h5)) (six_ne h5)
  have hK : c * 24 * (s * (-1-s)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hc h24) (mul_ne_zero hs (sub_ne_zero.mpr hm.symm))
  rw [all_lines h5, Finset.sum_comm]
  simp only [phase, sum_psi_mul, mul_eq_zero, hK, false_or]
  have sum := sum_Fw_all (p := p) (three_ne h5) (six_ne h5)
  simp only [Fw, sum_sub_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one] at sum
  linear_combination sum

end
end CliffordOrbit.Fast
