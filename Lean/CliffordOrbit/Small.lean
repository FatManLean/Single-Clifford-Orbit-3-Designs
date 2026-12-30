-- SPDX-License-Identifier: Apache-2.0
import CliffordOrbit.TwoModThree
open Finset ComplexConjugate
namespace CliffordOrbit.Fast
noncomputable section

theorem binary :
    ∃ z : ZMod 2 → ℂ, ∑ i, Complex.normSq (z i) = 1 ∧
      ∀ s : ZMod 2, s ≠ 0 → s ≠ -1 → lineTest s z = 3 / ((2:ℂ)+2) := by
  refine ⟨fun i => if i = 0 then 1 else 0, ?_, ?_⟩
  · simp
  · intro s h0 h1
    exact False.elim ((show ∀ x : ZMod 2, x ≠ 0 → x ≠ -1 → False by decide) s h0 h1)

def sparse (t : ℝ) (i : ZMod 3) : ℂ := if i = 0 then 1 else if i = 1 then t else 0

lemma sum3 (f : ZMod 3 → ℂ) : ∑ i,f i = f 0 + f 1 + f 2 := by
  change (∑ i : Fin 3, f i) = _
  rw [Fin.sum_univ_three]

lemma sum3R (f : ZMod 3 → ℝ) : ∑ i,f i = f 0 + f 1 + f 2 := by
  change (∑ i : Fin 3, f i) = _
  rw [Fin.sum_univ_three]

lemma sum_triples (f : (Fin 3 → ZMod 3) → ℂ) :
    ∑ J, f J = ∑ a, ∑ b, ∑ c, f ![a,b,c] := by
  let e : (ZMod 3 × ZMod 3 × ZMod 3) ≃ (Fin 3 → ZMod 3) :=
    { toFun := fun x => ![x.1,x.2.1,x.2.2]
      invFun := fun f => (f 0,f 1,f 2)
      left_inv := by intro x; rfl
      right_inv := by intro f; funext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rfl

end
end CliffordOrbit.Fast
