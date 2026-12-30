import CliffordOrbit.Certificate

/-!
# One row per class of directions

`Every-Prime.pdf` (page E1) uses one row for each direction `v = (1, s, −1 − s)` up to
permutation and scaling, `F_v(x) = p R_v(x) − 3p/(p+2) ‖x‖⁶`. This file shows that the line test
depends only on that class (`lineTest_of_reflTransGen`): permuting the coordinates of `v`, or
scaling `v`, does not change `R_v(z)`, for every vector `z`. So a zero of the reduced map `F` is a
zero of every line test (`fiducial_of_redResidual_zero`).

`exists_fiducial_of_horizontal_certificate` is the certificate theorem of `Certificate.lean` for the
reduced map, on an affine space `y + Φ(ℝ^ν)` (the paper's horizontal space through `y`), in the
paper's normalization.
-/

open Finset ComplexConjugate Metric

namespace CliffordOrbit

variable {p : ℕ} [hp : Fact p.Prime]

open Classical in
/-- The line test for an arbitrary direction `v`. -/
noncomputable def lineTestV (v : Fin 3 → ZMod p) (z : ZMod p → ℂ) : ℂ :=
  ∑ A : Fin 3 → ZMod p, ∑ B : Fin 3 → ZMod p,
    if (∃ t : ZMod p, ∀ j, B j - A j = t * v j) ∧ ∑ j, v j * (A j + B j) = 0 then
      (∏ j, z (A j)) * conj (∏ j, z (B j))
    else 0

lemma lineTest_eq_V (s : ZMod p) (z : ZMod p → ℂ) : lineTest s z = lineTestV (vdir s) z := rfl

lemma lineTestV_smul (v : Fin 3 → ZMod p) (c : ZMod p) (hc : c ≠ 0) (z : ZMod p → ℂ) :
    lineTestV (c • v) z = lineTestV v z := by
  unfold lineTestV
  refine sum_congr rfl fun A _ => sum_congr rfl fun B _ => ?_
  refine if_congr ?_ rfl rfl
  simp only [Pi.smul_apply, smul_eq_mul]
  constructor
  · rintro ⟨⟨t, ht⟩, hs⟩
    refine ⟨⟨t * c, fun j => by rw [ht j]; ring⟩, ?_⟩
    have : c * ∑ j, v j * (A j + B j) = 0 := by
      rw [Finset.mul_sum]
      rw [← hs]
      refine sum_congr rfl fun j _ => ?_
      ring
    exact (mul_eq_zero.mp this).resolve_left hc
  · rintro ⟨⟨t, ht⟩, hs⟩
    refine ⟨⟨t * c⁻¹, fun j => by rw [ht j]; field_simp⟩, ?_⟩
    calc ∑ j, c * v j * (A j + B j) = c * ∑ j, v j * (A j + B j) := by
          rw [Finset.mul_sum]
          refine sum_congr rfl fun j _ => ?_
          ring
      _ = 0 := by rw [hs, mul_zero]

lemma lineTestV_perm (v : Fin 3 → ZMod p) (σ : Equiv.Perm (Fin 3)) (z : ZMod p → ℂ) :
    lineTestV (v ∘ σ) z = lineTestV v z := by
  let e : (Fin 3 → ZMod p) ≃ (Fin 3 → ZMod p) :=
    { toFun := fun A => A ∘ σ
      invFun := fun A => A ∘ σ.symm
      left_inv := fun A => by funext j; simp
      right_inv := fun A => by funext j; simp }
  unfold lineTestV
  refine (Fintype.sum_equiv e.symm _ _ fun A => ?_)
  refine (Fintype.sum_equiv e.symm _ _ fun B => ?_)
  have hprod : ∀ X : Fin 3 → ZMod p, ∏ j, z ((e.symm X) j) = ∏ j, z (X j) := by
    intro X
    exact Equiv.prod_comp σ.symm (fun j => z (X j))
  have hsum : ∑ j, (v ∘ σ) j * (A j + B j) =
      ∑ j, v j * ((e.symm A) j + (e.symm B) j) := by
    rw [← Equiv.sum_comp σ (fun j => v j * ((e.symm A) j + (e.symm B) j))]
    refine sum_congr rfl fun j _ => ?_
    simp [e]
  refine if_congr ?_ (by rw [hprod, hprod]) rfl
  constructor
  · rintro ⟨⟨t, ht⟩, hs⟩
    refine ⟨⟨t, fun j => ?_⟩, by rw [← hsum]; exact hs⟩
    have := ht (σ.symm j)
    simpa [e] using this
  · rintro ⟨⟨t, ht⟩, hs⟩
    refine ⟨⟨t, fun j => ?_⟩, by rw [hsum]; exact hs⟩
    have := ht (σ j)
    simpa [e] using this

lemma vdir_neg_one_sub (s : ZMod p) : vdir (-1 - s) = vdir s ∘ (Equiv.swap 1 2) := by
  funext j
  fin_cases j <;> simp [vdir, Equiv.swap_apply_def]

lemma vdir_inv (s : ZMod p) (hs : s ≠ 0) : vdir s⁻¹ = s⁻¹ • (vdir s ∘ (Equiv.swap 0 1)) := by
  funext j
  fin_cases j <;> simp [vdir, Equiv.swap_apply_def] <;> field_simp
  ring

lemma lineTest_neg_one_sub (s : ZMod p) (z : ZMod p → ℂ) :
    lineTest (-1 - s) z = lineTest s z := by
  rw [lineTest_eq_V, lineTest_eq_V, vdir_neg_one_sub, lineTestV_perm]

lemma lineTest_inv (s : ZMod p) (hs : s ≠ 0) (z : ZMod p → ℂ) :
    lineTest s⁻¹ z = lineTest s z := by
  rw [lineTest_eq_V, lineTest_eq_V, vdir_inv s hs, lineTestV_smul _ _ (inv_ne_zero hs),
    lineTestV_perm]

/-- One step between directions in the same class: `s ↦ 1/s` or `s ↦ −1 − s`. -/
def RowStep (s r : ZMod p) : Prop := r = s⁻¹ ∨ r = -1 - s

lemma lineTest_of_reflTransGen {s r : ZMod p} (h : Relation.ReflTransGen RowStep s r)
    (hs0 : s ≠ 0) (hs1 : s ≠ -1) (z : ZMod p → ℂ) :
    lineTest r z = lineTest s z ∧ r ≠ 0 ∧ r ≠ -1 := by
  induction h with
  | refl => exact ⟨rfl, hs0, hs1⟩
  | tail _ hstep ih =>
    obtain ⟨ih1, ih0, ihm⟩ := ih
    rcases hstep with rfl | rfl
    · refine ⟨by rw [lineTest_inv _ ih0, ih1], inv_ne_zero ih0, ?_⟩
      intro h
      apply ihm
      have := congrArg (·⁻¹) h
      simpa using this
    · refine ⟨by rw [lineTest_neg_one_sub, ih1], ?_, ?_⟩
      · intro h
        apply ihm
        linear_combination -h
      · intro h
        apply ih0
        linear_combination -h

/-! ### The reduced map -/

section reduced

variable {ρ : Type*} [Fintype ρ]

/-- The paper's map: one row `F_r(x) = p (Re R_{s_r}(x) − 3/(p+2) ‖x‖⁶)` for each row label `r`,
with direction `rowOf r`. -/
noncomputable def redResidual (rowOf : ρ → ZMod p) (z : EuclideanSpace ℂ (ZMod p)) :
    EuclideanSpace ℝ ρ :=
  (EuclideanSpace.equiv ρ ℝ).symm fun r =>
    (p : ℝ) * ((lineTest (rowOf r) z).re - 3 / ((p : ℝ) + 2) * massSq (p := p) z ^ 3)

/-- A nonzero zero of the reduced map gives an exact fiducial, when every direction is in the
class of some row. -/
theorem fiducial_of_redResidual_zero (rowOf : ρ → ZMod p)
    (hcover : ∀ s : ZMod p, s ≠ 0 → s ≠ -1 → ∃ r, Relation.ReflTransGen RowStep s (rowOf r))
    (x : EuclideanSpace ℂ (ZMod p)) (hx : 0 < ‖x‖) (h : redResidual rowOf x = 0) :
    ∃ z : ZMod p → ℂ, ∑ i, Complex.normSq (z i) = 1 ∧
      ∀ s : ZMod p, s ≠ 0 → s ≠ -1 → lineTest s z = 3 / ((p : ℂ) + 2) := by
  refine fiducial_of_residual_zero x hx ?_
  ext ⟨s, hs0, hs1⟩
  obtain ⟨r, hr⟩ := hcover s hs0 hs1
  have hrow := (lineTest_of_reflTransGen hr hs0 hs1 x).1
  have h1 := congrArg (fun v => (EuclideanSpace.equiv ρ ℝ) v r) h
  simp only [redResidual, ContinuousLinearEquiv.apply_symm_apply, map_zero] at h1
  change (p : ℝ) * ((lineTest (rowOf r) x).re - 3 / ((p : ℝ) + 2) * massSq (p := p) x ^ 3) = 0
    at h1
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have h2 := (mul_eq_zero.mp h1).resolve_left hp0
  rw [hrow] at h2
  change (lineTest s x).re - 3 / ((p : ℝ) + 2) * massSq (p := p) x ^ 3 = 0
  exact h2

lemma differentiable_redResidual (rowOf : ρ → ZMod p) :
    Differentiable ℝ (redResidual (p := p) rowOf) := by
  unfold redResidual
  refine (EuclideanSpace.equiv ρ ℝ).symm.differentiable.comp ?_
  refine differentiable_pi.mpr fun r => ?_
  have h3 : Differentiable ℝ (fun z : EuclideanSpace ℂ (ZMod p) => massSq (p := p) z ^ 3) := by
    have e : (fun z : EuclideanSpace ℂ (ZMod p) => massSq (p := p) z ^ 3) =
        fun z => massSq (p := p) z * massSq (p := p) z * massSq (p := p) z := by
      funext z
      ring
    rw [e]
    exact (differentiable_massSq.mul differentiable_massSq).mul differentiable_massSq
  exact ((Complex.reCLM.differentiable.comp (differentiable_lineTest (rowOf r))).sub
    (h3.const_mul _)).const_mul _

/-- **Exact fiducial from local data on a horizontal space, in the paper's normalization.**
Let `Φ : ℝ^ν → ℂ^p` be linear with `‖Φ‖ ≤ 1` (for instance an orthonormal basis of the
horizontal space) and put `F̃(c) = F(y + Φ c)` for the reduced map `F`. If a right inverse `B` of
`A` satisfies the bounds of `exists_zero_of_newton` for `F̃` at `0`, and `t < ‖y‖`, then some
unit vector has every line test equal to `3/(p+2)`. -/
theorem exists_fiducial_of_horizontal_certificate {ν : Type*} [Fintype ν]
    (rowOf : ρ → ZMod p)
    (hcover : ∀ s : ZMod p, s ≠ 0 → s ≠ -1 → ∃ r, Relation.ReflTransGen RowStep s (rowOf r))
    (y : EuclideanSpace ℂ (ZMod p))
    (Φ : EuclideanSpace ℝ ν →L[ℝ] EuclideanSpace ℂ (ZMod p)) (hΦ : ‖Φ‖ ≤ 1)
    (A : EuclideanSpace ℝ ν →L[ℝ] EuclideanSpace ℝ ρ)
    (B : EuclideanSpace ℝ ρ →L[ℝ] EuclideanSpace ℝ ν) (t M : ℝ)
    (hAB : ∀ g, A (B g) = g)
    (hL : ∀ c ∈ closedBall (0 : EuclideanSpace ℝ ν) t,
      ‖fderiv ℝ (fun c => redResidual rowOf (y + Φ c)) c - A‖ ≤ M * ‖c‖)
    (hM : 0 ≤ M) (ht : 0 ≤ t) (hty : t < ‖y‖) (hκ : ‖B‖ * M * t < 1)
    (hsmall : ‖B (redResidual rowOf y)‖ ≤ t - ‖B‖ * M * t ^ 2 / 2) :
    ∃ z : ZMod p → ℂ, ∑ i, Complex.normSq (z i) = 1 ∧
      ∀ s : ZMod p, s ≠ 0 → s ≠ -1 → lineTest s z = 3 / ((p : ℂ) + 2) := by
  set Ft : EuclideanSpace ℝ ν → EuclideanSpace ℝ ρ := fun c => redResidual rowOf (y + Φ c)
    with hFt
  have hdiff : Differentiable ℝ Ft :=
    (differentiable_redResidual rowOf).comp ((differentiable_const y).add Φ.differentiable)
  obtain ⟨c, hc, hzero⟩ := exists_zero_of_newton (y := (0 : EuclideanSpace ℝ ν)) A B hAB
    (fun x _ => (hdiff x).hasFDerivAt) (by simpa using hL) hM ht hκ
    (by simpa [hFt] using hsmall)
  have hc' : ‖c‖ ≤ t := by simpa using hc
  have hxpos : 0 < ‖y + Φ c‖ := by
    have h1 : ‖y‖ - ‖Φ c‖ ≤ ‖y + Φ c‖ := by
      have := norm_sub_norm_le y (-Φ c)
      simpa [sub_neg_eq_add] using this
    have h2 : ‖Φ c‖ ≤ t := (Φ.le_opNorm c).trans (by nlinarith [norm_nonneg c, norm_nonneg Φ])
    linarith
  exact fiducial_of_redResidual_zero rowOf hcover (y + Φ c) hxpos hzero

end reduced

end CliffordOrbit
