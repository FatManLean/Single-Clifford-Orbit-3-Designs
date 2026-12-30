import CliffordOrbit.TwoModThree
import CliffordOrbit.Existence
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# From local data at one state to an exact fiducial, for any prime

The residual map sends `z ∈ ℂ^p` to the vector of `Re R_s(z) − 3/(p+2) · ‖z‖⁶` over the rows
`s ∉ {0, −1}`. Its zeros other than `0` give exact fiducials (`fiducial_of_residual_zero`):
every line test `R_s` is real (`lineTest_conj`), and the line tests are homogeneous of degree six.

`exists_fiducial_of_certificate` combines this with the local existence theorem of
`CliffordOrbit.Existence`: explicit bounds at one state `y` give an exact fiducial. This holds for
every prime `p`, in either residue class mod 3. It is the step on page I7 of `Every-Prime.pdf`.
-/

open Finset ComplexConjugate Metric

namespace CliffordOrbit

variable {p : ℕ} [hp : Fact p.Prime]

/-- The rows `s ∉ {0, −1}` of the line test. -/
abbrev Rows (p : ℕ) := {s : ZMod p // s ≠ 0 ∧ s ≠ -1}

/-- `Σ |z_x|²`. -/
noncomputable def massSq (z : ZMod p → ℂ) : ℝ := ∑ x, Complex.normSq (z x)

/-- The residual map `z ↦ (Re R_s(z) − 3/(p+2) · (Σ |z_x|²)³)_s`. -/
noncomputable def residual (z : EuclideanSpace ℂ (ZMod p)) : EuclideanSpace ℝ (Rows p) :=
  (EuclideanSpace.equiv (Rows p) ℝ).symm fun s =>
    (lineTest s.1 z).re - 3 / ((p : ℝ) + 2) * massSq (p := p) z ^ 3

lemma cond_symm (s : ZMod p) (A B : Fin 3 → ZMod p) :
    ((∃ t : ZMod p, ∀ j, B j - A j = t * vdir s j) ∧ ∑ j, vdir s j * (A j + B j) = 0) ↔
      ((∃ t : ZMod p, ∀ j, A j - B j = t * vdir s j) ∧ ∑ j, vdir s j * (B j + A j) = 0) := by
  constructor
  · rintro ⟨⟨t, ht⟩, hs⟩
    refine ⟨⟨-t, fun j => ?_⟩, ?_⟩
    · have := ht j
      linear_combination -this
    · simpa only [add_comm] using hs
  · rintro ⟨⟨t, ht⟩, hs⟩
    refine ⟨⟨-t, fun j => ?_⟩, ?_⟩
    · have := ht j
      linear_combination -this
    · simpa only [add_comm] using hs

/-- Every line test is real. -/
lemma lineTest_conj (s : ZMod p) (z : ZMod p → ℂ) : conj (lineTest s z) = lineTest s z := by
  unfold lineTest
  simp only [map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun A _ => ?_
  have hc := cond_symm s A B
  split_ifs with h1 h2 h2
  · rw [map_mul, Complex.conj_conj, mul_comm]
  · exact absurd (hc.mp h1) h2
  · exact absurd (hc.mpr h2) h1
  · simp

lemma lineTest_eq_re (s : ZMod p) (z : ZMod p → ℂ) :
    lineTest s z = ((lineTest s z).re : ℂ) :=
  (Complex.conj_eq_iff_re.mp (lineTest_conj s z)).symm

lemma massSq_eq_norm_sq (z : EuclideanSpace ℂ (ZMod p)) : massSq (p := p) z = ‖z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  unfold massSq
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.normSq_eq_norm_sq]

/-- A nonzero zero of the residual map gives an exact fiducial. -/
theorem fiducial_of_residual_zero (x : EuclideanSpace ℂ (ZMod p)) (hx : 0 < ‖x‖)
    (h : residual x = 0) :
    ∃ z : ZMod p → ℂ, ∑ i, Complex.normSq (z i) = 1 ∧
      ∀ s : ZMod p, s ≠ 0 → s ≠ -1 → lineTest s z = 3 / ((p : ℂ) + 2) := by
  set N : ℝ := massSq (p := p) x with hNdef
  have hN : 0 < N := by rw [hNdef, massSq_eq_norm_sq]; positivity
  set r : ℝ := (Real.sqrt N)⁻¹ with hr
  have hr2 : r ^ 2 = N⁻¹ := by rw [hr, inv_pow, Real.sq_sqrt hN.le]
  have hrow : ∀ s : ZMod p, s ≠ 0 → s ≠ -1 →
      lineTest s x = ((3 / ((p : ℝ) + 2) * N ^ 3 : ℝ) : ℂ) := by
    intro s hs0 hs1
    have h1 := congrArg (fun v => (EuclideanSpace.equiv (Rows p) ℝ) v ⟨s, hs0, hs1⟩) h
    simp only [residual, ContinuousLinearEquiv.apply_symm_apply, map_zero] at h1
    have h2 : (lineTest s x).re = 3 / ((p : ℝ) + 2) * N ^ 3 := by
      rw [hNdef]
      change (lineTest s x).re - 3 / ((p : ℝ) + 2) * massSq (p := p) x ^ 3 = 0 at h1
      linarith
    rw [lineTest_eq_re, h2]
  refine ⟨fun i => (r : ℂ) * x i, ?_, ?_⟩
  · simp only [Complex.normSq_mul, Complex.normSq_ofReal, ← Finset.mul_sum]
    change r * r * massSq (p := p) x = 1
    rw [← hNdef, ← sq, hr2, inv_mul_cancel₀ hN.ne']
  · intro s hs0 hs1
    rw [lineTest_smul, hrow s hs0 hs1]
    have hp2 : ((p : ℝ) + 2) ≠ 0 := by positivity
    have key : r ^ 6 * (3 / ((p : ℝ) + 2) * N ^ 3) = 3 / ((p : ℝ) + 2) := by
      rw [show r ^ 6 = (r ^ 2) ^ 3 by ring, hr2]
      field_simp
    have hC : ((r ^ 6 * (3 / ((p : ℝ) + 2) * N ^ 3) : ℝ) : ℂ) = ((3 / ((p : ℝ) + 2) : ℝ) : ℂ) := by
      rw [key]
    push_cast at hC ⊢
    linear_combination hC

/-! ### Differentiability of the residual map -/

lemma differentiable_coord (i : ZMod p) :
    Differentiable ℝ (fun z : EuclideanSpace ℂ (ZMod p) => z i) :=
  ((EuclideanSpace.proj i : EuclideanSpace ℂ (ZMod p) →L[ℂ] ℂ).restrictScalars ℝ).differentiable

lemma differentiable_conj {f : EuclideanSpace ℂ (ZMod p) → ℂ} (hf : Differentiable ℝ f) :
    Differentiable ℝ (fun z => conj (f z)) := by
  have := Complex.conjCLE.differentiable.comp hf
  convert this using 1

lemma differentiable_lineTest (s : ZMod p) :
    Differentiable ℝ (fun z : EuclideanSpace ℂ (ZMod p) => lineTest s z) := by
  classical
  unfold lineTest
  refine Differentiable.fun_sum fun A _ => Differentiable.fun_sum fun B _ => ?_
  split_ifs
  · simp only [Fin.prod_univ_three]
    exact (((differentiable_coord _).mul (differentiable_coord _)).mul
      (differentiable_coord _)).mul (differentiable_conj
        (((differentiable_coord _).mul (differentiable_coord _)).mul (differentiable_coord _)))
  · exact differentiable_const 0

lemma differentiable_massSq :
    Differentiable ℝ (fun z : EuclideanSpace ℂ (ZMod p) => massSq (p := p) z) := by
  unfold massSq
  refine Differentiable.fun_sum fun i _ => ?_
  have h : (fun z : EuclideanSpace ℂ (ZMod p) => Complex.normSq (z i)) =
      fun z => Complex.reCLM (z i) * Complex.reCLM (z i) +
        Complex.imCLM (z i) * Complex.imCLM (z i) := by
    funext z
    rw [Complex.normSq_apply]
    simp only [Complex.reCLM_apply, Complex.imCLM_apply]
  rw [h]
  have hre := Complex.reCLM.differentiable.comp (differentiable_coord (p := p) i)
  have him := Complex.imCLM.differentiable.comp (differentiable_coord (p := p) i)
  exact (hre.mul hre).add (him.mul him)

lemma differentiable_residual : Differentiable ℝ (residual (p := p)) := by
  unfold residual
  refine (EuclideanSpace.equiv (Rows p) ℝ).symm.differentiable.comp ?_
  refine differentiable_pi.mpr fun s => ?_
  have h3 : Differentiable ℝ (fun z : EuclideanSpace ℂ (ZMod p) => massSq (p := p) z ^ 3) := by
    have e : (fun z : EuclideanSpace ℂ (ZMod p) => massSq (p := p) z ^ 3) =
        fun z => massSq (p := p) z * massSq (p := p) z * massSq (p := p) z := by
      funext z
      ring
    rw [e]
    exact (differentiable_massSq.mul differentiable_massSq).mul differentiable_massSq
  exact (Complex.reCLM.differentiable.comp (differentiable_lineTest s.1)).sub (h3.const_mul _)

/-! ### The certificate theorem -/

/-- **Exact fiducial from local data at one state, for any prime.** Let `B` be a right inverse
of a linear map `A`. Suppose that on the closed ball of radius `t` about `y` the derivative of the
residual map stays within `M ‖x − y‖` of `A`, that `‖B‖ M t < 1`, that
`‖B (residual y)‖ ≤ t − ‖B‖ M t² / 2`, and that `t < ‖y‖`. Then some unit vector has every line
test equal to `3/(p+2)`. -/
theorem exists_fiducial_of_certificate (y : EuclideanSpace ℂ (ZMod p))
    (A : EuclideanSpace ℂ (ZMod p) →L[ℝ] EuclideanSpace ℝ (Rows p))
    (B : EuclideanSpace ℝ (Rows p) →L[ℝ] EuclideanSpace ℂ (ZMod p)) (t M : ℝ)
    (hAB : ∀ g, A (B g) = g)
    (hL : ∀ x ∈ closedBall y t, ‖fderiv ℝ (residual (p := p)) x - A‖ ≤ M * ‖x - y‖)
    (hM : 0 ≤ M) (ht : 0 ≤ t) (hty : t < ‖y‖) (hκ : ‖B‖ * M * t < 1)
    (hsmall : ‖B (residual y)‖ ≤ t - ‖B‖ * M * t ^ 2 / 2) :
    ∃ z : ZMod p → ℂ, ∑ i, Complex.normSq (z i) = 1 ∧
      ∀ s : ZMod p, s ≠ 0 → s ≠ -1 → lineTest s z = 3 / ((p : ℂ) + 2) := by
  obtain ⟨x, hx, hzero⟩ := exists_zero_of_newton A B hAB
    (fun x _ => (differentiable_residual x).hasFDerivAt) hL hM ht hκ hsmall
  have hxpos : 0 < ‖x‖ := by
    have h1 : ‖y‖ - ‖x‖ ≤ ‖y - x‖ := norm_sub_norm_le y x
    have h2 : ‖y - x‖ ≤ t := by rw [← dist_eq_norm, dist_comm]; exact hx
    linarith
  exact fiducial_of_residual_zero x hxpos hzero

end CliffordOrbit
