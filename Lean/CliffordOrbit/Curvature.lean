import CliffordOrbit.LinearH0
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The curvature bound, stage 1: second derivatives along lines

The hypothesis `hHess` bounds `‖D²G(x)‖` for `G(c) = F(y + Φ c)`. Since `D²G(x)` is symmetric and
takes values in a Euclidean space, its norm is controlled by its diagonal values
`D²G(x)[a, a] = d²/dt² G(x + t a)|₀` (`norm_le_of_diag`). For the paper's map these are explicit:
row `r` is `p (Re R''_v − (3/(p+2)) (6 m₀ m₁² + 6 m₀² m₂))`, where `R''_v` is the second variation of
the line test (`lineTestD2`) and `m₀ + m₁ t + m₂ t²` is `‖z + t y‖²`
(`norm_fderiv2_paperMap_le`).
-/

open Finset ComplexConjugate

namespace CliffordOrbit

/-! ### Polarization -/

section general

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

lemma norm_apply_le_of_diag_unit (B : E →L[ℝ] E →L[ℝ] F) (hB : ∀ a b, B a b = B b a) (M : ℝ)
    (hM : 0 ≤ M) (h : ∀ a, ‖B a a‖ ≤ M * ‖a‖ ^ 2) (a b : E) :
    ‖B a b‖ ≤ M * (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 := by
  set u := B a b with hu
  have key : (4 : ℝ) • B a b = B (a + b) (a + b) - B (a - b) (a - b) := by
    simp only [map_add, map_sub, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      hB b a]
    module
  have h1 : ‖u‖ ^ 2 = inner ℝ u (B a b) := (real_inner_self_eq_norm_sq u).symm
  have h2 : 4 * inner ℝ u (B a b) = inner ℝ u (B (a + b) (a + b)) - inner ℝ u (B (a - b) (a - b)) :=
    by rw [← inner_sub_right, ← key, inner_smul_right]
  have h3 : inner ℝ u (B (a + b) (a + b)) ≤ ‖u‖ * (M * ‖a + b‖ ^ 2) :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (h _) (norm_nonneg _))
  have h4 : -inner ℝ u (B (a - b) (a - b)) ≤ ‖u‖ * (M * ‖a - b‖ ^ 2) := by
    have := (abs_real_inner_le_norm u (B (a - b) (a - b))).trans
      (mul_le_mul_of_nonneg_left (h (a - b)) (norm_nonneg _))
    linarith [neg_abs_le (inner ℝ u (B (a - b) (a - b)))]
  have hpar : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    have := parallelogram_law_with_norm ℝ a b
    nlinarith [this]
  have h5 : 4 * ‖u‖ ^ 2 ≤ ‖u‖ * (M * (2 * (‖a‖ ^ 2 + ‖b‖ ^ 2))) := by
    rw [h1, h2, ← hpar]
    nlinarith [h3, h4]
  by_cases hu0 : ‖u‖ = 0
  · rw [hu0]
    positivity
  · have hpos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu0)
    have : 4 * ‖u‖ ≤ M * (2 * (‖a‖ ^ 2 + ‖b‖ ^ 2)) := by
      have := h5
      rw [show 4 * ‖u‖ ^ 2 = ‖u‖ * (4 * ‖u‖) by ring] at this
      exact le_of_mul_le_mul_left this hpos
    linarith

/-- **Polarization.** A symmetric bilinear map into an inner product space has norm at most `M`
when `‖B a a‖ ≤ M ‖a‖²` for every `a`. -/
theorem norm_le_of_diag (B : E →L[ℝ] E →L[ℝ] F) (hB : ∀ a b, B a b = B b a) (M : ℝ)
    (hM : 0 ≤ M) (h : ∀ a, ‖B a a‖ ≤ M * ‖a‖ ^ 2) : ‖B‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun a => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b => ?_
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hnb : 0 < ‖b‖ := norm_pos_iff.mpr hb
  set l := Real.sqrt (‖b‖ / ‖a‖) with hl
  have hl0 : 0 < l := Real.sqrt_pos.mpr (div_pos hnb hna)
  have hl2 : l ^ 2 = ‖b‖ / ‖a‖ := Real.sq_sqrt (div_pos hnb hna).le
  have e : B a b = B (l • a) (l⁻¹ • b) := by
    simp only [map_smul, ContinuousLinearMap.smul_apply, smul_smul, inv_mul_cancel₀ hl0.ne',
      one_smul]
  have := norm_apply_le_of_diag_unit B hB M hM h (l • a) (l⁻¹ • b)
  rw [← e, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hl0, norm_inv, Real.norm_eq_abs,
    abs_of_pos hl0] at this
  calc ‖B a b‖ ≤ M * ((l * ‖a‖) ^ 2 + (l⁻¹ * ‖b‖) ^ 2) / 2 := this
    _ = M * ‖a‖ * ‖b‖ := by
      rw [mul_pow, mul_pow, hl2, inv_pow, hl2]
      field_simp
      ring

/-- The second derivative along a line. -/
theorem fderiv2_apply_self {G : E → F} (hG : ContDiff ℝ 2 G) (x a : E) (D1 : ℝ → F) (D2 : F)
    (h1 : ∀ t, HasDerivAt (fun s : ℝ => G (x + s • a)) (D1 t) t) (h2 : HasDerivAt D1 D2 0) :
    fderiv ℝ (fderiv ℝ G) x a a = D2 := by
  have hd : Differentiable ℝ G := hG.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (fderiv ℝ G) :=
    (hG.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ => x + s • a) a t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const a).const_add x
  have hD1 : D1 = fun t => fderiv ℝ G (x + t • a) a := by
    funext t
    exact (h1 t).unique ((hd _).hasFDerivAt.comp_hasDerivAt t (hline t))
  subst hD1
  have h3 : HasDerivAt (fun t : ℝ => fderiv ℝ G (x + t • a) a)
      (fderiv ℝ (fderiv ℝ G) x a a) 0 := by
    have := ((hd2 _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hline 0))
    simp only [zero_smul, add_zero] at this
    exact (ContinuousLinearMap.apply ℝ F a).hasFDerivAt.comp_hasDerivAt (0 : ℝ) this
  exact h3.unique h2

end general

/-! ### The second variation of a line test -/

variable {p : ℕ} [hp : Fact p.Prime]

/-- `z_{A₀} z_{A₁} z_{A₂}`. -/
def tri0 (z : ZMod p → ℂ) (A : Fin 3 → ZMod p) : ℂ := z (A 0) * z (A 1) * z (A 2)

/-- One slot of a triple marked with `y`. -/
def tri1 (z y : ZMod p → ℂ) (A : Fin 3 → ZMod p) : ℂ :=
  y (A 0) * z (A 1) * z (A 2) + z (A 0) * y (A 1) * z (A 2) + z (A 0) * z (A 1) * y (A 2)

/-- Two slots of a triple marked with `y`, counted twice (the second derivative). -/
def tri2 (z y : ZMod p → ℂ) (A : Fin 3 → ZMod p) : ℂ :=
  2 * (y (A 0) * y (A 1) * z (A 2) + y (A 0) * z (A 1) * y (A 2) + z (A 0) * y (A 1) * y (A 2))

lemma varTerm_eq (z y : ZMod p → ℂ) (A B : Fin 3 → ZMod p) :
    varTerm z y A B = tri1 z y A * conj (tri0 z B) + tri0 z A * conj (tri1 z y B) := by
  unfold varTerm tri0 tri1
  simp only [map_add, map_mul]

/-- `d²/dε²` of `∏ (z + εy)_{A_i} conj ∏ (z + εy)_{B_i}` at `ε = 0`. -/
noncomputable def varTerm2 (z y : ZMod p → ℂ) (A B : Fin 3 → ZMod p) : ℂ :=
  tri2 z y A * conj (tri0 z B) + 2 * (tri1 z y A * conj (tri1 z y B)) + tri0 z A * conj (tri2 z y B)

lemma hasDerivAt_tri0 (z y : ZMod p → ℂ) (A : Fin 3 → ZMod p) :
    HasDerivAt (fun ε : ℝ => tri0 (fun j => z j + (ε : ℂ) * y j) A) (tri1 z y A) 0 := by
  have := ((hasDerivAt_line (z (A 0)) (y (A 0))).mul (hasDerivAt_line (z (A 1)) (y (A 1)))).mul
    (hasDerivAt_line (z (A 2)) (y (A 2)))
  refine this.congr_deriv ?_
  simp only [tri1, Pi.mul_apply, Complex.ofReal_zero, zero_mul, add_zero]
  ring

lemma hasDerivAt_tri1 (z y : ZMod p → ℂ) (A : Fin 3 → ZMod p) :
    HasDerivAt (fun ε : ℝ => tri1 (fun j => z j + (ε : ℂ) * y j) y A) (tri2 z y A) 0 := by
  have h0 := hasDerivAt_line (z (A 0)) (y (A 0))
  have h1 := hasDerivAt_line (z (A 1)) (y (A 1))
  have h2 := hasDerivAt_line (z (A 2)) (y (A 2))
  have key : (fun ε : ℝ => tri1 (fun j => z j + (ε : ℂ) * y j) y A) = fun ε : ℝ =>
      y (A 0) * ((z (A 1) + (ε : ℂ) * y (A 1)) * (z (A 2) + (ε : ℂ) * y (A 2))) +
      y (A 1) * ((z (A 0) + (ε : ℂ) * y (A 0)) * (z (A 2) + (ε : ℂ) * y (A 2))) +
      y (A 2) * ((z (A 0) + (ε : ℂ) * y (A 0)) * (z (A 1) + (ε : ℂ) * y (A 1))) := by
    funext ε
    unfold tri1
    ring
  rw [key]
  refine ((((h1.mul h2).const_mul (y (A 0))).add ((h0.mul h2).const_mul (y (A 1)))).add
    ((h0.mul h1).const_mul (y (A 2)))).congr_deriv ?_
  simp only [tri2, Complex.ofReal_zero, zero_mul, add_zero]
  ring

lemma hasDerivAt_varTerm (z y : ZMod p → ℂ) (A B : Fin 3 → ZMod p) :
    HasDerivAt (fun ε : ℝ => varTerm (fun j => z j + (ε : ℂ) * y j) y A B) (varTerm2 z y A B) 0 := by
  have key : (fun ε : ℝ => varTerm (fun j => z j + (ε : ℂ) * y j) y A B) = fun ε : ℝ =>
      tri1 (fun j => z j + (ε : ℂ) * y j) y A * conj (tri0 (fun j => z j + (ε : ℂ) * y j) B) +
      tri0 (fun j => z j + (ε : ℂ) * y j) A * conj (tri1 (fun j => z j + (ε : ℂ) * y j) y B) := by
    funext ε
    exact varTerm_eq _ _ _ _
  rw [key]
  have hA0 := hasDerivAt_tri0 z y A
  have hA1 := hasDerivAt_tri1 z y A
  have hB0 := hasDerivAt_conj (hasDerivAt_tri0 z y B)
  have hB1 := hasDerivAt_conj (hasDerivAt_tri1 z y B)
  refine ((hA1.mul hB0).add (hA0.mul hB1)).congr_deriv ?_
  have e0 : ∀ A : Fin 3 → ZMod p, tri0 (fun j => z j + ((0 : ℝ) : ℂ) * y j) A = tri0 z A :=
    fun A => by simp
  have e1 : ∀ A : Fin 3 → ZMod p, tri1 (fun j => z j + ((0 : ℝ) : ℂ) * y j) y A = tri1 z y A :=
    fun A => by simp
  rw [e0, e0, e1, e1, varTerm2]
  ring

open Classical in
/-- The second variation of the line test `R_s` at `z` along `y`. -/
noncomputable def lineTestD2 (s : ZMod p) (z y : ZMod p → ℂ) : ℂ :=
  ∑ A : Fin 3 → ZMod p, ∑ B : Fin 3 → ZMod p,
    if (∃ t : ZMod p, ∀ j, B j - A j = t * vdir s j) ∧ ∑ j, vdir s j * (A j + B j) = 0 then
      varTerm2 z y A B
    else 0

lemma hasDerivAt_lineTestD (s : ZMod p) (z y : ZMod p → ℂ) :
    HasDerivAt (fun ε : ℝ => lineTestD s (fun j => z j + (ε : ℂ) * y j) y) (lineTestD2 s z y) 0 := by
  classical
  unfold lineTestD lineTestD2
  refine HasDerivAt.fun_sum fun A _ => HasDerivAt.fun_sum fun B _ => ?_
  split_ifs
  · exact hasDerivAt_varTerm z y A B
  · exact hasDerivAt_const _ _

/-- The first variation along a line, at every point of the line. -/
lemma hasDerivAt_lineTest_at (s : ZMod p) (z y : ZMod p → ℂ) (t : ℝ) :
    HasDerivAt (fun ε : ℝ => lineTest s (fun j => z j + (ε : ℂ) * y j))
      (lineTestD s (fun j => z j + (t : ℂ) * y j) y) t := by
  have h := hasDerivAt_lineTest s (fun j => z j + (t : ℂ) * y j) y
  rw [← sub_self t] at h
  have := h.comp_sub_const t t
  convert this using 1
  funext ε
  congr 1
  funext j
  push_cast
  ring

/-- `2 Σ Re(conj zⱼ yⱼ)`, the linear coefficient of `‖z + t y‖²`. -/
noncomputable def mass1 (z y : ZMod p → ℂ) : ℝ := 2 * ∑ j, (conj (z j) * y j).re

lemma massSq_line_gen (z y : ZMod p → ℂ) (t : ℝ) :
    massSq (p := p) (fun j => z j + (t : ℂ) * y j) =
      massSq (p := p) z + mass1 z y * t + massSq (p := p) y * t ^ 2 := by
  unfold massSq mass1
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

/-! ### The second derivative of the paper's map along a line -/

section rows

variable {ρ : Type*} [Fintype ρ]

/-- Row `r` of `d²/dt² F(z + t y)` at `t = 0`. -/
noncomputable def secondLine (rowOf : ρ → ZMod p) (z y : ZMod p → ℂ) : EuclideanSpace ℝ ρ :=
  (EuclideanSpace.equiv ρ ℝ).symm fun r => (p : ℝ) * ((lineTestD2 (rowOf r) z y).re -
    3 / ((p : ℝ) + 2) * (6 * massSq (p := p) z * mass1 z y ^ 2 +
      6 * massSq (p := p) z ^ 2 * massSq (p := p) y))

lemma hasDerivAt_cube (m0 m1 m2 t : ℝ) :
    HasDerivAt (fun s : ℝ => (m0 + m1 * s + m2 * s ^ 2) ^ 3)
      (3 * (m0 + m1 * t + m2 * t ^ 2) ^ 2 * (m1 + 2 * m2 * t)) t := by
  have h : HasDerivAt (fun s : ℝ => m0 + m1 * s + m2 * s ^ 2) (m1 + 2 * m2 * t) t := by
    have := ((hasDerivAt_id t).const_mul m1).const_add m0 |>.add ((hasDerivAt_pow 2 t).const_mul m2)
    convert this using 1
    simp
    ring
  convert h.pow 3 using 1

lemma hasDerivAt_cube' (m0 m1 m2 : ℝ) :
    HasDerivAt (fun t : ℝ => 3 * (m0 + m1 * t + m2 * t ^ 2) ^ 2 * (m1 + 2 * m2 * t))
      (6 * m0 * m1 ^ 2 + 6 * m0 ^ 2 * m2) 0 := by
  have h : HasDerivAt (fun s : ℝ => m0 + m1 * s + m2 * s ^ 2) (m1 + 2 * m2 * 0) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_mul m1).const_add m0 |>.add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul m2)
    convert this using 1
    simp
  have h2 : HasDerivAt (fun s : ℝ => m1 + 2 * m2 * s) (2 * m2) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_mul (2 * m2)).const_add m1
    convert this using 1
    simp
  have := ((h.pow 2).const_mul 3).mul h2
  convert this using 1
  simp
  ring

lemma coe_line_gen {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (y₀ : EuclideanSpace ℂ (ZMod p)) (Φ : E →L[ℝ] EuclideanSpace ℂ (ZMod p)) (x a : E) (s : ℝ) :
    ((y₀ + Φ (x + s • a) : EuclideanSpace ℂ (ZMod p)) : ZMod p → ℂ) =
      fun j => (y₀ + Φ x) j + (s : ℂ) * (Φ a) j := by
  funext j
  simp [map_add, map_smul, Complex.real_smul, add_assoc]

/-- **The second derivative along a line** of `c ↦ F(y₀ + Φ c)`. -/
theorem fderiv2_redResidual_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (rowOf : ρ → ZMod p) (y₀ : EuclideanSpace ℂ (ZMod p))
    (Φ : E →L[ℝ] EuclideanSpace ℂ (ZMod p)) (x a : E) :
    fderiv ℝ (fderiv ℝ (fun c => redResidual (p := p) rowOf (y₀ + Φ c))) x a a =
      secondLine rowOf (y₀ + Φ x) (Φ a) := by
  set z : ZMod p → ℂ := ((y₀ + Φ x : EuclideanSpace ℂ (ZMod p)) : ZMod p → ℂ) with hz
  set b : ZMod p → ℂ := ((Φ a : EuclideanSpace ℂ (ZMod p)) : ZMod p → ℂ) with hb
  set m0 := massSq (p := p) z
  set m1 := mass1 z b
  set m2 := massSq (p := p) b
  have hG : ContDiff ℝ 2 (fun c => redResidual (p := p) rowOf (y₀ + Φ c)) :=
    (contDiff_redResidual rowOf).comp (contDiff_const.add Φ.contDiff)
  refine fderiv2_apply_self hG x a
    (fun t => (EuclideanSpace.equiv ρ ℝ).symm fun r => (p : ℝ) *
      ((lineTestD (rowOf r) (fun j => z j + (t : ℂ) * b j) b).re -
        3 / ((p : ℝ) + 2) * (3 * (m0 + m1 * t + m2 * t ^ 2) ^ 2 * (m1 + 2 * m2 * t)))) _
    (fun t => ?_) ?_
  · have hfun : (fun s : ℝ => redResidual (p := p) rowOf (y₀ + Φ (x + s • a))) = fun s : ℝ =>
        (EuclideanSpace.equiv ρ ℝ).symm fun r => (p : ℝ) *
          ((lineTest (rowOf r) (fun j => z j + (s : ℂ) * b j)).re -
            3 / ((p : ℝ) + 2) * (m0 + m1 * s + m2 * s ^ 2) ^ 3) := by
      funext s
      unfold redResidual
      rw [coe_line_gen, massSq_line_gen]
    rw [hfun]
    refine (EuclideanSpace.equiv ρ ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t ?_
    refine hasDerivAt_pi.mpr fun r => ?_
    have hL := (Complex.reCLM.hasFDerivAt (x := lineTest (rowOf r)
      (fun j => z j + (t : ℂ) * b j))).comp_hasDerivAt t (hasDerivAt_lineTest_at (rowOf r) z b t)
    exact ((hL.sub ((hasDerivAt_cube m0 m1 m2 t).const_mul (3 / ((p : ℝ) + 2)))).const_mul
      (p : ℝ))
  · refine (EuclideanSpace.equiv ρ ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) ?_
    refine hasDerivAt_pi.mpr fun r => ?_
    have hL := (Complex.reCLM.hasFDerivAt (x := lineTestD (rowOf r)
      (fun j => z j + ((0 : ℝ) : ℂ) * b j) b)).comp_hasDerivAt (0 : ℝ)
      (hasDerivAt_lineTestD (rowOf r) z b)
    have := (hL.sub ((hasDerivAt_cube' m0 m1 m2).const_mul (3 / ((p : ℝ) + 2)))).const_mul
      (p : ℝ)
    convert this using 1

/-- **`hHess` from second derivatives along lines.** -/
theorem norm_fderiv2_le_of_lines {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (rowOf : ρ → ZMod p) (y₀ : EuclideanSpace ℂ (ZMod p))
    (Φ : E →L[ℝ] EuclideanSpace ℂ (ZMod p)) (x : E) (M : ℝ) (hM : 0 ≤ M)
    (h : ∀ a : E, ‖secondLine rowOf ((y₀ + Φ x : EuclideanSpace ℂ (ZMod p)) : ZMod p → ℂ)
      ((Φ a : EuclideanSpace ℂ (ZMod p)) : ZMod p → ℂ)‖ ≤ M * ‖a‖ ^ 2) :
    ‖fderiv ℝ (fderiv ℝ (fun c => redResidual (p := p) rowOf (y₀ + Φ c))) x‖ ≤ M := by
  have hG : ContDiff ℝ 2 (fun c => redResidual (p := p) rowOf (y₀ + Φ c)) :=
    (contDiff_redResidual rowOf).comp (contDiff_const.add Φ.contDiff)
  have hsymm := ContDiffAt.isSymmSndFDerivAt (hG.contDiffAt (x := x)) (by simp)
  refine norm_le_of_diag _ (fun a b => hsymm a b) M hM fun a => ?_
  rw [fderiv2_redResidual_apply]
  exact h a

end rows

/-- The curvature hypothesis of `exists_fiducial_h0` from second derivatives along lines. -/
theorem hHess_of_lines {ρ : Type*} [Fintype ρ] (h5 : 5 ≤ p) (c : ZMod p) (rowOf : ρ → ZMod p)
    (h : EuclideanSpace ℝ (HIdx p)) (τ M : ℝ) (hM : 0 ≤ M)
    (hlines : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (HIdx p)) τ, ∀ a,
      ‖secondLine rowOf ((wc c + Φp c h + Φp c x : EuclideanSpace ℂ (ZMod p)) : ZMod p → ℂ)
        ((Φp c a : EuclideanSpace ℂ (ZMod p)) : ZMod p → ℂ)‖ ≤ M * ‖a‖ ^ 2) :
    ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (HIdx p)) τ,
      ‖fderiv ℝ (fderiv ℝ (fun x => paperMap rowOf (wc c + Φp c h + Φp c x))) x‖ ≤ M := by
  intro x hx
  rw [paperMap_eq h5 rowOf]
  exact norm_fderiv2_le_of_lines rowOf (wc c + Φp c h) (Φp c) x M hM (hlines x hx)

end CliffordOrbit
