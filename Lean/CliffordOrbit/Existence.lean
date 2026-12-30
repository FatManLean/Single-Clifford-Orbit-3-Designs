import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A local existence theorem

This is the existence step of `Every-Prime.pdf`, page I7: a map whose derivative stays close to a
fixed linear map `A` near `y`, and which is nearly zero at `y`, has a zero near `y`. The map
`T x = x − B (F x)`, with `B` a right inverse of `A`, is a contraction of the ball about `y`
inside `y + range B`; its fixed point is a zero of `F`.

The self-map condition uses the quadratic Taylor bound `‖F x − F y − A (x − y)‖ ≤ (M/2)‖x − y‖²`,
which is the "radial integration" of page I7, so the constants match the paper's.
-/

open Metric Set

namespace CliffordOrbit

section Newton

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Taylor's bound with a Lipschitz derivative: if `‖F' z − A‖ ≤ M ‖z − y‖` on the ball, then
`‖F x − F y − A (x − y)‖ ≤ (M/2) ‖x − y‖²`. -/
lemma taylor_bound {F : E → G} {F' : E → E →L[ℝ] G} {y : E} {t M : ℝ} (A : E →L[ℝ] G)
    (hF : ∀ x ∈ closedBall y t, HasFDerivAt F (F' x) x)
    (hL : ∀ x ∈ closedBall y t, ‖F' x - A‖ ≤ M * ‖x - y‖)
    {x : E} (hx : x ∈ closedBall y t) :
    ‖F x - F y - A (x - y)‖ ≤ M / 2 * ‖x - y‖ ^ 2 := by
  set d := x - y with hd
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, y + s • d ∈ closedBall y t := by
    intro s hs
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hs.1]
    have : ‖d‖ ≤ t := by rw [hd, ← dist_eq_norm]; exact hx
    nlinarith [norm_nonneg d, hs.2]
  let φ : ℝ → G := fun s => F (y + s • d) - F y - s • A d
  have hφ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt φ ((F' (y + s • d) - A) d) s := by
    intro s hs
    have h1 : HasDerivAt (fun s : ℝ => y + s • d) d s := by
      simpa using ((hasDerivAt_id s).smul_const d).const_add y
    have h2 := (hF _ (hseg s hs)).comp_hasDerivAt s h1
    have h3 : HasDerivAt (fun s : ℝ => s • A d) (A d) s := by
      simpa using (hasDerivAt_id s).smul_const (A d)
    have := (h2.sub_const (F y)).sub h3
    simpa [φ, ContinuousLinearMap.sub_apply] using this
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := φ)
    (f' := fun s => (F' (y + s • d) - A) d) (a := 0) (b := 1)
    (B := fun s => M * ‖d‖ ^ 2 * (s * s) / 2) (B' := fun s => M * ‖d‖ ^ 2 * s)
    (fun s hs => (hφ s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hφ s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (by simp [φ])
    (fun s => by
      refine ((((hasDerivAt_id' s).mul (hasDerivAt_id' s)).const_mul (M * ‖d‖ ^ 2)).div_const
        2).congr_deriv ?_
      ring)
    (fun s hs => by
      have hs' := Ico_subset_Icc_self hs
      calc ‖(F' (y + s • d) - A) d‖ ≤ ‖F' (y + s • d) - A‖ * ‖d‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ M * ‖y + s • d - y‖ * ‖d‖ :=
            mul_le_mul_of_nonneg_right (hL _ (hseg s hs')) (norm_nonneg _)
        _ = M * ‖d‖ ^ 2 * s := by
            rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
            ring)
    (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
  simp only [φ, one_smul, hd] at key
  simpa [hd] using key.trans (le_of_eq (by ring))

/-- **Local existence (page I7).** Let `B` be a right inverse of `A`. If on the closed ball of
radius `t` about `y` the derivative of `F` stays within `M ‖x − y‖` of `A`, and
`‖B‖ M t < 1` and `‖B (F y)‖ ≤ t − ‖B‖ M t² / 2`, then `F` has a zero in that ball. -/
theorem exists_zero_of_newton [FiniteDimensional ℝ E]
    {F : E → G} {F' : E → E →L[ℝ] G} {y : E} {t M : ℝ} (A : E →L[ℝ] G) (B : G →L[ℝ] E)
    (hAB : ∀ g, A (B g) = g)
    (hF : ∀ x ∈ closedBall y t, HasFDerivAt F (F' x) x)
    (hL : ∀ x ∈ closedBall y t, ‖F' x - A‖ ≤ M * ‖x - y‖)
    (hM : 0 ≤ M) (ht : 0 ≤ t) (hκ : ‖B‖ * M * t < 1)
    (hsmall : ‖B (F y)‖ ≤ t - ‖B‖ * M * t ^ 2 / 2) :
    ∃ x ∈ closedBall y t, F x = 0 := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let R : Submodule ℝ E := LinearMap.range (B : G →ₗ[ℝ] E)
  let K : Set E := closedBall y t ∩ {x | x - y ∈ R}
  let T : E → E := fun x => x - B (F x)
  have hyK : y ∈ K := ⟨mem_closedBall_self ht, by
    show y - y ∈ R
    rw [sub_self]
    exact R.zero_mem⟩
  -- On `K`, differences lie in the range of `B`, where `B ∘ A` is the identity.
  have hBA : ∀ x ∈ K, ∀ x' ∈ K, B (A (x - x')) = x - x' := by
    intro x hx x' hx'
    obtain ⟨g, hg⟩ := hx.2
    obtain ⟨g', hg'⟩ := hx'.2
    have hgx : B g = x - y := hg
    have hgx' : B g' = x' - y := hg'
    have : x - x' = B (g - g') := by rw [map_sub, hgx, hgx']; abel
    rw [this, hAB]
  -- The mean value bound on the ball.
  have hmv : ∀ x ∈ closedBall y t, ∀ x' ∈ closedBall y t,
      ‖F x - F x' - A (x - x')‖ ≤ M * t * ‖x - x'‖ := by
    intro x hx x' hx'
    exact (convex_closedBall y t).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun z hz => (hF z hz).hasFDerivWithinAt)
      (fun z hz => (hL z hz).trans (mul_le_mul_of_nonneg_left (by
        rw [← dist_eq_norm]; exact hz) hM)) hx' hx
  have hT : ∀ x ∈ K, ∀ x' ∈ K,
      T x - T x' = -B (F x - F x' - A (x - x')) := by
    intro x hx x' hx'
    have h := hBA x hx x' hx'
    simp only [T]
    rw [map_sub B (F x - F x') (A (x - x')), h, map_sub]
    abel
  have hmaps : MapsTo T K K := by
    intro x hx
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall, dist_eq_norm]
      have e : T x - y = -B (F y) - B (F x - F y - A (x - y)) := by
        have := hT x hx y hyK
        have hTy : T y = y - B (F y) := rfl
        rw [hTy] at this
        rw [show T x - y = (T x - (y - B (F y))) - B (F y) by abel, this]
        abel
      rw [e]
      have h1 : ‖B (F x - F y - A (x - y))‖ ≤ ‖B‖ * (M / 2 * ‖x - y‖ ^ 2) :=
        (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left
          (taylor_bound A hF hL hx.1) (norm_nonneg _))
      have h2 : ‖x - y‖ ≤ t := by rw [← dist_eq_norm]; exact hx.1
      have h3 : ‖B‖ * (M / 2 * ‖x - y‖ ^ 2) ≤ ‖B‖ * M * t ^ 2 / 2 := by
        have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 2)
          (mul_nonneg (norm_nonneg B) hM)
        nlinarith
      calc ‖-B (F y) - B (F x - F y - A (x - y))‖
          ≤ ‖B (F y)‖ + ‖B (F x - F y - A (x - y))‖ := by
            rw [sub_eq_add_neg, ← neg_add]
            rw [norm_neg]
            exact norm_add_le _ _
        _ ≤ t := by linarith
    · show T x - y ∈ R
      have : T x - y = (x - y) - B (F x) := by simp only [T]; abel
      rw [this]
      exact R.sub_mem hx.2 ⟨F x, rfl⟩
  have hclosed : IsClosed K := by
    refine isClosed_closedBall.inter ?_
    exact (Submodule.closed_of_finiteDimensional R).preimage (continuous_id.sub continuous_const)
  set κ : NNReal := ⟨‖B‖ * M * t, by positivity⟩ with hκdef
  have hcontr : ContractingWith κ (hmaps.restrict T K K) := by
    refine ⟨by
      rw [← NNReal.coe_lt_coe]
      simpa [hκdef] using hκ, ?_⟩
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    simp only [Subtype.dist_eq, MapsTo.val_restrict_apply, dist_eq_norm, hκdef, NNReal.coe_mk]
    rw [hT a a.2 b b.2, norm_neg]
    calc ‖B (F a - F b - A (a - b))‖ ≤ ‖B‖ * (M * t * ‖(a : E) - b‖) :=
          (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hmv a a.2.1 b b.2.1) (norm_nonneg _))
      _ = ‖B‖ * M * t * ‖(a : E) - b‖ := by ring
  obtain ⟨x, hxK, hfix, -⟩ :=
    hcontr.exists_fixedPoint' hclosed.isComplete hmaps hyK (edist_ne_top _ _)
  refine ⟨x, hxK.1, ?_⟩
  have h0 : B (F x) = 0 := by
    have : x - B (F x) = x := hfix
    exact sub_eq_self.mp this
  rw [← hAB (F x), h0, map_zero]

end Newton

end CliffordOrbit
