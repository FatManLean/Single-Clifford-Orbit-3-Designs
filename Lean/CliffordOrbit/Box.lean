-- SPDX-License-Identifier: Apache-2.0
import CliffordOrbit.Existence

open Metric Set
namespace CliffordOrbit.Fast
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Square active-coordinate version, allowing an approximate inverse. -/
theorem box_zero (F : E → E) (J C : E →L[ℝ] E) (r H : ℝ)
    (hr : 0 ≤ r) (hH : 0 ≤ H)
    (hF : Differentiable ℝ F)
    (hvar : ∀ x ∈ closedBall (0 : E) r, ‖fderiv ℝ F x - J‖ ≤ H * r)
    (hmotion : 4 * ‖C (F 0)‖ ≤ r)
    (hmargin : ‖ContinuousLinearMap.id ℝ E - C.comp J‖ + ‖C‖ * H * r < 1/2) :
    ∃ x ∈ closedBall (0 : E) r, F x = 0 := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let D := ContinuousLinearMap.id ℝ E - C.comp J
  have hdef : ‖D‖ + ‖C‖ * H * r < 1/2 := hmargin
  have hD : ‖D‖ < 1 := by linarith [show 0 ≤ ‖C‖ * H * r by positivity]
  have hin : Function.Injective (C.comp J) := by
    intro x y h
    have hz : D (x-y) = x-y := by
      simp only [D, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
        map_sub (C.comp J), h, sub_self, sub_zero]
    by_contra hne
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hle := D.le_opNorm (x-y)
    rw [hz] at hle
    nlinarith
  have hsur : Function.Surjective C := by
    intro a
    obtain ⟨b,hb⟩ := (LinearMap.injective_iff_surjective
      (f := (C.comp J).toLinearMap)).mp hin a
    exact ⟨J b,hb⟩
  have hC : Function.Injective C :=
    (LinearMap.injective_iff_surjective (f := C.toLinearMap)).mpr hsur
  let K := closedBall (0 : E) r
  let T := fun x => x - C (F x)
  have lip : ∀ x ∈ K, ∀ y ∈ K, ‖T x - T y‖ ≤ 1/2 * ‖x-y‖ := by
    intro x hx y hy
    have hl : ‖F x - F y - J (x-y)‖ ≤ H * r * ‖x-y‖ :=
      (convex_closedBall (0 : E) r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
        (fun z _ => (hF z).hasFDerivAt.hasFDerivWithinAt) hvar hy hx
    have he : T x - T y = D (x-y) - C (F x - F y - J (x-y)) := by
      simp only [T,D,ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply,
        ContinuousLinearMap.comp_apply,map_sub]
      abel
    rw [he]
    calc
      _ ≤ ‖D‖ * ‖x-y‖ + ‖C‖ * (H*r*‖x-y‖) :=
        (norm_sub_le _ _).trans (add_le_add (D.le_opNorm _)
          ((C.le_opNorm _).trans (mul_le_mul_of_nonneg_left hl (norm_nonneg _))))
      _ = (‖D‖ + ‖C‖ * H * r) * ‖x-y‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hdef.le (norm_nonneg _)
  have h0 : (0 : E) ∈ K := mem_closedBall_self hr
  have self : MapsTo T K K := by
    intro x hx
    have h := lip x hx 0 h0
    rw [sub_zero] at h
    have hT : ‖T 0‖ = ‖C (F 0)‖ := by simp [T]
    have hxr : ‖x‖ ≤ r := by simpa [K] using hx
    change T x ∈ closedBall (0 : E) r
    rw [mem_closedBall, dist_zero_right]
    linarith [norm_sub_norm_le (T x) (T 0)]
  let k : NNReal := ⟨1/2, by norm_num⟩
  have contr : ContractingWith k (self.restrict T K K) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num [k], ?_⟩
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    simp only [Subtype.dist_eq, MapsTo.val_restrict_apply, dist_eq_norm, k, NNReal.coe_mk]
    exact lip a a.2 b b.2
  obtain ⟨x,hx,hfix,-⟩ := contr.exists_fixedPoint' isClosed_closedBall.isComplete self h0
    (edist_ne_top _ _)
  change x - C (F x) = x at hfix
  exact ⟨x,hx,hC (by rw [map_zero]; exact sub_eq_self.mp hfix)⟩
end CliffordOrbit.Fast
