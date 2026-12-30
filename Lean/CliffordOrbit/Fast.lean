-- SPDX-License-Identifier: Apache-2.0
import CliffordOrbit.Box
import CliffordOrbit.Paper

open Metric
namespace CliffordOrbit.Fast
noncomputable section

variable {p n : ℕ} [hp : Fact p.Prime]
abbrev State (p : ℕ) := EuclideanSpace ℂ (ZMod p)
abbrev RVec (n : ℕ) := Fin n → ℝ

/-- Exact dyadic center, precision unrestricted. -/
def center (K : ℕ) (X : ZMod p → ℤ × ℤ) : State p :=
  (EuclideanSpace.equiv (ZMod p) ℂ).symm fun i =>
    ((X i).1 + (X i).2 * Complex.I : ℂ) / (2:ℂ)^K

def bound (p : ℕ) (M N : ℝ) : ℝ := 120*(p:ℝ)^4*M^4 + 180*p*N^4

def system (rows : Fin n → ZMod p) (y : State p)
    (P : RVec n →L[ℝ] State p) (x : RVec n) : RVec n :=
  (EuclideanSpace.equiv (Fin n) ℝ) (paperMap rows (y + P x))

def Good (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ z : ZMod p → ℂ, ∑ i, Complex.normSq (z i) = 1 ∧
    ∀ s : ZMod p, s ≠ 0 → s ≠ -1 → lineTest s z = 3 / ((p : ℂ) + 2)

/-- Analytic meaning of the integer verifier's tests. The derivative enclosure
remains an input. The inverse may be any approximate square inverse. -/
structure Witness (p n : ℕ) [Fact p.Prime] where
  K : ℕ
  X : ZMod p → ℤ × ℤ
  rows : Fin n → ZMod p
  cover : ∀ s : ZMod p, s ≠ 0 → s ≠ -1 → ∃ r, Relation.ReflTransGen RowStep s (rows r)
  P : RVec n →L[ℝ] State p
  active : ∀ x i, ‖P x i‖ ≤ 2 * ‖x‖
  C : RVec n →L[ℝ] RVec n
  r : ℝ
  M : ℝ
  N : ℝ
  full : ∀ i, 2*r < ‖center K X i‖
  motion : 4 * ‖C (system rows (center K X) P 0)‖ ≤ r
  margin : ‖ContinuousLinearMap.id ℝ (RVec n) -
    C.comp (fderiv ℝ (system rows (center K X) P) 0)‖ +
    ‖C‖ * bound p M N * r < 1/2
  variation : ∀ x ∈ closedBall (0 : RVec n) r,
    ‖fderiv ℝ (system rows (center K X) P) x -
     fderiv ℝ (system rows (center K X) P) 0‖ ≤ bound p M N * r

theorem verified (h5 : 5 ≤ p) (w : Witness p n) :
    ∃ x ∈ closedBall (0 : RVec n) w.r,
      (∀ i, (center w.K w.X + w.P x) i ≠ 0) ∧
      redResidual w.rows (center w.K w.X + w.P x) = 0 := by
  let y := center w.K w.X
  let F := system w.rows y w.P
  have hd : Differentiable ℝ F := by
    unfold F system
    rw [paperMap_eq h5]
    exact (EuclideanSpace.equiv (Fin n) ℝ).differentiable.comp
      ((differentiable_redResidual w.rows).comp ((differentiable_const y).add w.P.differentiable))
  have hr : 0 ≤ w.r := le_trans (by positivity) w.motion
  have hH : 0 ≤ bound p w.M w.N := by unfold bound; positivity
  obtain ⟨x,hx,hzero⟩ := box_zero F (fderiv ℝ F 0) w.C w.r (bound p w.M w.N)
    hr hH hd w.variation w.motion w.margin
  refine ⟨x,hx,?_,?_⟩
  · intro i h
    have hx' : ‖x‖ ≤ w.r := by simpa using hx
    change center w.K w.X i + w.P x i = 0 at h
    have eq := eq_neg_of_add_eq_zero_left h
    have hi := w.full i
    rw [eq, norm_neg] at hi
    linarith [w.active x i]
  · unfold F system at hzero
    rw [paperMap_eq h5] at hzero
    apply (EuclideanSpace.equiv (Fin n) ℝ).injective
    rw [map_zero]
    exact hzero

theorem from_witness (h5 : 5 ≤ p) (w : Witness p n) : Good p := by
  obtain ⟨x,_,hs,hz⟩ := verified h5 w
  apply fiducial_of_redResidual_zero w.rows w.cover _ _ hz
  apply norm_pos_iff.mpr
  intro h
  apply hs 0
  rw [h]
  rfl

/-- Exactly the family still required, with no upper cutoff or fixed precision. -/
def SplitCertificates : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → p % 3 = 1 → Nonempty (Witness p ((p+5)/6))

theorem all_ge_five (h : SplitCertificates) (h5 : 5 ≤ p) : Good p := by
  by_cases h1 : p % 3 = 1
  · obtain ⟨w⟩ := h p h5 h1
    exact from_witness h5 w
  have h0 : p % 3 ≠ 0 := by
    intro hz
    have he := (Nat.dvd_prime hp.out).mp (Nat.dvd_of_mod_eq_zero hz)
    omega
  exact exists_fiducial h5 (by omega)
end
end CliffordOrbit.Fast
