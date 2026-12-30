import CliffordOrbit.TransferTest
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Part K, page K6: from the Gram bound to a right inverse

`Every-Prime.pdf`, page K6. Let `A = J + Δ` be a real matrix with rows `ρ` and columns `ν`.
If `J Jᵀ = 36 G` with `G ≻ b I`, then `‖Jᵀ g‖ ≥ 6 √b ‖g‖`. If
`R = ∑_{u,v} (∑_j Δ_{uj} Δ_{vj})² ≤ r⁴`, then `‖Δᵀ g‖ ≤ r ‖g‖`. So `A` has a right inverse of
norm at most `1/(6√b − r)` (`right_inverse_of_gram`). With `b = .16` and `r = .4` the bound is
`1/2`, the singular-value test `σ(A) ≥ 2` of page I7.

Vectors are `EuclideanSpace`s, so the norms are the usual Euclidean norms, and `toE M` is the
continuous linear map of a matrix `M`.
-/

open Matrix Finset

namespace CliffordOrbit.Corollary

open CliffordOrbit.Transfer

variable {ρ ν ι : Type*} [Fintype ρ] [Fintype ν] [Fintype ι]

/-- The continuous linear map of a real matrix, between Euclidean spaces. -/
noncomputable def toE (M : Matrix ρ ν ℝ) : EuclideanSpace ℝ ν →L[ℝ] EuclideanSpace ℝ ρ :=
  (EuclideanSpace.equiv ρ ℝ).symm.toContinuousLinearMap ∘L
    LinearMap.toContinuousLinearMap (Matrix.mulVecLin M) ∘L
      (EuclideanSpace.equiv ν ℝ).toContinuousLinearMap

lemma toE_apply (M : Matrix ρ ν ℝ) (x : EuclideanSpace ℝ ν) :
    EuclideanSpace.equiv ρ ℝ (toE M x) = M *ᵥ (EuclideanSpace.equiv ν ℝ x) := by
  simp [toE]

lemma toE_add (M N : Matrix ρ ν ℝ) : toE (M + N) = toE M + toE N := by
  ext1 x
  apply (EuclideanSpace.equiv ρ ℝ).injective
  simp only [ContinuousLinearMap.add_apply, map_add, toE_apply, add_mulVec]

lemma norm_sq_eq_dot (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = (EuclideanSpace.equiv ι ℝ x) ⬝ᵥ (EuclideanSpace.equiv ι ℝ x) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp [dotProduct, sq]

lemma dot_transpose_self (J : Matrix ρ ν ℝ) (g : ρ → ℝ) :
    (Jᵀ *ᵥ g) ⬝ᵥ (Jᵀ *ᵥ g) = g ⬝ᵥ ((J * Jᵀ) *ᵥ g) := by
  rw [← mulVec_mulVec, dot_mulVec_eq J g]

lemma le_of_sq_le {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith

/-- `J Jᵀ = 36 G` and `G ⪰ b I` give `‖Jᵀ g‖² ≥ 36 b ‖g‖²`. -/
lemma gram_lower [DecidableEq ρ] (J : Matrix ρ ν ℝ) (G : Matrix ρ ρ ℝ) (b : ℝ)
    (hG : J * Jᵀ = (36 : ℝ) • G) (hGb : (G - b • 1).PosSemidef) (g : ρ → ℝ) :
    36 * b * (g ⬝ᵥ g) ≤ (Jᵀ *ᵥ g) ⬝ᵥ (Jᵀ *ᵥ g) := by
  rw [dot_transpose_self, hG]
  have h := ((posSemidef_iff_real _).mp hGb).2 g
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at h
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  nlinarith

/-- The fourth-power trace bound of page K6: `‖Δᵀ g‖⁴ ≤ R ‖g‖⁴`. -/
lemma fourth_power_bound (Δ : Matrix ρ ν ℝ) (g : ρ → ℝ) :
    ((Δᵀ *ᵥ g) ⬝ᵥ (Δᵀ *ᵥ g)) ^ 2 ≤
      (∑ u, ∑ v, (∑ j, Δ u j * Δ v j) ^ 2) * (g ⬝ᵥ g) ^ 2 := by
  rw [dot_transpose_self]
  set M := Δ * Δᵀ with hM
  have hMuv : ∀ u v, M u v = ∑ j, Δ u j * Δ v j := fun u v => by
    simp [hM, mul_apply]
  have hgg : g ⬝ᵥ g = ∑ i, g i ^ 2 := by simp [dotProduct, sq]
  have h1 : (g ⬝ᵥ (M *ᵥ g)) ^ 2 ≤ (g ⬝ᵥ g) * ∑ u, (M *ᵥ g) u ^ 2 := by
    rw [hgg]
    exact Finset.sum_mul_sq_le_sq_mul_sq univ g (M *ᵥ g)
  have h2 : ∑ u, (M *ᵥ g) u ^ 2 ≤ (∑ u, ∑ v, M u v ^ 2) * (g ⬝ᵥ g) := by
    rw [Finset.sum_mul, hgg]
    refine Finset.sum_le_sum fun u _ => ?_
    simp only [mulVec, dotProduct]
    exact Finset.sum_mul_sq_le_sq_mul_sq univ (fun v => M u v) g
  have h3 := mul_le_mul_of_nonneg_left h2 (dot_self_nonneg g)
  simp only [hMuv] at h3
  nlinarith [h1, h3]

/-- A lower bound `‖Mᵀ g‖ ≥ σ ‖g‖`, `σ > 0`, gives a right inverse of `M` of norm `≤ 1/σ`. -/
theorem right_inverse_of_lower [DecidableEq ρ] (M : Matrix ρ ν ℝ) (σ : ℝ) (hσ : 0 < σ)
    (hlow : ∀ g, σ * ‖g‖ ≤ ‖toE Mᵀ g‖) :
    ∃ B : EuclideanSpace ℝ ρ →L[ℝ] EuclideanSpace ℝ ν,
      (∀ g, toE M (B g) = g) ∧ ‖B‖ ≤ σ⁻¹ := by
  set e := EuclideanSpace.equiv ρ ℝ
  set e' := EuclideanSpace.equiv ν ℝ
  set P := M * Mᵀ with hP
  have hPdot : ∀ x : ρ → ℝ, x ⬝ᵥ (P *ᵥ x) = ‖toE Mᵀ (e.symm x)‖ ^ 2 := fun x => by
    rw [norm_sq_eq_dot, toE_apply, ← dot_transpose_self]
    simp [e]
  have hPpos : P.PosDef := by
    refine (posDef_iff_real P).mpr ⟨by rw [hP, transpose_mul, transpose_transpose], fun x hx => ?_⟩
    rw [hPdot]
    have hxn : 0 < ‖e.symm x‖ := norm_pos_iff.mpr (by simpa using hx)
    have h0 : 0 < ‖toE Mᵀ (e.symm x)‖ := lt_of_lt_of_le (mul_pos hσ hxn) (hlow (e.symm x))
    positivity
  have hunit : IsUnit P.det := isUnit_iff_ne_zero.mpr hPpos.det_pos.ne'
  refine ⟨toE (Mᵀ * P⁻¹), fun g => ?_, ?_⟩
  · apply e.injective
    rw [toE_apply, toE_apply, mulVec_mulVec, ← Matrix.mul_assoc, ← hP, mul_nonsing_inv _ hunit,
      one_mulVec]
  · refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hσ.le) fun h => ?_
    set x := e h
    set gv := P⁻¹ *ᵥ x
    have hBh : toE (Mᵀ * P⁻¹) h = toE Mᵀ (e.symm gv) := by
      apply e'.injective
      rw [toE_apply, toE_apply, ← mulVec_mulVec]
      simp [e, gv, x]
    have hPg : P *ᵥ gv = x := by
      simp only [gv, mulVec_mulVec, mul_nonsing_inv _ hunit, one_mulVec]
    rw [hBh]
    set N := ‖toE Mᵀ (e.symm gv)‖
    have hN2 : N ^ 2 = gv ⬝ᵥ x := by rw [← hPdot, hPg]
    have hcs : (gv ⬝ᵥ x) ^ 2 ≤ ‖e.symm gv‖ ^ 2 * ‖h‖ ^ 2 := by
      rw [norm_sq_eq_dot, norm_sq_eq_dot]
      have := Finset.sum_mul_sq_le_sq_mul_sq univ gv x
      simpa [dotProduct, sq, e, x] using this
    have hcs' : gv ⬝ᵥ x ≤ ‖e.symm gv‖ * ‖h‖ :=
      le_of_sq_le (by positivity) (by rw [mul_pow]; exact hcs)
    have hl := hlow (e.symm gv)
    have hN0 : 0 ≤ N := norm_nonneg _
    have key : σ * N ≤ ‖h‖ := by
      rcases hN0.eq_or_lt with hz | hpos
      · rw [← hz]; simp
      · have : σ * N ^ 2 ≤ N * ‖h‖ := by
          nlinarith [norm_nonneg h, norm_nonneg (e.symm gv)]
        nlinarith
    rw [inv_mul_eq_div, le_div_iff₀ hσ]
    linarith

/-- **Page K6, linear algebra.** If `J Jᵀ = 36 G`, `G ≻ b I`, `s² ≤ 36 b` and
`∑_{u,v} (∑_j Δ_{uj} Δ_{vj})² ≤ r⁴` with `0 ≤ r < s`, then `J + Δ` has a right inverse of norm
at most `1/(s − r)`. -/
theorem right_inverse_of_gram [DecidableEq ρ] (J Δ : Matrix ρ ν ℝ) (G : Matrix ρ ρ ℝ)
    (b s r : ℝ) (hG : J * Jᵀ = (36 : ℝ) • G) (hGb : (G - b • 1).PosDef)
    (hs2 : s ^ 2 ≤ 36 * b) (hr : 0 ≤ r)
    (hR : ∑ u, ∑ v, (∑ j, Δ u j * Δ v j) ^ 2 ≤ r ^ 4) (hrs : r < s) :
    ∃ B : EuclideanSpace ℝ ρ →L[ℝ] EuclideanSpace ℝ ν,
      (∀ g, toE (J + Δ) (B g) = g) ∧ ‖B‖ ≤ (s - r)⁻¹ := by
  refine right_inverse_of_lower (J + Δ) (s - r) (by linarith) fun g => ?_
  set e := EuclideanSpace.equiv ρ ℝ
  have hJ : s * ‖g‖ ≤ ‖toE Jᵀ g‖ := by
    have h1 := gram_lower J G b hG hGb.posSemidef (e g)
    rw [← toE_apply, ← norm_sq_eq_dot, ← norm_sq_eq_dot] at h1
    refine le_of_sq_le (norm_nonneg _) ?_
    nlinarith [norm_nonneg g]
  have hΔ : ‖toE Δᵀ g‖ ≤ r * ‖g‖ := by
    have h1 := fourth_power_bound Δ (e g)
    rw [← toE_apply, ← norm_sq_eq_dot, ← norm_sq_eq_dot] at h1
    have h2 : (‖toE Δᵀ g‖ ^ 2) ^ 2 ≤ (r ^ 2 * ‖g‖ ^ 2) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hR (sq_nonneg (‖g‖ ^ 2))
      nlinarith
    have h3 : ‖toE Δᵀ g‖ ^ 2 ≤ (r * ‖g‖) ^ 2 := by
      have := le_of_sq_le (by positivity) h2
      nlinarith
    exact le_of_sq_le (by positivity) h3
  have hsum : toE (J + Δ)ᵀ g = toE Jᵀ g + toE Δᵀ g := by
    rw [transpose_add, toE_add, ContinuousLinearMap.add_apply]
  rw [hsum]
  have := norm_sub_norm_le (toE Jᵀ g) (-toE Δᵀ g)
  rw [sub_neg_eq_add, norm_neg] at this
  nlinarith

/-- The paper's numbers: `G ≻ .16 I` and `R ≤ 16/625` give a right inverse of norm `≤ 1/2`,
that is `σ(A) ≥ 2`. -/
theorem right_inverse_K6 [DecidableEq ρ] (J Δ : Matrix ρ ν ℝ) (G : Matrix ρ ρ ℝ)
    (hG : J * Jᵀ = (36 : ℝ) • G) (hGb : (G - (4 / 25 : ℝ) • 1).PosDef)
    (hR : ∑ u, ∑ v, (∑ j, Δ u j * Δ v j) ^ 2 ≤ 16 / 625) :
    ∃ B : EuclideanSpace ℝ ρ →L[ℝ] EuclideanSpace ℝ ν,
      (∀ g, toE (J + Δ) (B g) = g) ∧ ‖B‖ ≤ 1 / 2 := by
  obtain ⟨B, hB, hn⟩ := right_inverse_of_gram J Δ G (4 / 25) (12 / 5) (2 / 5) hG hGb
    (by norm_num) (by norm_num) (le_of_le_of_eq hR (by norm_num)) (by norm_num)
  exact ⟨B, hB, by norm_num at hn ⊢; linarith⟩

end CliffordOrbit.Corollary
