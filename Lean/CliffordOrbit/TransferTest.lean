import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Part K, Theorem 3: the transfer test

`Every-Prime.pdf`, page K5. Let
`G = [[L + U₀C₀U₀ᵀ, B], [Bᵀ, D]]`, `W₀ = [U₀, cB]` and `K_b = diag(C₀, −c⁻²(D − bI)⁻¹)`
(the paper takes `c = p²`). Assume `L ⪰ aI`, `b < a` and `D ≻ bI`. For any matrix `Q` put
`S = Qᵀ(L − aI)(L − bI)Q`, `T = Qᵀ(L − aI)W₀` and `H = (W₀ᵀW₀ − TᵀS⁻¹T)/(a − b)`.
If `S ≻ 0`, `H ≻ 0` and `H⁻¹ + K_b ≻ 0`, then `G ≻ bI`.

The paper takes `Q = [W₀, LW₀, …, L^{k−1}W₀]` with `k = 1` or `2`; the theorem holds for every
`Q`. The paper's proof conjugates by `X^{−1/2}`, `X = L − bI`; the proof here uses quadratic forms
instead, with the same two steps:

* `quad_le_H`: completing the square gives `W₀ᵀX⁻¹W₀ ⪯ H`;
* `quad_Hinv_le`: by Cauchy–Schwarz, `uᵀH⁻¹u ≤ vᵀXv` for `u = W₀ᵀv`;
* `transfer_test`: the Schur complement of `D − bI` is then bounded below by `uᵀ(H⁻¹ + K_b)u`.
-/

open Matrix

namespace CliffordOrbit.Transfer

section basics

variable {n m : Type*} [Fintype n] [Fintype m]

lemma dot_mulVec_eq (A : Matrix n m ℝ) (v : n → ℝ) (w : m → ℝ) :
    v ⬝ᵥ (A *ᵥ w) = (Aᵀ *ᵥ v) ⬝ᵥ w := by
  rw [dotProduct_mulVec, mulVec_transpose]

lemma dot_mulVec_symm {M : Matrix n n ℝ} (hM : Mᵀ = M) (v w : n → ℝ) :
    v ⬝ᵥ (M *ᵥ w) = w ⬝ᵥ (M *ᵥ v) := by
  rw [dot_mulVec_eq, hM, dotProduct_comm]

lemma dot_self_nonneg (v : m → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma dot_self_pos {v : m → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v :=
  lt_of_le_of_ne (dot_self_nonneg v) (fun h => hv (dotProduct_self_eq_zero.mp h.symm))

lemma posDef_iff_real (M : Matrix n n ℝ) :
    M.PosDef ↔ Mᵀ = M ∧ ∀ x : n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (M *ᵥ x) := by
  simp only [PosDef, IsHermitian, conjTranspose_eq_transpose_of_trivial, star_trivial]

lemma posSemidef_iff_real (M : Matrix n n ℝ) :
    M.PosSemidef ↔ Mᵀ = M ∧ ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (M *ᵥ x) := by
  simp only [PosSemidef, IsHermitian, conjTranspose_eq_transpose_of_trivial, star_trivial]

/-- Cauchy–Schwarz for a positive definite form: `(vᵀXq)² ≤ (vᵀXv)(qᵀXq)`. -/
lemma cauchy_schwarz {X : Matrix n n ℝ} (hXs : Xᵀ = X)
    (hX : ∀ x : n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (X *ᵥ x)) (v q : n → ℝ) :
    (v ⬝ᵥ (X *ᵥ q)) ^ 2 ≤ (v ⬝ᵥ (X *ᵥ v)) * (q ⬝ᵥ (X *ᵥ q)) := by
  by_cases hq : q = 0
  · subst hq
    simp
  have hC := hX q hq
  have hsym : q ⬝ᵥ (X *ᵥ v) = v ⬝ᵥ (X *ᵥ q) := dot_mulVec_symm hXs q v
  have key : 0 ≤ ((q ⬝ᵥ (X *ᵥ q)) • v - (v ⬝ᵥ (X *ᵥ q)) • q) ⬝ᵥ
      (X *ᵥ ((q ⬝ᵥ (X *ᵥ q)) • v - (v ⬝ᵥ (X *ᵥ q)) • q)) := by
    by_cases h0 : (q ⬝ᵥ (X *ᵥ q)) • v - (v ⬝ᵥ (X *ᵥ q)) • q = 0
    · rw [h0]
      simp
    · exact (hX _ h0).le
  have expand : ((q ⬝ᵥ (X *ᵥ q)) • v - (v ⬝ᵥ (X *ᵥ q)) • q) ⬝ᵥ
      (X *ᵥ ((q ⬝ᵥ (X *ᵥ q)) • v - (v ⬝ᵥ (X *ᵥ q)) • q)) =
      (q ⬝ᵥ (X *ᵥ q)) * ((q ⬝ᵥ (X *ᵥ q)) * (v ⬝ᵥ (X *ᵥ v)) - (v ⬝ᵥ (X *ᵥ q)) ^ 2) := by
    simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hsym]
    ring
  rw [expand] at key
  have := (mul_nonneg_iff_of_pos_left hC).mp key
  nlinarith

end basics

section theorem3

variable {ι κ μ γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ] [Fintype γ] [DecidableEq γ]

/-- `S = Qᵀ(L − aI)(L − bI)Q`. -/
noncomputable def Smat (L : Matrix ι ι ℝ) (Q : Matrix ι γ ℝ) (a b : ℝ) : Matrix γ γ ℝ :=
  Qᵀ * (L - a • 1) * (L - b • 1) * Q

/-- `T = Qᵀ(L − aI)W₀`. -/
noncomputable def Tmat {ω : Type*} (L : Matrix ι ι ℝ) (Q : Matrix ι γ ℝ) (W₀ : Matrix ι ω ℝ)
    (a : ℝ) : Matrix γ ω ℝ :=
  Qᵀ * (L - a • 1) * W₀

/-- `H = (W₀ᵀW₀ − TᵀS⁻¹T)/(a − b)`. -/
noncomputable def Hmat {ω : Type*} [Fintype ω] (L : Matrix ι ι ℝ) (Q : Matrix ι γ ℝ)
    (W₀ : Matrix ι ω ℝ) (a b : ℝ) : Matrix ω ω ℝ :=
  (a - b)⁻¹ • (W₀ᵀ * W₀ - (Tmat L Q W₀ a)ᵀ * (Smat L Q a b)⁻¹ * Tmat L Q W₀ a)

/-- Completing the square: `zᵀ(L − bI)⁻¹z ≤ wᵀHw` for `z = W₀w`. -/
lemma quad_le_H {ω : Type*} [Fintype ω] (L : Matrix ι ι ℝ) (Q : Matrix ι γ ℝ)
    (W₀ : Matrix ι ω ℝ) (a b : ℝ) (hab : b < a) (hY : (L - a • 1).PosSemidef)
    (hS : (Smat L Q a b).PosDef) (w : ω → ℝ) :
    (W₀ *ᵥ w) ⬝ᵥ ((L - b • 1)⁻¹ *ᵥ (W₀ *ᵥ w)) ≤ w ⬝ᵥ (Hmat L Q W₀ a b *ᵥ w) := by
  set Y := L - a • 1 with hYdef
  set X := L - b • 1 with hXdef
  set S := Smat L Q a b with hSdef
  set T := Tmat L Q W₀ a with hTdef
  obtain ⟨hYs, hYpos⟩ := (posSemidef_iff_real Y).mp hY
  obtain ⟨hSs, -⟩ := (posDef_iff_real S).mp hS
  have hXY : X = Y + (a - b) • 1 := by
    rw [hXdef, hYdef, sub_smul]
    abel
  have hXs : Xᵀ = X := by
    rw [hXY, transpose_add, hYs, transpose_smul, transpose_one]
  have hXpos : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (X *ᵥ x) := by
    intro x hx
    rw [hXY, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    have := hYpos x
    have := dot_self_pos hx
    nlinarith
  have hXdet : IsUnit X.det :=
    isUnit_iff_ne_zero.mpr ((posDef_iff_real X).mpr ⟨hXs, hXpos⟩).det_pos.ne'
  have hSdet : IsUnit S.det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  have hXinv : X * X⁻¹ = 1 := mul_nonsing_inv X hXdet
  have hSinv : S * S⁻¹ = 1 := mul_nonsing_inv S hSdet
  have hXis : X⁻¹ᵀ = X⁻¹ := by rw [transpose_nonsing_inv, hXs]
  have hSis : S⁻¹ᵀ = S⁻¹ := by rw [transpose_nonsing_inv, hSs]
  have hcomm : Y * X = X * Y := by
    rw [hXY, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul]
  -- `Y X` is positive semidefinite.
  have hYX : ∀ x : ι → ℝ, 0 ≤ x ⬝ᵥ ((Y * X) *ᵥ x) := by
    intro x
    rw [hXY, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, add_mulVec, smul_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec, dot_mulVec_eq Y, hYs]
    have := dot_self_nonneg (Y *ᵥ x)
    have := hYpos x
    nlinarith
  obtain ⟨z, hz⟩ : ∃ z, W₀ *ᵥ w = z := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, T *ᵥ w = g := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, S⁻¹ *ᵥ g = m := ⟨_, rfl⟩
  have hTz : Qᵀ *ᵥ (Y *ᵥ z) = g := by
    rw [← hz, ← hg, hTdef, Tmat, mulVec_mulVec, mulVec_mulVec, ← hYdef]
  -- The four terms of `eᵀ(YX)e` for `e = X⁻¹z − Qm`.
  have t1 : (X⁻¹ *ᵥ z) ⬝ᵥ ((Y * X) *ᵥ (X⁻¹ *ᵥ z)) = z ⬝ᵥ z - (a - b) * (z ⬝ᵥ (X⁻¹ *ᵥ z)) := by
    rw [mulVec_mulVec, Matrix.mul_assoc, hXinv, Matrix.mul_one]
    have hY' : Y = X - (a - b) • 1 := by rw [hXY]; abel
    rw [hY', sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, dot_mulVec_symm hXs, mulVec_mulVec, hXinv, one_mulVec,
      dotProduct_comm (X⁻¹ *ᵥ z) z]
  have t2 : (X⁻¹ *ᵥ z) ⬝ᵥ ((Y * X) *ᵥ (Q *ᵥ m)) = g ⬝ᵥ m := by
    rw [hcomm, ← mulVec_mulVec, dot_mulVec_eq X, hXs, mulVec_mulVec, hXinv, one_mulVec,
      dot_mulVec_eq Y, hYs, dot_mulVec_eq Q, hTz]
  have t3 : (Q *ᵥ m) ⬝ᵥ ((Y * X) *ᵥ (X⁻¹ *ᵥ z)) = g ⬝ᵥ m := by
    rw [mulVec_mulVec z, Matrix.mul_assoc, hXinv, Matrix.mul_one,
      dotProduct_comm, dot_mulVec_eq Q, hTz]
  have t4 : (Q *ᵥ m) ⬝ᵥ ((Y * X) *ᵥ (Q *ᵥ m)) = g ⬝ᵥ m := by
    rw [dotProduct_comm, dot_mulVec_eq Q, mulVec_mulVec, mulVec_mulVec]
    have hQS : Qᵀ * (Y * X) * Q = S := by
      rw [hSdef, Smat, ← hYdef, ← hXdef]
      simp only [Matrix.mul_assoc]
    rw [hQS, ← hm, mulVec_mulVec, hSinv, one_mulVec, dotProduct_comm]
  have hnn := hYX (X⁻¹ *ᵥ z - Q *ᵥ m)
  rw [mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, t1, t2, t3, t4] at hnn
  -- The quadratic form of `H`.
  have hH : w ⬝ᵥ (Hmat L Q W₀ a b *ᵥ w) = (a - b)⁻¹ * (z ⬝ᵥ z - g ⬝ᵥ m) := by
    rw [Hmat, ← hSdef, ← hTdef, smul_mulVec, dotProduct_smul, smul_eq_mul, sub_mulVec,
      dotProduct_sub, ← mulVec_mulVec, dot_mulVec_eq W₀ᵀ, transpose_transpose, hz,
      ← mulVec_mulVec, ← mulVec_mulVec, dot_mulVec_eq Tᵀ, transpose_transpose, hg, hm]
  rw [hH, hz]
  have hab' : 0 < a - b := sub_pos.mpr hab
  rw [le_inv_mul_iff₀ hab']
  linarith

/-- Cauchy–Schwarz: `uᵀH⁻¹u ≤ vᵀ(L − bI)v` for `u = W₀ᵀv`. -/
lemma quad_Hinv_le {ω : Type*} [Fintype ω] [DecidableEq ω] (L : Matrix ι ι ℝ)
    (Q : Matrix ι γ ℝ) (W₀ : Matrix ι ω ℝ) (a b : ℝ) (hab : b < a)
    (hY : (L - a • 1).PosSemidef) (hS : (Smat L Q a b).PosDef)
    (hH : (Hmat L Q W₀ a b).PosDef) (v : ι → ℝ) :
    (W₀ᵀ *ᵥ v) ⬝ᵥ ((Hmat L Q W₀ a b)⁻¹ *ᵥ (W₀ᵀ *ᵥ v)) ≤ v ⬝ᵥ ((L - b • 1) *ᵥ v) := by
  set X := L - b • 1 with hXdef
  set H := Hmat L Q W₀ a b with hHdef
  obtain ⟨hYs, hYpos⟩ := (posSemidef_iff_real (L - a • 1)).mp hY
  obtain ⟨hHs, hHpos⟩ := (posDef_iff_real H).mp hH
  have hXY : X = (L - a • 1) + (a - b) • 1 := by
    rw [hXdef, sub_smul]
    abel
  have hXs : Xᵀ = X := by
    rw [hXY, transpose_add, hYs, transpose_smul, transpose_one]
  have hXpos : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (X *ᵥ x) := by
    intro x hx
    rw [hXY, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    have := hYpos x
    have := dot_self_pos hx
    nlinarith
  have hXdet : IsUnit X.det :=
    isUnit_iff_ne_zero.mpr ((posDef_iff_real X).mpr ⟨hXs, hXpos⟩).det_pos.ne'
  have hHdet : IsUnit H.det := isUnit_iff_ne_zero.mpr hH.det_pos.ne'
  have hXinv : X * X⁻¹ = 1 := mul_nonsing_inv X hXdet
  have hXis : X⁻¹ᵀ = X⁻¹ := by rw [transpose_nonsing_inv, hXs]
  have hHinv : H * H⁻¹ = 1 := mul_nonsing_inv H hHdet
  obtain ⟨u, hu⟩ : ∃ u, W₀ᵀ *ᵥ v = u := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, H⁻¹ *ᵥ u = w := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, W₀ *ᵥ w = z := ⟨_, rfl⟩
  have hHw : H *ᵥ w = u := by rw [← hw, mulVec_mulVec, hHinv, one_mulVec]
  -- `wᵀHw = uᵀw = uᵀH⁻¹u`.
  have hq : w ⬝ᵥ (H *ᵥ w) = u ⬝ᵥ w := by rw [hHw, dotProduct_comm]
  have hvz : v ⬝ᵥ z = u ⬝ᵥ w := by rw [← hz, dot_mulVec_eq, hu]
  have hqnn : 0 ≤ u ⬝ᵥ w := by
    rw [← hq]
    by_cases hw0 : w = 0
    · rw [hw0]
      simp
    · exact (hHpos w hw0).le
  -- Cauchy–Schwarz in the `X` form, with `q = X⁻¹z`.
  have hcs := cauchy_schwarz hXs hXpos v (X⁻¹ *ᵥ z)
  have hXq : X *ᵥ (X⁻¹ *ᵥ z) = z := by rw [mulVec_mulVec, hXinv, one_mulVec]
  rw [hXq, hvz, dotProduct_comm (X⁻¹ *ᵥ z) z] at hcs
  have h1 := quad_le_H L Q W₀ a b hab hY hS w
  rw [hz, ← hXdef, ← hHdef, hq] at h1
  have hvX : 0 ≤ v ⬝ᵥ (X *ᵥ v) := by
    by_cases hv0 : v = 0
    · rw [hv0]
      simp
    · exact (hXpos v hv0).le
  have h2 : (u ⬝ᵥ w) ^ 2 ≤ (v ⬝ᵥ (X *ᵥ v)) * (u ⬝ᵥ w) :=
    hcs.trans (mul_le_mul_of_nonneg_left h1 hvX)
  rw [hu, hw]
  nlinarith

/-- **Part K, Theorem 3.** -/
theorem transfer_test (L : Matrix ι ι ℝ) (U₀ : Matrix ι κ ℝ) (C₀ : Matrix κ κ ℝ)
    (B : Matrix ι μ ℝ) (D : Matrix μ μ ℝ) (Q : Matrix ι γ ℝ) (a b c : ℝ)
    (hab : b < a) (hc : c ≠ 0) (hC₀ : C₀ᵀ = C₀)
    (hL : (L - a • 1).PosSemidef) (hD : (D - b • 1).PosDef)
    (hS : (Smat L Q a b).PosDef)
    (hH : (Hmat L Q (fromCols U₀ (c • B)) a b).PosDef)
    (hHK : ((Hmat L Q (fromCols U₀ (c • B)) a b)⁻¹ +
      fromBlocks C₀ 0 0 (-(c ^ 2)⁻¹ • (D - b • 1)⁻¹)).PosDef) :
    (fromBlocks (L + U₀ * C₀ * U₀ᵀ) B Bᵀ D - b • 1).PosDef := by
  set W₀ := fromCols U₀ (c • B) with hW
  set H := Hmat L Q W₀ a b with hHdef
  set Dm := D - b • 1 with hDm
  set K := fromBlocks C₀ 0 0 (-(c ^ 2)⁻¹ • Dm⁻¹) with hKdef
  set X := L - b • 1 with hXdef
  obtain ⟨hYs, hYpos⟩ := (posSemidef_iff_real (L - a • 1)).mp hL
  obtain ⟨hDs, hDpos⟩ := (posDef_iff_real Dm).mp hD
  obtain ⟨-, hHKpos⟩ := (posDef_iff_real (H⁻¹ + K)).mp hHK
  have hLs : Lᵀ = L := by
    have h := hYs
    rw [transpose_sub, transpose_smul, transpose_one] at h
    exact sub_left_injective h
  have hDs' : Dᵀ = D := by
    have h := hDs
    rw [hDm, transpose_sub, transpose_smul, transpose_one] at h
    exact sub_left_injective h
  have hXY : X = (L - a • 1) + (a - b) • 1 := by
    rw [hXdef, sub_smul]
    abel
  have hXs : Xᵀ = X := by
    rw [hXdef, transpose_sub, hLs, transpose_smul, transpose_one]
  have hXpos : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (X *ᵥ x) := by
    intro x hx
    rw [hXY, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    have := hYpos x
    have := dot_self_pos hx
    nlinarith
  have hDdet : IsUnit Dm.det := isUnit_iff_ne_zero.mpr hD.det_pos.ne'
  have hDinv : Dm * Dm⁻¹ = 1 := mul_nonsing_inv Dm hDdet
  -- The block form of `G − bI`.
  have hG : fromBlocks (L + U₀ * C₀ * U₀ᵀ) B Bᵀ D - b • 1 =
      fromBlocks (X + U₀ * C₀ * U₀ᵀ) B Bᵀ Dm := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [hXdef, Matrix.one_apply, sub_apply, add_apply, smul_apply]
      ring
    all_goals simp [hDm, Matrix.one_apply, sub_apply, smul_apply]
  rw [hG, posDef_iff_real]
  refine ⟨?_, ?_⟩
  · rw [fromBlocks_transpose, transpose_transpose, transpose_add, hXs, hDs, transpose_mul,
      transpose_mul, transpose_transpose, hC₀, Matrix.mul_assoc]
  intro x hx
  set v : ι → ℝ := x ∘ Sum.inl with hv
  set e : μ → ℝ := x ∘ Sum.inr with he
  have hxve : x = Sum.elim v e := by
    funext i
    rcases i with i | i <;> rfl
  have hdot : ∀ y : ι ⊕ μ → ℝ, x ⬝ᵥ y = v ⬝ᵥ (y ∘ Sum.inl) + e ⬝ᵥ (y ∘ Sum.inr) := by
    intro y
    simp only [dotProduct, Fintype.sum_sum_type, hv, he, Function.comp_apply]
  -- The quadratic form of `G − bI`.
  have hform : x ⬝ᵥ (fromBlocks (X + U₀ * C₀ * U₀ᵀ) B Bᵀ Dm *ᵥ x) =
      v ⬝ᵥ (X *ᵥ v) + v ⬝ᵥ ((U₀ * C₀ * U₀ᵀ) *ᵥ v) + 2 * (v ⬝ᵥ (B *ᵥ e)) + e ⬝ᵥ (Dm *ᵥ e) := by
    rw [hdot, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, ← hv, ← he,
      add_mulVec, dotProduct_add, dotProduct_add, dotProduct_add, dot_mulVec_eq Bᵀ,
      transpose_transpose, dotProduct_comm (B *ᵥ e)]
    ring
  -- `u = W₀ᵀv` in blocks.
  set u := W₀ᵀ *ᵥ v with hu
  have hu1 : u ∘ Sum.inl = U₀ᵀ *ᵥ v := by
    funext k
    simp [hu, hW, mulVec, dotProduct, fromCols, transpose_apply]
  have hu2 : u ∘ Sum.inr = c • (Bᵀ *ᵥ v) := by
    funext k
    simp [hu, hW, mulVec, dotProduct, fromCols, transpose_apply, Finset.mul_sum]
    ring_nf
  have hdotu : ∀ y : κ ⊕ μ → ℝ, u ⬝ᵥ y = (u ∘ Sum.inl) ⬝ᵥ (y ∘ Sum.inl) +
      (u ∘ Sum.inr) ⬝ᵥ (y ∘ Sum.inr) := by
    intro y
    simp only [dotProduct, Fintype.sum_sum_type, Function.comp_apply]
  -- `uᵀK u = vᵀU₀C₀U₀ᵀv − (Bᵀv)ᵀ(D − bI)⁻¹(Bᵀv)`.
  have hK : u ⬝ᵥ (K *ᵥ u) = v ⬝ᵥ ((U₀ * C₀ * U₀ᵀ) *ᵥ v) -
      (Bᵀ *ᵥ v) ⬝ᵥ (Dm⁻¹ *ᵥ (Bᵀ *ᵥ v)) := by
    rw [hdotu, hKdef, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, hu1, hu2,
      zero_mulVec, zero_mulVec, add_zero, zero_add]
    simp only [smul_mulVec, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [← dot_mulVec_eq U₀ v, mulVec_mulVec, mulVec_mulVec]
    field_simp
    ring
  -- Completing the square in `e`.
  have hsq : 0 ≤ e ⬝ᵥ (Dm *ᵥ e) + 2 * (v ⬝ᵥ (B *ᵥ e)) +
      (Bᵀ *ᵥ v) ⬝ᵥ (Dm⁻¹ *ᵥ (Bᵀ *ᵥ v)) := by
    have h0 : 0 ≤ (e + Dm⁻¹ *ᵥ (Bᵀ *ᵥ v)) ⬝ᵥ (Dm *ᵥ (e + Dm⁻¹ *ᵥ (Bᵀ *ᵥ v))) := by
      by_cases hf : e + Dm⁻¹ *ᵥ (Bᵀ *ᵥ v) = 0
      · rw [hf]
        simp
      · exact (hDpos _ hf).le
    have h1 : Dm *ᵥ (Dm⁻¹ *ᵥ (Bᵀ *ᵥ v)) = Bᵀ *ᵥ v := by
      rw [mulVec_mulVec, hDinv, one_mulVec]
    rw [mulVec_add, h1, dotProduct_add, add_dotProduct, add_dotProduct,
      dot_mulVec_symm hDs (Dm⁻¹ *ᵥ (Bᵀ *ᵥ v)) e, h1, dotProduct_comm (Dm⁻¹ *ᵥ (Bᵀ *ᵥ v)),
      dot_mulVec_eq Bᵀ, transpose_transpose] at h0
    have h2 : (B *ᵥ e) ⬝ᵥ v = v ⬝ᵥ (B *ᵥ e) := dotProduct_comm _ _
    linarith
  have hCS := quad_Hinv_le L Q W₀ a b hab hL hS hH v
  rw [← hu, ← hXdef, ← hHdef] at hCS
  rw [hform]
  by_cases hv0 : v = 0
  · -- Then `e ≠ 0` and only the `D − bI` block remains.
    have he0 : e ≠ 0 := by
      intro he0
      apply hx
      rw [hxve, hv0, he0]
      funext i
      rcases i with i | i <;> rfl
    have := hDpos e he0
    rw [hv0]
    simp only [zero_dotProduct, mulVec_zero, dotProduct_zero, mul_zero, add_zero, zero_add]
    exact this
  · by_cases hu0 : u = 0
    · have hK0 : u ⬝ᵥ (K *ᵥ u) = 0 := by rw [hu0]; simp
      have := hXpos v hv0
      linarith
    · have := hHKpos u hu0
      rw [add_mulVec, dotProduct_add] at this
      linarith

end theorem3

end CliffordOrbit.Transfer
