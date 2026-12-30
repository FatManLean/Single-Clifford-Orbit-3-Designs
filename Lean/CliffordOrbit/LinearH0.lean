import CliffordOrbit.HZero
import CliffordOrbit.I7General

/-!
# The linear error at `h₀`, without curve estimates

By `paperMap_add_Jp_h0`, `F(w_c) + J h₀ = (δ/2) a` with `a_v = 1` exactly on rows in the repeated
class `{1, −2, −1/2}`. Counting classes with the invariant `T(s) = (s² + s + 1)³/(s²(s + 1)²)`, the
paper's row choice (`hcover`, `6 n ≤ p + 5`) has at most one such row and `p k ≤ 6 n`. Hence
`√p ‖F(w_c) + J h₀‖ ≤ 1.225 ‖F(w_c)‖` (`hlin_h0`): the linear hypothesis of Theorem 1 holds at
`h₀` with `ℓ = 1.225` for every prime `p ≡ 3 (mod 4)`, `p ≥ 5`. Numerically `ℓ → √1.5 = 1.2247`.
-/

open Finset

namespace CliffordOrbit

open Classical

variable {p : ℕ} [hp : Fact p.Prime]

/-- The class invariant `T(s) = (s² + s + 1)³/(s²(s + 1)²)`. -/
noncomputable def Tinv (s : ZMod p) : ZMod p := (s ^ 2 + s + 1) ^ 3 / (s ^ 2 * (s + 1) ^ 2)

lemma add_one_ne {s : ZMod p} (hs1 : s ≠ -1) : s + 1 ≠ 0 := fun h =>
  hs1 (eq_neg_of_add_eq_zero_left h)

lemma Tinv_step {s r : ZMod p} (hs0 : s ≠ 0) (hs1 : s ≠ -1) (h : RowStep s r) :
    Tinv r = Tinv s := by
  have hs1' := add_one_ne hs1
  rcases h with rfl | rfl
  · unfold Tinv
    have hi : s⁻¹ + 1 ≠ 0 := by
      rw [show s⁻¹ + 1 = s⁻¹ * (s + 1) by field_simp; ring]
      exact mul_ne_zero (inv_ne_zero hs0) hs1'
    rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero _ (inv_ne_zero hs0)) (pow_ne_zero _ hi))
      (mul_ne_zero (pow_ne_zero _ hs0) (pow_ne_zero _ hs1'))]
    field_simp
    ring
  · unfold Tinv
    congr 1 <;> ring

lemma Tinv_of_reflTransGen {s r : ZMod p} (h : Relation.ReflTransGen RowStep s r)
    (hs0 : s ≠ 0) (hs1 : s ≠ -1) : Tinv r = Tinv s := by
  induction h with
  | refl => rfl
  | tail hsb hbc ih =>
    obtain ⟨-, hb0, hb1⟩ := lineTest_of_reflTransGen hsb hs0 hs1 (fun _ => 0)
    rw [Tinv_step hb0 hb1 hbc, ih]

/-- Each value of `T` is taken at most six times. -/
lemma card_fiber_le (c : ZMod p) :
    ((univ : Finset (ZMod p)).filter fun s => s ≠ 0 ∧ s ≠ -1 ∧ Tinv s = c).card ≤ 6 := by
  open Polynomial in
  set P : (ZMod p)[X] := (X ^ 2 + X + 1) ^ 3 - C c * (X ^ 2 * (X + 1) ^ 2) with hP
  have hP0 : P ≠ 0 := fun h => by
    have := congrArg (Polynomial.eval 0) h
    simp [hP] at this
  have hdeg : P.natDegree ≤ 6 := by
    rw [hP]
    compute_degree
  calc _ ≤ P.roots.toFinset.card := by
        refine card_le_card fun s hs => ?_
        simp only [mem_filter, mem_univ, true_and] at hs
        obtain ⟨hs0, hs1, hT⟩ := hs
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot, hP]
        simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C]
        rw [← hT, Tinv, div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ hs0)
          (pow_ne_zero _ (add_one_ne hs1))), sub_self]
    _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ 6 := hdeg

/-- `T(s) = T(1)` exactly on the repeated class. -/
lemma Tinv_eq_one_iff (h5 : 5 ≤ p) {s : ZMod p} (hs0 : s ≠ 0) (hs1 : s ≠ -1) :
    Tinv s = Tinv 1 ↔ s - 1 = 0 ∨ s + 2 = 0 ∨ 2 * s + 1 = 0 := by
  have h2 := two_ne (p := p) h5
  have hs1' := add_one_ne hs1
  have h4 : (1 : ZMod p) ^ 2 * (1 + 1) ^ 2 ≠ 0 := by
    rw [one_pow, one_mul]
    exact pow_ne_zero _ (by rw [one_add_one_eq_two]; exact h2)
  have hden : s ^ 2 * (s + 1) ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero _ hs0) (pow_ne_zero _ hs1')
  unfold Tinv
  rw [div_eq_div_iff hden h4]
  have key : ((s ^ 2 + s + 1) ^ 3 * (1 ^ 2 * (1 + 1) ^ 2) =
      (1 ^ 2 + 1 + 1) ^ 3 * (s ^ 2 * (s + 1) ^ 2)) ↔
      (s - 1) ^ 2 * (s + 2) ^ 2 * (2 * s + 1) ^ 2 = 0 :=
    ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
  rw [key]
  simp only [mul_eq_zero, pow_eq_zero_iff two_ne_zero, or_assoc]

/-- The repeated class has at most three elements. -/
lemma card_fiber_one_le (h5 : 5 ≤ p) :
    ((univ : Finset (ZMod p)).filter fun s => s ≠ 0 ∧ s ≠ -1 ∧ Tinv s = Tinv 1).card ≤ 3 := by
  have h2 := two_ne (p := p) h5
  calc _ ≤ ({1, -2, -(2 : ZMod p)⁻¹} : Finset (ZMod p)).card := by
        refine card_le_card fun s hs => ?_
        simp only [mem_filter, mem_univ, true_and] at hs
        obtain ⟨hs0, hs1, hT⟩ := hs
        rcases (Tinv_eq_one_iff h5 hs0 hs1).mp hT with h | h | h
        · simp [show s = 1 by linear_combination h]
        · simp [show s = -2 by linear_combination h]
        · have : s = -(2 : ZMod p)⁻¹ := by
            field_simp
            linear_combination h
          simp [this]
    _ ≤ 3 := card_le_three

/-- `a_v = 1` exactly on the repeated class. -/
lemma coincR_vdir (h5 : 5 ≤ p) {s : ZMod p} (hs0 : s ≠ 0) (hs1 : s ≠ -1) :
    coincR (vdir s) = if Tinv s = Tinv 1 then 1 else 0 := by
  have h3 := three_ne (p := p) h5
  have e1 : (s = -1 - s) ↔ 2 * s + 1 = 0 :=
    ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
  have e2 : ((1 : ZMod p) = -1 - s) ↔ s + 2 = 0 :=
    ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
  have e3 : ((1 : ZMod p) = s) ↔ s - 1 = 0 :=
    ⟨fun h => by linear_combination -h, fun h => by linear_combination -h⟩
  have hc : coinc (vdir s) = (if 2 * s + 1 = 0 then 1 else 0) + (if s + 2 = 0 then 1 else 0) +
      (if s - 1 = 0 then 1 else 0) := by
    simp only [coinc, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, e1, e2, e3]
  rw [coincR, hc]
  have hiff := Tinv_eq_one_iff h5 hs0 hs1
  by_cases a : s - 1 = 0 <;> by_cases b : s + 2 = 0 <;> by_cases c : 2 * s + 1 = 0
  all_goals first
    | exact absurd (show (3 : ZMod p) = 0 by linear_combination b - a) h3
    | exact absurd (show (3 : ZMod p) = 0 by linear_combination c - 2 * a) h3
    | exact absurd (show (3 : ZMod p) = 0 by linear_combination 2 * b - c) h3
    | simp [a, b, c, hiff]

section rows

variable {ρ : Type*} [Fintype ρ]

/-- **Counting classes.** With every direction covered (`hcover`) and `6 n ≤ p + 5`, at most one
row lies in the repeated class, and `p + 6k ≤ 6n + 5`. -/
theorem rows_repeated (h5 : 5 ≤ p) (rowOf : ρ → ZMod p)
    (hcover : ∀ s : ZMod p, s ≠ 0 → s ≠ -1 → ∃ r, Relation.ReflTransGen RowStep s (rowOf r))
    (hcard : 6 * Fintype.card ρ ≤ p + 5) :
    ((univ : Finset ρ).filter fun r => Tinv (rowOf r) = Tinv 1).card ≤ 1 ∧
      p + 6 * ((univ : Finset ρ).filter fun r => Tinv (rowOf r) = Tinv 1).card ≤
        6 * Fintype.card ρ + 5 := by
  set k := ((univ : Finset ρ).filter fun r => Tinv (rowOf r) = Tinv 1).card with hk
  set S := (univ : Finset (ZMod p)).filter fun s => s ≠ 0 ∧ s ≠ -1 with hS
  set fib := fun c : ZMod p =>
    (univ : Finset (ZMod p)).filter fun s => s ≠ 0 ∧ s ≠ -1 ∧ Tinv s = c with hfib
  set other := (univ : Finset ρ).filter fun r => ¬Tinv (rowOf r) = Tinv 1 with hother
  have hSsub : S ⊆ fib (Tinv 1) ∪ other.biUnion fun r => fib (Tinv (rowOf r)) := by
    intro s hs
    simp only [hS, mem_filter, mem_univ, true_and] at hs
    obtain ⟨r, hr⟩ := hcover s hs.1 hs.2
    have hT := (Tinv_of_reflTransGen hr hs.1 hs.2).symm
    by_cases hrep : Tinv (rowOf r) = Tinv 1
    · exact mem_union_left _ (by simp [hfib, hs.1, hs.2, hT, hrep])
    · refine mem_union_right _ (mem_biUnion.mpr ⟨r, by simp [hother, hrep], ?_⟩)
      simp [hfib, hs.1, hs.2, hT]
  have hScard : S.card = p - 2 := by
    have : S = (univ.erase 0).erase (-1) := by
      ext s
      simp [hS, and_comm]
    rw [this, card_erase_of_mem, card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
    · omega
    · simp only [mem_erase, mem_univ, and_true]
      exact neg_ne_zero.mpr one_ne_zero
  have hbound : p - 2 ≤ 3 + 6 * other.card := by
    rw [← hScard]
    calc S.card ≤ (fib (Tinv 1) ∪ other.biUnion fun r => fib (Tinv (rowOf r))).card :=
          card_le_card hSsub
      _ ≤ (fib (Tinv 1)).card + (other.biUnion fun r => fib (Tinv (rowOf r))).card :=
          card_union_le _ _
      _ ≤ 3 + ∑ r ∈ other, (fib (Tinv (rowOf r))).card :=
          add_le_add (card_fiber_one_le h5) card_biUnion_le
      _ ≤ 3 + ∑ r ∈ other, 6 := add_le_add_left (sum_le_sum fun r _ => card_fiber_le _) _
      _ = 3 + 6 * other.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hsplit : k + other.card = Fintype.card ρ := by
    rw [hk, hother, filter_card_add_filter_neg_card_eq_card, card_univ]
  have hp2 : 2 ≤ p := hp.out.two_le
  constructor <;> omega

/-- `‖F(w_c)‖² = n δ²`. -/
lemma norm_sq_paperMap_wc (h5 : 5 ≤ p) (c : ZMod p) (hc : c ≠ 0) (rowOf : ρ → ZMod p)
    (hrow : ∀ r, rowOf r ≠ 0 ∧ rowOf r ≠ -1) :
    ‖paperMap rowOf (wc c)‖ ^ 2 = Fintype.card ρ * δp p ^ 2 := by
  rw [paperMap_wc h5 c hc rowOf hrow, EuclideanSpace.norm_sq_eq]
  have e : ∀ r : ρ, ‖((EuclideanSpace.equiv ρ ℝ).symm fun _ =>
      4 * ((p : ℝ) - 1) / (p * (p + 2))) r‖ ^ 2 = δp p ^ 2 := fun r => by
    change ‖4 * ((p : ℝ) - 1) / (p * (p + 2))‖ ^ 2 = _
    rw [Real.norm_eq_abs, sq_abs, δp]
  rw [Finset.sum_congr rfl fun r _ => e r, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **The linear hypothesis of Theorem 1 at `h₀`**, with `ℓ = 1.225`, for every prime
`p ≡ 3 (mod 4)` and the paper's choice of rows. No curve estimate is used. -/
theorem hlin_h0 (h5 : 5 ≤ p) (hp4 : p % 4 = 3) (c : ZMod p) (hc : c ≠ 0) (rowOf : ρ → ZMod p)
    (hrow : ∀ r, rowOf r ≠ 0 ∧ rowOf r ≠ -1)
    (hcover : ∀ s : ZMod p, s ≠ 0 → s ≠ -1 → ∃ r, Relation.ReflTransGen RowStep s (rowOf r))
    (hcard : 6 * Fintype.card ρ ≤ p + 5) :
    √(p : ℝ) * ‖paperMap rowOf (wc c) + Corollary.toE (Jp c rowOf) (h0 c)‖ ≤
      49 / 40 * ‖paperMap rowOf (wc c)‖ := by
  obtain ⟨hk1, hk⟩ := rows_repeated h5 rowOf hcover hcard
  set k := ((univ : Finset ρ).filter fun r => Tinv (rowOf r) = Tinv 1).card with hkdef
  have hlinsq : ‖paperMap rowOf (wc c) + Corollary.toE (Jp c rowOf) (h0 c)‖ ^ 2 =
      (δp p / 2) ^ 2 * k := by
    rw [paperMap_add_Jp_h0 h5 hp4 c hc rowOf hrow, EuclideanSpace.norm_sq_eq]
    have e : ∀ r : ρ, ‖((EuclideanSpace.equiv ρ ℝ).symm fun r =>
        δp p / 2 * coincR (vdir (rowOf r))) r‖ ^ 2 =
        (δp p / 2) ^ 2 * (if Tinv (rowOf r) = Tinv 1 then 1 else 0) := by
      intro r
      change ‖δp p / 2 * coincR (vdir (rowOf r))‖ ^ 2 = _
      rw [coincR_vdir h5 (hrow r).1 (hrow r).2, Real.norm_eq_abs, sq_abs]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun r _ => e r, ← Finset.mul_sum, Finset.sum_boole]
  have hFsq := norm_sq_paperMap_wc h5 c hc rowOf hrow
  have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast h5
  have hkR : (p : ℝ) * k ≤ 6 * Fintype.card ρ := by
    have h1 : (k : ℝ) ≤ 1 := by exact_mod_cast hk1
    have h2 : (p : ℝ) + 6 * k ≤ 6 * Fintype.card ρ + 5 := by exact_mod_cast hk
    have h0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with h | h
    · rw [h]; simp
    · rw [h] at h2 ⊢; push_cast at h2 ⊢; linarith
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero, mul_pow, mul_pow,
    Real.sq_sqrt (by linarith), hlinsq, hFsq]
  have hδ : 0 ≤ δp p ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right hkR hδ]

end rows

open Matrix in
/-- **The conditional theorem at `h₀`, with Theorem 1 proved.** As
`exists_fiducial_blocks_gen`, with `h = h₀`: the displacement bound and the linear hypothesis are
now theorems (`sqrt_mul_norm_h0`, `hlin_h0` with `ℓ = 1.225`). What remains assumed is the
curvature bound, `N₀ ≤ ν'`, `R ≤ r⁴` and Theorem 3's tests, all at `y = w_c + h₀`. -/
theorem exists_fiducial_h0 {ι κ μ γ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] [Fintype γ] [DecidableEq γ]
    (b' s r ν' H t q0 : ℝ) (hs2 : s ^ 2 ≤ 36 * b') (hr : 0 ≤ r) (hrs : r < s)
    (hν : 0 ≤ ν') (ht : 0 ≤ t) (hHt : H * t < s - r) (hq0 : 0 < q0)
    (hq0p : q0 ≤ √(p : ℝ)) (htq : t + 1 / 3 < q0)
    (hsmall : (49 / 40 + ν') * (1637 / 1000) ≤ q0 * ((s - r) * t - H * t ^ 2 / 2))
    (hp4900 : 4900 ≤ p) (hp4 : p % 4 = 3) (c : ZMod p) (hc : c ≠ 0) (rowOf : ι ⊕ μ → ZMod p)
    (hrow : ∀ r, rowOf r ≠ 0 ∧ rowOf r ≠ -1) (hcard : 6 * Fintype.card (ι ⊕ μ) ≤ p + 5)
    (hcover : ∀ s : ZMod p, s ≠ 0 → s ≠ -1 → ∃ r, Relation.ReflTransGen RowStep s (rowOf r))
    (hHess : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (HIdx p)) (t / √(p : ℝ)),
      ‖fderiv ℝ (fderiv ℝ (fun x => paperMap rowOf (wc c + Φp c (h0 c) + Φp c x))) x‖ ≤
        H * √(p : ℝ))
    (hN : √(p : ℝ) * ‖paperMap rowOf (wc c + Φp c (h0 c)) - paperMap rowOf (wc c) -
      Corollary.toE (Jp c rowOf) (h0 c)‖ ≤ ν' * ‖paperMap rowOf (wc c)‖)
    (U₀ : Matrix ι κ ℝ) (C₀ : Matrix κ κ ℝ) (Q : Matrix ι γ ℝ) (a b : ℝ)
    (hab : b' < a) (hb : b ≠ 0) (hC₀ : C₀ᵀ = C₀)
    (hL : ((Gcount rowOf).toBlocks₁₁ - U₀ * C₀ * U₀ᵀ - a • 1).PosSemidef)
    (hD : ((Gcount rowOf).toBlocks₂₂ - b' • 1).PosDef)
    (hS : (Transfer.Smat ((Gcount rowOf).toBlocks₁₁ - U₀ * C₀ * U₀ᵀ) Q a b').PosDef)
    (hH : (Transfer.Hmat ((Gcount rowOf).toBlocks₁₁ - U₀ * C₀ * U₀ᵀ) Q
      (fromCols U₀ (b • (Gcount rowOf).toBlocks₁₂)) a b').PosDef)
    (hHK : ((Transfer.Hmat ((Gcount rowOf).toBlocks₁₁ - U₀ * C₀ * U₀ᵀ) Q
      (fromCols U₀ (b • (Gcount rowOf).toBlocks₁₂)) a b')⁻¹ +
      fromBlocks C₀ 0 0 (-(b ^ 2)⁻¹ • ((Gcount rowOf).toBlocks₂₂ - b' • 1)⁻¹)).PosDef)
    (hR : let Δ := Mof (fderiv ℝ (fun x => paperMap rowOf (wc c + Φp c (h0 c) + Φp c x)) 0) -
        Jp c rowOf
      ∑ u, ∑ v, (∑ j, Δ u j * Δ v j) ^ 2 ≤ r ^ 4) :
    ∃ z : ZMod p → ℂ, ∑ i, Complex.normSq (z i) = 1 ∧
      ∀ s : ZMod p, s ≠ 0 → s ≠ -1 → lineTest s z = 3 / ((p : ℂ) + 2) :=
  exists_fiducial_blocks_gen b' s r (49 / 40) ν' H t q0 hs2 hr hrs (by norm_num) hν ht hHt hq0
    hq0p htq hsmall hp4900 hp4 c hc rowOf hrow hcard hcover (h0 c)
    (sqrt_mul_norm_h0 (by omega) hp4 c hc) hHess
    (hlin_h0 (by omega) hp4 c hc rowOf hrow hcover hcard) hN U₀ C₀ Q a b hab hb hC₀ hL hD hS hH
    hHK hR

/-- Constants for `exists_fiducial_h0` with the paper's curvature `H = 95`: `t = .021`,
`q₀ = 125` (so `p ≥ 15625`), `s = 2.4`, `r = .4`, `ν = .38`. -/
lemma constants_h0_paper :
    (95 : ℝ) * (21 / 1000) < 12 / 5 - 2 / 5 ∧
      ((49 : ℝ) / 40 + 38 / 100) * (1637 / 1000) ≤
        125 * ((12 / 5 - 2 / 5) * (21 / 1000) - 95 * (21 / 1000) ^ 2 / 2) ∧
      (21 : ℝ) / 1000 + 1 / 3 < 125 := by
  norm_num

/-- Constants for `exists_fiducial_h0` with the transfer note's curvature `H = 69.4`:
`t = .0287`, `q₀ = 92` (so `p ≥ 8464`). -/
lemma constants_h0_T13 :
    (694 / 10 : ℝ) * (287 / 10000) < 12 / 5 - 2 / 5 ∧
      ((49 : ℝ) / 40 + 38 / 100) * (1637 / 1000) ≤
        92 * ((12 / 5 - 2 / 5) * (287 / 10000) - 694 / 10 * (287 / 10000) ^ 2 / 2) ∧
      (287 : ℝ) / 10000 + 1 / 3 < 92 := by
  norm_num

end CliffordOrbit
