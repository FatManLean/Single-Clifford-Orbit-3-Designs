import CliffordOrbit.HessSplit

/-!
# The curvature bound, stage 4: Gram entries between different rows

For two level-set kernels with the same `u` (`u² = 1`),
`∑_{t,t'} K₁(t,t') conj K₂(t,t') = p⁻¹ ∑_{y ∈ V} e(−u κ₁(x) (B₁x − B₂x'))` over the cone
`V = {(x, x') : κ₁x = κ₂x' ≠ 0, ΔA = u ΔB}` (`gram_level`). By the cone identity its real part is
`(p Z − N)/(p(p − 1))`, where `N = #V ≤ 3p²` by the line-level count and `Z` counts the points of
`V` with `ΔB = 0` (`re_gram_level`). So `|Re Γ| ≤ 3p/(p − 1)` as soon as `Z ≤ 3p`
(`abs_re_gram_le`).
-/

open Finset ComplexConjugate

namespace CliffordOrbit

open Classical

variable {p : ℕ} [hp : Fact p.Prime]

/-- **The cone identity** for any type with a scaling action. -/
theorem cone_sum' (hp4 : p % 4 = 3) {E : Type*} [MulAction (ZMod p) E] (V : Finset E)
    (hV : ∀ l : ZMod p, l ≠ 0 → ∀ x ∈ V, l • x ∈ V) (φ : E → ZMod p)
    (hφ : ∀ (l : ZMod p) x, φ (l • x) = l ^ 4 * φ x) :
    ((p : ℝ) - 1) * (∑ x ∈ V, psi (φ x)).re =
      p * (V.filter fun x => φ x = 0).card - V.card := by
  have hperm : ∀ l : {l : ZMod p // l ≠ 0},
      ∑ x ∈ V, psi (φ x) = ∑ x ∈ V, psi (l.1 ^ 4 * φ x) := by
    intro l
    have hinj : ∀ x ∈ V, ∀ y ∈ V, l.1 • x = l.1 • y → x = y := fun x _ y _ hxy => by
      have := congrArg (fun z => l.1⁻¹ • z) hxy
      simpa [smul_smul, inv_mul_cancel₀ l.2] using this
    have himg : V.image (fun x => l.1 • x) = V := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        exact hV l.1 l.2 x hx
      · rw [Finset.card_image_of_injOn (fun x hx y hy hxy => hinj x hx y hy hxy)]
    conv_lhs => rw [← himg]
    rw [Finset.sum_image (fun x hx y hy hxy => hinj x hx y hy hxy)]
    exact Finset.sum_congr rfl fun x _ => by rw [hφ]
  have hcard : (Finset.univ : Finset {l : ZMod p // l ≠ 0}).card = p - 1 := by
    rw [Finset.card_univ, Fintype.card_subtype_compl, ZMod.card, Fintype.card_unique]
  have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp.out.one_le, Nat.cast_one]
  have key : ((p : ℝ) - 1) * (∑ x ∈ V, psi (φ x)).re =
      ∑ x ∈ V, (∑ l : {l : ZMod p // l ≠ 0}, psi (φ x * l.1 ^ 4)).re := by
    calc ((p : ℝ) - 1) * (∑ x ∈ V, psi (φ x)).re
        = ∑ l : {l : ZMod p // l ≠ 0}, (∑ x ∈ V, psi (φ x)).re := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul, hp1]
      _ = ∑ l : {l : ZMod p // l ≠ 0}, (∑ x ∈ V, psi (l.1 ^ 4 * φ x)).re :=
          Finset.sum_congr rfl fun l _ => by rw [hperm l]
      _ = ∑ x ∈ V, (∑ l : {l : ZMod p // l ≠ 0}, psi (φ x * l.1 ^ 4)).re := by
          simp_rw [Complex.re_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun l _ => by rw [mul_comm]
  rw [key]
  simp_rw [re_sum_fourth hp4]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- The level-set kernel of `frob_level`. -/
noncomputable def lkern (κf A B : ZMod p × ZMod p → ZMod p) (u t t' : ZMod p) : ℂ :=
  (p : ℂ)⁻¹ * ∑ x : ZMod p × ZMod p,
    if κf x ≠ 0 ∧ κf x + t + u * t' = 0 then psi (t * A x + t' * B x) else 0

/-- The cone of a pair of level-set kernels. -/
def gcond (κ1 A1 B1 κ2 A2 B2 : ZMod p × ZMod p → ZMod p) (u : ZMod p)
    (y : (ZMod p × ZMod p) × (ZMod p × ZMod p)) : Prop :=
  κ1 y.1 ≠ 0 ∧ κ1 y.1 = κ2 y.2 ∧ (A1 y.1 - A2 y.2) - u * (B1 y.1 - B2 y.2) = 0

lemma inner_tt (κ1 A1 B1 κ2 A2 B2 : ZMod p × ZMod p → ZMod p) (u : ZMod p) (hu : u * u = 1)
    (x x' : ZMod p × ZMod p) :
    ∑ t : ZMod p, ∑ t' : ZMod p,
      (if κ1 x ≠ 0 ∧ κ1 x + t + u * t' = 0 then psi (t * A1 x + t' * B1 x) else 0) *
        conj (if κ2 x' ≠ 0 ∧ κ2 x' + t + u * t' = 0 then psi (t * A2 x' + t' * B2 x') else 0) =
      if gcond κ1 A1 B1 κ2 A2 B2 u (x, x') then
        (p : ℂ) * psi (-u * κ1 x * (B1 x - B2 x')) else 0 := by
  have hsingle : ∀ t : ZMod p, ∑ t' : ZMod p,
      (if κ1 x ≠ 0 ∧ κ1 x + t + u * t' = 0 then psi (t * A1 x + t' * B1 x) else 0) *
        conj (if κ2 x' ≠ 0 ∧ κ2 x' + t + u * t' = 0 then psi (t * A2 x' + t' * B2 x') else 0) =
      if κ1 x ≠ 0 ∧ κ1 x = κ2 x' then
        psi (t * ((A1 x - A2 x') - u * (B1 x - B2 x')) + -u * κ1 x * (B1 x - B2 x')) else 0 := by
    intro t
    have e1 : κ1 x + t + u * (-u * (κ1 x + t)) = 0 := by linear_combination (-(κ1 x + t)) * hu
    have e2 : κ2 x' + t + u * (-u * (κ1 x + t)) = κ2 x' - κ1 x := by
      linear_combination (-(κ1 x + t)) * hu
    rw [Finset.sum_eq_single (-u * (κ1 x + t)) (fun t' _ ht' => by
      rw [if_neg, zero_mul]
      rintro ⟨_, h⟩
      apply ht'
      linear_combination u * h - t' * hu) (by simp)]
    by_cases h1 : κ1 x ≠ 0
    · by_cases h2 : κ1 x = κ2 x'
      · have h2' : κ2 x' ≠ 0 := h2 ▸ h1
        have e3 : κ2 x' + t + u * (-u * (κ1 x + t)) = 0 := by rw [e2, h2, sub_self]
        rw [if_pos ⟨h1, e1⟩, if_pos ⟨h2', e3⟩, if_pos ⟨h1, h2⟩, conj_psi, ← psi_add]
        congr 1
        ring
      · have e3 : ¬(κ2 x' ≠ 0 ∧ κ2 x' + t + u * (-u * (κ1 x + t)) = 0) := by
          rintro ⟨_, h⟩
          rw [e2] at h
          exact h2 (sub_eq_zero.mp h).symm
        rw [if_neg e3, map_zero, mul_zero, if_neg (fun h => h2 h.2)]
    · rw [if_neg (fun h => h1 h.1), zero_mul, if_neg (fun h => h1 h.1)]
  simp_rw [hsingle]
  dsimp only [gcond]
  by_cases h : κ1 x ≠ 0 ∧ κ1 x = κ2 x'
  · simp only [if_pos h]
    have : ∑ t : ZMod p, psi (t * ((A1 x - A2 x') - u * (B1 x - B2 x')) +
        -u * κ1 x * (B1 x - B2 x')) = psi (-u * κ1 x * (B1 x - B2 x')) *
        ∑ t : ZMod p, psi (t * ((A1 x - A2 x') - u * (B1 x - B2 x'))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by rw [psi_add, mul_comm]
    rw [this, sum_psi_mul]
    by_cases h3 : (A1 x - A2 x') - u * (B1 x - B2 x') = 0
    · rw [if_pos h3, if_pos ⟨h.1, h.2, h3⟩, mul_comm]
    · rw [if_neg h3, if_neg (fun h' => h3 h'.2.2), mul_zero]
  · simp only [if_neg h, Finset.sum_const_zero]
    rw [if_neg (fun h' => h ⟨h'.1, h'.2.1⟩)]

/-- **A Gram entry of two level-set kernels** is an exponential sum over a cone. -/
theorem gram_level (κ1 A1 B1 κ2 A2 B2 : ZMod p × ZMod p → ZMod p) (u : ZMod p)
    (hu : u * u = 1) :
    ∑ t : ZMod p, ∑ t' : ZMod p, lkern κ1 A1 B1 u t t' * conj (lkern κ2 A2 B2 u t t') =
      (p : ℂ)⁻¹ * ∑ y ∈ (univ : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p))).filter
        (gcond κ1 A1 B1 κ2 A2 B2 u), psi (-u * κ1 y.1 * (B1 y.1 - B2 y.2)) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  unfold lkern
  have e : ∀ t t' : ZMod p, (p : ℂ)⁻¹ * (∑ x : ZMod p × ZMod p,
      if κ1 x ≠ 0 ∧ κ1 x + t + u * t' = 0 then psi (t * A1 x + t' * B1 x) else 0) *
      conj ((p : ℂ)⁻¹ * ∑ x' : ZMod p × ZMod p,
      if κ2 x' ≠ 0 ∧ κ2 x' + t + u * t' = 0 then psi (t * A2 x' + t' * B2 x') else 0) =
      (p : ℂ)⁻¹ ^ 2 * ∑ x : ZMod p × ZMod p, ∑ x' : ZMod p × ZMod p,
        (if κ1 x ≠ 0 ∧ κ1 x + t + u * t' = 0 then psi (t * A1 x + t' * B1 x) else 0) *
        conj (if κ2 x' ≠ 0 ∧ κ2 x' + t + u * t' = 0 then psi (t * A2 x' + t' * B2 x') else 0) := by
    intro t t'
    rw [map_mul, map_inv₀, Complex.conj_natCast, map_sum, mul_mul_mul_comm, Finset.sum_mul_sum,
      sq]
  have e' : ∑ t : ZMod p, ∑ t' : ZMod p, (p : ℂ)⁻¹ * (∑ x : ZMod p × ZMod p,
      if κ1 x ≠ 0 ∧ κ1 x + t + u * t' = 0 then psi (t * A1 x + t' * B1 x) else 0) *
      conj ((p : ℂ)⁻¹ * ∑ x' : ZMod p × ZMod p,
      if κ2 x' ≠ 0 ∧ κ2 x' + t + u * t' = 0 then psi (t * A2 x' + t' * B2 x') else 0) =
      (p : ℂ)⁻¹ ^ 2 * ∑ t : ZMod p, ∑ t' : ZMod p, ∑ x : ZMod p × ZMod p, ∑ x' : ZMod p × ZMod p,
        (if κ1 x ≠ 0 ∧ κ1 x + t + u * t' = 0 then psi (t * A1 x + t' * B1 x) else 0) *
        conj (if κ2 x' ≠ 0 ∧ κ2 x' + t + u * t' = 0 then psi (t * A2 x' + t' * B2 x') else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t' _ => e t t'
  rw [e']
  have swap : ∑ t : ZMod p, ∑ t' : ZMod p, ∑ x : ZMod p × ZMod p, ∑ x' : ZMod p × ZMod p,
      (if κ1 x ≠ 0 ∧ κ1 x + t + u * t' = 0 then psi (t * A1 x + t' * B1 x) else 0) *
        conj (if κ2 x' ≠ 0 ∧ κ2 x' + t + u * t' = 0 then psi (t * A2 x' + t' * B2 x') else 0) =
      ∑ x : ZMod p × ZMod p, ∑ x' : ZMod p × ZMod p, ∑ t : ZMod p, ∑ t' : ZMod p,
      (if κ1 x ≠ 0 ∧ κ1 x + t + u * t' = 0 then psi (t * A1 x + t' * B1 x) else 0) *
        conj (if κ2 x' ≠ 0 ∧ κ2 x' + t + u * t' = 0 then psi (t * A2 x' + t' * B2 x') else 0) := by
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun t' _ => Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun t' _ => Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
  rw [swap]
  simp_rw [inner_tt κ1 A1 B1 κ2 A2 B2 u hu]
  rw [Finset.sum_filter, ← Fintype.sum_prod_type' (fun x x' =>
    if gcond κ1 A1 B1 κ2 A2 B2 u (x, x') then (p : ℂ) * psi (-u * κ1 x * (B1 x - B2 x')) else 0)]
  have e2 : ∑ y : (ZMod p × ZMod p) × (ZMod p × ZMod p),
      (if gcond κ1 A1 B1 κ2 A2 B2 u (y.1, y.2) then
        (p : ℂ) * psi (-u * κ1 y.1 * (B1 y.1 - B2 y.2)) else 0) =
      (p : ℂ) * ∑ y : (ZMod p × ZMod p) × (ZMod p × ZMod p),
        if gcond κ1 A1 B1 κ2 A2 B2 u y then psi (-u * κ1 y.1 * (B1 y.1 - B2 y.2)) else 0 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [mul_ite, mul_zero]
  rw [e2]
  field_simp

/-- **The off-diagonal Gram bound.** If the cone has at most `3p` points with `ΔB = 0`, the real
part of the Gram entry is at most `3p/(p − 1)` in absolute value. -/
theorem abs_re_gram_le (hp4 : p % 4 = 3) (κ1 A1 B1 κ2 A2 B2 : ZMod p × ZMod p → ZMod p)
    (u : ZMod p) (hu : u * u = 1)
    (hκ1 : ∀ (l : ZMod p) x, κ1 (l • x) = l ^ 3 * κ1 x)
    (hκ2 : ∀ (l : ZMod p) x, κ2 (l • x) = l ^ 3 * κ2 x)
    (hA1 : ∀ (l : ZMod p) x, A1 (l • x) = l * A1 x) (hA2 : ∀ (l : ZMod p) x, A2 (l • x) = l * A2 x)
    (hB1 : ∀ (l : ZMod p) x, B1 (l • x) = l * B1 x) (hB2 : ∀ (l : ZMod p) x, B2 (l • x) = l * B2 x)
    (hN : ∀ lam : ZMod p, lam ≠ 0 → ∀ μ,
      (((univ : Finset (ZMod p × ZMod p)).filter fun x => κ2 x = lam).filter
        fun x => A2 x - u * B2 x = μ).card ≤ 3)
    (hZ : (((univ : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p))).filter
        (gcond κ1 A1 B1 κ2 A2 B2 u)).filter fun y => B1 y.1 - B2 y.2 = 0).card ≤ 3 * p) :
    |(∑ t : ZMod p, ∑ t' : ZMod p, lkern κ1 A1 B1 u t t' * conj (lkern κ2 A2 B2 u t t')).re| ≤
      3 * p / ((p : ℝ) - 1) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hpm : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hu0 : u ≠ 0 := fun h => by rw [h, zero_mul] at hu; exact zero_ne_one hu
  set V := (univ : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p))).filter
    (gcond κ1 A1 B1 κ2 A2 B2 u) with hVdef
  set φ : (ZMod p × ZMod p) × (ZMod p × ZMod p) → ZMod p :=
    fun y => -u * κ1 y.1 * (B1 y.1 - B2 y.2) with hφdef
  rw [gram_level κ1 A1 B1 κ2 A2 B2 u hu]
  have hcone := cone_sum' hp4 V (fun l hl y hy => by
      simp only [hVdef, mem_filter, mem_univ, true_and, gcond] at hy ⊢
      obtain ⟨h1, h2, h3⟩ := hy
      refine ⟨by rw [Prod.smul_fst, hκ1]; exact mul_ne_zero (pow_ne_zero _ hl) h1, ?_, ?_⟩
      · rw [Prod.smul_fst, Prod.smul_snd, hκ1, hκ2, h2]
      · rw [Prod.smul_fst, Prod.smul_snd, hA1, hA2, hB1, hB2]
        linear_combination l * h3) φ (fun l y => by
      simp only [hφdef, Prod.smul_fst, Prod.smul_snd, hκ1, hB1, hB2]
      ring)
  -- the zeros of `φ` on `V` are the points with `ΔB = 0`
  have hZφ : (V.filter fun y => φ y = 0) = V.filter fun y => B1 y.1 - B2 y.2 = 0 := by
    ext y
    simp only [mem_filter, hVdef, mem_univ, true_and, hφdef, gcond]
    constructor
    · rintro ⟨hy, h⟩
      refine ⟨hy, ?_⟩
      rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact absurd (neg_eq_zero.mp h) hu0
        · exact absurd h hy.1
      · exact h
    · rintro ⟨hy, h⟩
      exact ⟨hy, by rw [h, mul_zero]⟩
  rw [hZφ] at hcone
  -- `#V ≤ 3p²`
  have hNV : (V.card : ℝ) ≤ 3 * (p : ℝ) ^ 2 := by
    have hcard : V.card = ∑ x : ZMod p × ZMod p,
        ((univ : Finset (ZMod p × ZMod p)).filter fun x' =>
          gcond κ1 A1 B1 κ2 A2 B2 u (x, x')).card := by
      rw [hVdef, Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.card_filter]
    have hle : ∀ x : ZMod p × ZMod p, ((univ : Finset (ZMod p × ZMod p)).filter fun x' =>
        gcond κ1 A1 B1 κ2 A2 B2 u (x, x')).card ≤ 3 := by
      intro x
      by_cases hx : κ1 x = 0
      · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun x' _ h => h.1 hx)]
        norm_num
      · refine le_trans (card_le_card fun x' hx' => ?_) (hN (κ1 x) hx (A1 x - u * B1 x))
        simp only [mem_filter, mem_univ, true_and, gcond] at hx' ⊢
        exact ⟨hx'.2.1.symm, by linear_combination -hx'.2.2⟩
    have : V.card ≤ 3 * p ^ 2 := by
      rw [hcard]
      calc ∑ x : ZMod p × ZMod p, _ ≤ ∑ _x : ZMod p × ZMod p, 3 := Finset.sum_le_sum fun x _ => hle x
        _ = 3 * p ^ 2 := by simp [Finset.card_univ, ZMod.card]; ring
    exact_mod_cast this
  have hZR : ((V.filter fun y => B1 y.1 - B2 y.2 = 0).card : ℝ) ≤ 3 * p := by exact_mod_cast hZ
  have hre : ((p : ℂ)⁻¹ * ∑ y ∈ V, psi (φ y)).re = (p : ℝ)⁻¹ * (∑ y ∈ V, psi (φ y)).re := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  rw [hre]
  have hS : (∑ y ∈ V, psi (φ y)).re = ((p : ℝ) * (V.filter fun y => B1 y.1 - B2 y.2 = 0).card -
      V.card) / ((p : ℝ) - 1) := by
    rw [eq_div_iff hpm.ne', mul_comm]
    exact hcone
  rw [hS, abs_mul, abs_of_pos (inv_pos.mpr (by linarith)), abs_div, abs_of_pos hpm]
  have hpos : (0 : ℝ) ≤ (V.filter fun y => B1 y.1 - B2 y.2 = 0).card := Nat.cast_nonneg _
  have hpos' : (0 : ℝ) ≤ V.card := Nat.cast_nonneg _
  have habs : |(p : ℝ) * (V.filter fun y => B1 y.1 - B2 y.2 = 0).card - V.card| ≤
      3 * (p : ℝ) ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith
  rw [show (3 : ℝ) * p / ((p : ℝ) - 1) = (p : ℝ)⁻¹ * (3 * (p : ℝ) ^ 2 / ((p : ℝ) - 1)) by
    field_simp]
  gcongr

/-! ### Counting the points with `ΔA = ΔB = 0` -/

/-- The entries of `M = M₂⁻¹ M₁`, where `M₁ = [[α₁, β₁], [α₂, β₂]]`, `M₂` likewise primed. -/
noncomputable def m11f (α1 β1 α2 β2 α1' β1' α2' β2' : ZMod p) : ZMod p :=
  (β2' * α1 - β1' * α2) / (α1' * β2' - α2' * β1')
noncomputable def m12f (α1 β1 α2 β2 α1' β1' α2' β2' : ZMod p) : ZMod p :=
  (β2' * β1 - β1' * β2) / (α1' * β2' - α2' * β1')
noncomputable def m21f (α1 β1 α2 β2 α1' β1' α2' β2' : ZMod p) : ZMod p :=
  (α1' * α2 - α2' * α1) / (α1' * β2' - α2' * β1')
noncomputable def m22f (α1 β1 α2 β2 α1' β1' α2' β2' : ZMod p) : ZMod p :=
  (α1' * β2 - α2' * β1) / (α1' * β2' - α2' * β1')

/-- The coefficient of `q³` in `K₁ a(36q² − a²) − K₂ a'(36q'² − a'²)`, `(a', q') = M(a, q)`. -/
def C3f (K2 m11 m12 m21 m22 : ZMod p) : ZMod p := -K2 * m12 * (36 * m22 ^ 2 - m12 ^ 2)

/-- The coefficient of `a q²`. -/
def C2f (K1 K2 m11 m12 m21 m22 : ZMod p) : ZMod p :=
  36 * K1 - K2 * (m11 * (36 * m22 ^ 2 - m12 ^ 2) + m12 * (72 * m21 * m22 - 2 * m11 * m12))

/-- The coefficient of `a² q`. -/
def C1f (K2 m11 m12 m21 m22 : ZMod p) : ZMod p :=
  -K2 * (m11 * (72 * m21 * m22 - 2 * m11 * m12) + m12 * (36 * m21 ^ 2 - m11 ^ 2))

/-- The coefficient of `a³`. -/
def C0f (K1 K2 m11 m12 m21 m22 : ZMod p) : ZMod p := -K1 - K2 * m11 * (36 * m21 ^ 2 - m11 ^ 2)

lemma cubic_expand (K1 K2 m11 m12 m21 m22 a q : ZMod p) :
    K1 * a * (36 * q ^ 2 - a ^ 2) -
      K2 * (m11 * a + m12 * q) * (36 * (m21 * a + m22 * q) ^ 2 - (m11 * a + m12 * q) ^ 2) =
    C3f K2 m11 m12 m21 m22 * q ^ 3 + C2f K1 K2 m11 m12 m21 m22 * a * q ^ 2 +
      C1f K2 m11 m12 m21 m22 * a ^ 2 * q + C0f K1 K2 m11 m12 m21 m22 * a ^ 3 := by
  unfold C3f C2f C1f C0f; ring

/-- **A binary cubic form** with a nonzero `q³` or `a q²` coefficient has at most `3p` zeros
with `a ≠ 0`. -/
theorem card_cubic_zero (C3 C2 C1 C0 : ZMod p) (hC : C3 ≠ 0 ∨ C2 ≠ 0) :
    ((univ : Finset (ZMod p × ZMod p)).filter fun x => x.1 ≠ 0 ∧
      C3 * x.2 ^ 3 + C2 * x.1 * x.2 ^ 2 + C1 * x.1 ^ 2 * x.2 + C0 * x.1 ^ 3 = 0).card ≤ 3 * p := by
  open Polynomial in
  have hrow : ∀ a : ZMod p, ((univ : Finset (ZMod p)).filter fun q => a ≠ 0 ∧
      C3 * q ^ 3 + C2 * a * q ^ 2 + C1 * a ^ 2 * q + C0 * a ^ 3 = 0).card ≤ 3 := by
    intro a
    by_cases ha : a = 0
    · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun q _ h => h.1 ha)]
      norm_num
    set P : (ZMod p)[X] := C C3 * X ^ 3 + C (C2 * a) * X ^ 2 + C (C1 * a ^ 2) * X ^ 1 +
      C (C0 * a ^ 3) * X ^ 0 with hP
    have hP0 : P ≠ 0 := by
      intro h
      rcases hC with h3 | h2
      · have := congrArg (fun P => Polynomial.coeff P 3) h
        simp only [hP, coeff_add, coeff_C_mul_X_pow, coeff_zero] at this
        norm_num at this
        exact h3 this
      · have := congrArg (fun P => Polynomial.coeff P 2) h
        simp only [hP, coeff_add, coeff_C_mul_X_pow, coeff_zero] at this
        norm_num at this
        rcases this with h | h
        · exact h2 h
        · exact ha h
    have hdeg : P.natDegree ≤ 3 := by rw [hP]; compute_degree
    refine le_trans (card_le_card fun q hq => ?_) (card_roots_le_of P hP0 hdeg)
    simp only [mem_filter, mem_univ, true_and] at hq ⊢
    simp only [hP, eval_add, eval_mul, eval_C, eval_pow, eval_X, pow_one, pow_zero, mul_one]
    rw [← hq.2]
  calc _ = ∑ a : ZMod p, ((univ : Finset (ZMod p)).filter fun q => a ≠ 0 ∧
        C3 * q ^ 3 + C2 * a * q ^ 2 + C1 * a ^ 2 * q + C0 * a ^ 3 = 0).card := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun a _ => (Finset.card_filter _ _).symm
    _ ≤ ∑ _a : ZMod p, 3 := Finset.sum_le_sum fun a _ => hrow a
    _ = 3 * p := by simp [Finset.card_univ, ZMod.card, mul_comm]

/-- **`Z ≤ 3p`** for two kernels whose forms are given by coefficient matrices. -/
theorem card_Z_le (K1 K2 α1 β1 α2 β2 α1' β1' α2' β2' u : ZMod p)
    (κ1 κ2 A1 B1 A2 B2 : ZMod p × ZMod p → ZMod p)
    (hκ1 : ∀ x, κ1 x = K1 * x.1 * (36 * x.2 ^ 2 - x.1 ^ 2))
    (hκ2 : ∀ x, κ2 x = K2 * x.1 * (36 * x.2 ^ 2 - x.1 ^ 2))
    (hA1 : ∀ x, A1 x = α1 * x.1 + β1 * x.2) (hB1 : ∀ x, B1 x = α2 * x.1 + β2 * x.2)
    (hA2 : ∀ x, A2 x = α1' * x.1 + β1' * x.2) (hB2 : ∀ x, B2 x = α2' * x.1 + β2' * x.2)
    (hD : α1' * β2' - α2' * β1' ≠ 0)
    (hC : C3f K2 (m11f α1 β1 α2 β2 α1' β1' α2' β2') (m12f α1 β1 α2 β2 α1' β1' α2' β2')
        (m21f α1 β1 α2 β2 α1' β1' α2' β2') (m22f α1 β1 α2 β2 α1' β1' α2' β2') ≠ 0 ∨
      C2f K1 K2 (m11f α1 β1 α2 β2 α1' β1' α2' β2') (m12f α1 β1 α2 β2 α1' β1' α2' β2')
        (m21f α1 β1 α2 β2 α1' β1' α2' β2') (m22f α1 β1 α2 β2 α1' β1' α2' β2') ≠ 0) :
    (((univ : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p))).filter
        (gcond κ1 A1 B1 κ2 A2 B2 u)).filter fun y => B1 y.1 - B2 y.2 = 0).card ≤ 3 * p := by
  set m11 := m11f α1 β1 α2 β2 α1' β1' α2' β2'
  set m12 := m12f α1 β1 α2 β2 α1' β1' α2' β2'
  set m21 := m21f α1 β1 α2 β2 α1' β1' α2' β2'
  set m22 := m22f α1 β1 α2 β2 α1' β1' α2' β2'
  refine le_trans (card_le_card_of_injOn (fun y => y.1) (fun y hy => ?_) (fun y hy z hz hyz => ?_))
    (card_cubic_zero _ _ (C1f K2 m11 m12 m21 m22) (C0f K1 K2 m11 m12 m21 m22) hC)
  · simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq, gcond] at hy ⊢
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hy
    have hA : A1 y.1 = A2 y.2 := by linear_combination h3 + u * h4
    rw [hA1, hA2] at hA
    rw [hB1, hB2] at h4
    have ha' : y.2.1 = m11 * y.1.1 + m12 * y.1.2 := by
      simp only [m11, m12, m11f, m12f]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hD]
      linear_combination -(β2' * hA) + β1' * h4
    have hq' : y.2.2 = m21 * y.1.1 + m22 * y.1.2 := by
      simp only [m21, m22, m21f, m22f]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hD]
      linear_combination α2' * hA - α1' * h4
    refine ⟨fun h => h1 (by rw [hκ1, h]; ring), ?_⟩
    rw [hκ1, hκ2, ha', hq'] at h2
    rw [← cubic_expand]
    linear_combination h2
  · simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq, gcond] at hy hz
    have hsolve : ∀ w : (ZMod p × ZMod p) × (ZMod p × ZMod p),
        (A1 w.1 - A2 w.2) - u * (B1 w.1 - B2 w.2) = 0 → B1 w.1 - B2 w.2 = 0 →
        w.2 = (m11 * w.1.1 + m12 * w.1.2, m21 * w.1.1 + m22 * w.1.2) := by
      intro w h3 h4
      have hA : A1 w.1 = A2 w.2 := by linear_combination h3 + u * h4
      rw [hA1, hA2] at hA
      rw [hB1, hB2] at h4
      ext
      · simp only [m11, m12, m11f, m12f]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hD]
        linear_combination -(β2' * hA) + β1' * h4
      · simp only [m21, m22, m21f, m22f]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hD]
        linear_combination α2' * hA - α1' * h4
    have e1 := hsolve y hy.1.2.2 hy.2
    have e2 := hsolve z hz.1.2.2 hz.2
    have h : y.1 = z.1 := hyz
    exact Prod.ext h (by rw [e1, e2, h])

/-! ### The fifteen kernel types -/

lemma C3f_div (K2 N11 N12 N21 N22 D : ZMod p) (hD : D ≠ 0) :
    C3f K2 (N11 / D) (N12 / D) (N21 / D) (N22 / D) = (-K2 * N12 * (36 * N22 ^ 2 - N12 ^ 2)) / D ^ 3 := by
  unfold C3f; field_simp

lemma C2f_div (K1 K2 N11 N12 N21 N22 D : ZMod p) (hD : D ≠ 0) :
    C2f K1 K2 (N11 / D) (N12 / D) (N21 / D) (N22 / D) =
      (36 * K1 * D ^ 3 - K2 * (N11 * (36 * N22 ^ 2 - N12 ^ 2) +
        N12 * (72 * N21 * N22 - 2 * N11 * N12))) / D ^ 3 := by
  unfold C2f; field_simp

/-- A row parameter off the repeated and isotropic classes. -/
def regRow (t : ZMod p) : Prop :=
  t ≠ 0 ∧ t + 1 ≠ 0 ∧ t - 1 ≠ 0 ∧ t + 2 ≠ 0 ∧ 2 * t + 1 ≠ 0 ∧ t ^ 2 + t + 1 ≠ 0

/-- `t` is none of the six images of `s` under the class action. -/
def distinctCl (s t : ZMod p) : Prop :=
  s - t ≠ 0 ∧ s + t + 1 ≠ 0 ∧ s * t - 1 ≠ 0 ∧ s * t + s + t ≠ 0 ∧ s * t + s + 1 ≠ 0 ∧
    s * t + t + 1 ≠ 0

theorem Z_M_00 (h5 : 5 ≤ p) {c s t : ZMod p} (hc : c ≠ 0) (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0)
    (ht : regRow t) (hd : distinctCl s t) :
    (((univ : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p))).filter
      (gcond (fun x => kap c s x.1 x.2) (fun x => Xpos s 0 x.1 x.2) (fun x => -Ypos s 0 x.1 x.2) (fun x => kap c t x.1 x.2) (fun x => Xpos t 0 x.1 x.2) (fun x => -Ypos t 0 x.1 x.2) (-1))).filter
        fun y => (fun x => -Ypos s 0 x.1 x.2) y.1 - (fun x => -Ypos t 0 x.1 x.2) y.2 = 0).card ≤ 3 * p := by
  have h2 := two_ne (p := p) h5
  have h3 := three_ne (p := p) h5
  obtain ⟨ht0, ht1, htm, ht2, h2t, hiso⟩ := ht
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6⟩ := hd
  have hD : (-vdir t 0 / 2) * (-dd t 0) - (-vdir t 0 / 2) * (dd t 0) ≠ 0 := by
    rw [show (-vdir t 0 / 2) * (-dd t 0) - (-vdir t 0 / 2) * (dd t 0) = (2 * t + 1) by simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
    exact h2t
  refine card_Z_le (c * 3 * s * (s + 1)) (c * 3 * t * (t + 1)) (-vdir s 0 / 2) (dd s 0) (-vdir s 0 / 2) (-dd s 0) (-vdir t 0 / 2) (dd t 0) (-vdir t 0 / 2) (-dd t 0) (-1)
    _ _ _ _ _ _ (fun x => kap_eq_k c s x.1 x.2) (fun x => kap_eq_k c t x.1 x.2) (fun x => by simp only [Xpos, Ypos]; ring) (fun x => by simp only [Xpos, Ypos]; ring) (fun x => by simp only [Xpos, Ypos]; ring)
    (fun x => by simp only [Xpos, Ypos]; ring) hD (Or.inr ?_)
  unfold m11f m12f m21f m22f
  rw [C2f_div _ _ _ _ _ _ _ hD]
  refine div_ne_zero ?_ (pow_ne_zero _ hD)
  rw [show 36 * (c * 3 * s * (s + 1)) * ((-vdir t 0 / 2) * (-dd t 0) - (-vdir t 0 / 2) * (dd t 0)) ^ 3 - (c * 3 * t * (t + 1)) * (((-dd t 0) * (-vdir s 0 / 2) - (dd t 0) * (-vdir s 0 / 2)) * (36 * ((-vdir t 0 / 2) * (-dd s 0) - (-vdir t 0 / 2) * (dd s 0)) ^ 2 - ((-dd t 0) * (dd s 0) - (dd t 0) * (-dd s 0)) ^ 2) + ((-dd t 0) * (dd s 0) - (dd t 0) * (-dd s 0)) * (72 * ((-vdir t 0 / 2) * (-vdir s 0 / 2) - (-vdir t 0 / 2) * (-vdir s 0 / 2)) * ((-vdir t 0 / 2) * (-dd s 0) - (-vdir t 0 / 2) * (dd s 0)) - 2 * ((-dd t 0) * (-vdir s 0 / 2) - (dd t 0) * (-vdir s 0 / 2)) * ((-dd t 0) * (dd s 0) - (dd t 0) * (-dd s 0)))) = 2 ^ 2 * 3 ^ 3 * c * (2 * t + 1) * (s - t) * (s + t + 1) by simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)) hc) h2t) hd1) hd2)

theorem Z_M_01 (h5 : 5 ≤ p) {c s t : ZMod p} (hc : c ≠ 0) (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0)
    (ht : regRow t) (hd : distinctCl s t) :
    (((univ : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p))).filter
      (gcond (fun x => kap c s x.1 x.2) (fun x => Xpos s 0 x.1 x.2) (fun x => -Ypos s 1 x.1 x.2) (fun x => kap c t x.1 x.2) (fun x => Xpos t 0 x.1 x.2) (fun x => -Ypos t 1 x.1 x.2) (-1))).filter
        fun y => (fun x => -Ypos s 1 x.1 x.2) y.1 - (fun x => -Ypos t 1 x.1 x.2) y.2 = 0).card ≤ 3 * p := by
  have h2 := two_ne (p := p) h5
  have h3 := three_ne (p := p) h5
  obtain ⟨ht0, ht1, htm, ht2, h2t, hiso⟩ := ht
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6⟩ := hd
  have hD : (-vdir t 0 / 2) * (-dd t 1) - (-vdir t 1 / 2) * (dd t 0) ≠ 0 := by
    rw [show (-vdir t 0 / 2) * (-dd t 1) - (-vdir t 1 / 2) * (dd t 0) = (t + 1) * (t - 1) by simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
    exact (mul_ne_zero ht1 htm)
  refine card_Z_le (c * 3 * s * (s + 1)) (c * 3 * t * (t + 1)) (-vdir s 0 / 2) (dd s 0) (-vdir s 1 / 2) (-dd s 1) (-vdir t 0 / 2) (dd t 0) (-vdir t 1 / 2) (-dd t 1) (-1)
    _ _ _ _ _ _ (fun x => kap_eq_k c s x.1 x.2) (fun x => kap_eq_k c t x.1 x.2) (fun x => by simp only [Xpos, Ypos]; ring) (fun x => by simp only [Xpos, Ypos]; ring) (fun x => by simp only [Xpos, Ypos]; ring)
    (fun x => by simp only [Xpos, Ypos]; ring) hD (Or.inl ?_)
  unfold m11f m12f m21f m22f
  rw [C3f_div _ _ _ _ _ _ hD]
  refine div_ne_zero ?_ (pow_ne_zero _ hD)
  rw [show -((c * 3 * t * (t + 1))) * ((-dd t 1) * (dd s 0) - (dd t 0) * (-dd s 1)) * (36 * ((-vdir t 0 / 2) * (-dd s 1) - (-vdir t 1 / 2) * (dd s 0)) ^ 2 - ((-dd t 1) * (dd s 0) - (dd t 0) * (-dd s 1)) ^ 2) = -(2 ^ 2 * 3 ^ 4 * c * (s + 1) * t * (t + 1) * (t - 1) * (s - t) * (s * t - 1)) by simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
  exact (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)) hc) hs1) ht0) ht1) htm) hd1) hd3))

theorem Z_M_02 (h5 : 5 ≤ p) {c s t : ZMod p} (hc : c ≠ 0) (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0)
    (ht : regRow t) (hd : distinctCl s t) :
    (((univ : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p))).filter
      (gcond (fun x => kap c s x.1 x.2) (fun x => Xpos s 0 x.1 x.2) (fun x => -Ypos s 2 x.1 x.2) (fun x => kap c t x.1 x.2) (fun x => Xpos t 0 x.1 x.2) (fun x => -Ypos t 2 x.1 x.2) (-1))).filter
        fun y => (fun x => -Ypos s 2 x.1 x.2) y.1 - (fun x => -Ypos t 2 x.1 x.2) y.2 = 0).card ≤ 3 * p := by
  have h2 := two_ne (p := p) h5
  have h3 := three_ne (p := p) h5
  obtain ⟨ht0, ht1, htm, ht2, h2t, hiso⟩ := ht
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6⟩ := hd
  have hD : (-vdir t 0 / 2) * (-dd t 2) - (-vdir t 2 / 2) * (dd t 0) ≠ 0 := by
    rw [show (-vdir t 0 / 2) * (-dd t 2) - (-vdir t 2 / 2) * (dd t 0) = -(t * (t + 2)) by simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
    exact (neg_ne_zero.mpr (mul_ne_zero ht0 ht2))
  refine card_Z_le (c * 3 * s * (s + 1)) (c * 3 * t * (t + 1)) (-vdir s 0 / 2) (dd s 0) (-vdir s 2 / 2) (-dd s 2) (-vdir t 0 / 2) (dd t 0) (-vdir t 2 / 2) (-dd t 2) (-1)
    _ _ _ _ _ _ (fun x => kap_eq_k c s x.1 x.2) (fun x => kap_eq_k c t x.1 x.2) (fun x => by simp only [Xpos, Ypos]; ring) (fun x => by simp only [Xpos, Ypos]; ring) (fun x => by simp only [Xpos, Ypos]; ring)
    (fun x => by simp only [Xpos, Ypos]; ring) hD (Or.inl ?_)
  unfold m11f m12f m21f m22f
  rw [C3f_div _ _ _ _ _ _ hD]
  refine div_ne_zero ?_ (pow_ne_zero _ hD)
  rw [show -((c * 3 * t * (t + 1))) * ((-dd t 2) * (dd s 0) - (dd t 0) * (-dd s 2)) * (36 * ((-vdir t 0 / 2) * (-dd s 2) - (-vdir t 2 / 2) * (dd s 0)) ^ 2 - ((-dd t 2) * (dd s 0) - (dd t 0) * (-dd s 2)) ^ 2) = 2 ^ 2 * 3 ^ 4 * c * s * t * (t + 1) * (t + 2) * (s - t) * (s * t + s + t) by simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)) hc) hs0) ht0) ht1) ht2) hd1) hd4)

theorem Z_M_10 (h5 : 5 ≤ p) {c s t : ZMod p} (hc : c ≠ 0) (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0)
    (ht : regRow t) (hd : distinctCl s t) :
    (((univ : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p))).filter
      (gcond (fun x => kap c s x.1 x.2) (fun x => Xpos s 1 x.1 x.2) (fun x => -Ypos s 0 x.1 x.2) (fun x => kap c t x.1 x.2) (fun x => Xpos t 1 x.1 x.2) (fun x => -Ypos t 0 x.1 x.2) (-1))).filter
        fun y => (fun x => -Ypos s 0 x.1 x.2) y.1 - (fun x => -Ypos t 0 x.1 x.2) y.2 = 0).card ≤ 3 * p := by
  have h2 := two_ne (p := p) h5
  have h3 := three_ne (p := p) h5
  obtain ⟨ht0, ht1, htm, ht2, h2t, hiso⟩ := ht
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6⟩ := hd
  have hD : (-vdir t 1 / 2) * (-dd t 0) - (-vdir t 0 / 2) * (dd t 1) ≠ 0 := by
    rw [show (-vdir t 1 / 2) * (-dd t 0) - (-vdir t 0 / 2) * (dd t 1) = (t + 1) * (t - 1) by simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
    exact (mul_ne_zero ht1 htm)
  refine card_Z_le (c * 3 * s * (s + 1)) (c * 3 * t * (t + 1)) (-vdir s 1 / 2) (dd s 1) (-vdir s 0 / 2) (-dd s 0) (-vdir t 1 / 2) (dd t 1) (-vdir t 0 / 2) (-dd t 0) (-1)
    _ _ _ _ _ _ (fun x => kap_eq_k c s x.1 x.2) (fun x => kap_eq_k c t x.1 x.2) (fun x => by simp only [Xpos, Ypos]; ring) (fun x => by simp only [Xpos, Ypos]; ring) (fun x => by simp only [Xpos, Ypos]; ring)
    (fun x => by simp only [Xpos, Ypos]; ring) hD (Or.inl ?_)
  unfold m11f m12f m21f m22f
  rw [C3f_div _ _ _ _ _ _ hD]
  refine div_ne_zero ?_ (pow_ne_zero _ hD)
  rw [show -((c * 3 * t * (t + 1))) * ((-dd t 0) * (dd s 1) - (dd t 1) * (-dd s 0)) * (36 * ((-vdir t 1 / 2) * (-dd s 0) - (-vdir t 0 / 2) * (dd s 1)) ^ 2 - ((-dd t 0) * (dd s 1) - (dd t 1) * (-dd s 0)) ^ 2) = 2 ^ 2 * 3 ^ 4 * c * (s + 1) * t * (t + 1) * (t - 1) * (s - t) * (s * t - 1) by simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)) hc) hs1) ht0) ht1) htm) hd1) hd3)

theorem Z_M_11 (h5 : 5 ≤ p) {c s t : ZMod p} (hc : c ≠ 0) (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0)
    (ht : regRow t) (hd : distinctCl s t) :
    (((univ : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p))).filter
      (gcond (fun x => kap c s x.1 x.2) (fun x => Xpos s 1 x.1 x.2) (fun x => -Ypos s 1 x.1 x.2) (fun x => kap c t x.1 x.2) (fun x => Xpos t 1 x.1 x.2) (fun x => -Ypos t 1 x.1 x.2) (-1))).filter
        fun y => (fun x => -Ypos s 1 x.1 x.2) y.1 - (fun x => -Ypos t 1 x.1 x.2) y.2 = 0).card ≤ 3 * p := by
  have h2 := two_ne (p := p) h5
  have h3 := three_ne (p := p) h5
  obtain ⟨ht0, ht1, htm, ht2, h2t, hiso⟩ := ht
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6⟩ := hd
  have hD : (-vdir t 1 / 2) * (-dd t 1) - (-vdir t 1 / 2) * (dd t 1) ≠ 0 := by
    rw [show (-vdir t 1 / 2) * (-dd t 1) - (-vdir t 1 / 2) * (dd t 1) = -(t * (t + 2)) by simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
    exact (neg_ne_zero.mpr (mul_ne_zero ht0 ht2))
  refine card_Z_le (c * 3 * s * (s + 1)) (c * 3 * t * (t + 1)) (-vdir s 1 / 2) (dd s 1) (-vdir s 1 / 2) (-dd s 1) (-vdir t 1 / 2) (dd t 1) (-vdir t 1 / 2) (-dd t 1) (-1)
    _ _ _ _ _ _ (fun x => kap_eq_k c s x.1 x.2) (fun x => kap_eq_k c t x.1 x.2) (fun x => by simp only [Xpos, Ypos]; ring) (fun x => by simp only [Xpos, Ypos]; ring) (fun x => by simp only [Xpos, Ypos]; ring)
    (fun x => by simp only [Xpos, Ypos]; ring) hD (Or.inr ?_)
  unfold m11f m12f m21f m22f
  rw [C2f_div _ _ _ _ _ _ _ hD]
  refine div_ne_zero ?_ (pow_ne_zero _ hD)
  rw [show 36 * (c * 3 * s * (s + 1)) * ((-vdir t 1 / 2) * (-dd t 1) - (-vdir t 1 / 2) * (dd t 1)) ^ 3 - (c * 3 * t * (t + 1)) * (((-dd t 1) * (-vdir s 1 / 2) - (dd t 1) * (-vdir s 1 / 2)) * (36 * ((-vdir t 1 / 2) * (-dd s 1) - (-vdir t 1 / 2) * (dd s 1)) ^ 2 - ((-dd t 1) * (dd s 1) - (dd t 1) * (-dd s 1)) ^ 2) + ((-dd t 1) * (dd s 1) - (dd t 1) * (-dd s 1)) * (72 * ((-vdir t 1 / 2) * (-vdir s 1 / 2) - (-vdir t 1 / 2) * (-vdir s 1 / 2)) * ((-vdir t 1 / 2) * (-dd s 1) - (-vdir t 1 / 2) * (dd s 1)) - 2 * ((-dd t 1) * (-vdir s 1 / 2) - (dd t 1) * (-vdir s 1 / 2)) * ((-dd t 1) * (dd s 1) - (dd t 1) * (-dd s 1)))) = 2 ^ 2 * 3 ^ 3 * c * s * t ^ 3 * (t + 2) * (s - t) * (s * t + s + t) by simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)) hc) hs0) (pow_ne_zero _ ht0)) ht2) hd1) hd4)

theorem Z_M_12 (h5 : 5 ≤ p) {c s t : ZMod p} (hc : c ≠ 0) (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0)
    (ht : regRow t) (hd : distinctCl s t) :
    (((univ : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p))).filter
      (gcond (fun x => kap c s x.1 x.2) (fun x => Xpos s 1 x.1 x.2) (fun x => -Ypos s 2 x.1 x.2) (fun x => kap c t x.1 x.2) (fun x => Xpos t 1 x.1 x.2) (fun x => -Ypos t 2 x.1 x.2) (-1))).filter
        fun y => (fun x => -Ypos s 2 x.1 x.2) y.1 - (fun x => -Ypos t 2 x.1 x.2) y.2 = 0).card ≤ 3 * p := by
  have h2 := two_ne (p := p) h5
  have h3 := three_ne (p := p) h5
  obtain ⟨ht0, ht1, htm, ht2, h2t, hiso⟩ := ht
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6⟩ := hd
  have hD : (-vdir t 1 / 2) * (-dd t 2) - (-vdir t 2 / 2) * (dd t 1) ≠ 0 := by
    rw [show (-vdir t 1 / 2) * (-dd t 2) - (-vdir t 2 / 2) * (dd t 1) = (2 * t + 1) by simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
    exact h2t
  refine card_Z_le (c * 3 * s * (s + 1)) (c * 3 * t * (t + 1)) (-vdir s 1 / 2) (dd s 1) (-vdir s 2 / 2) (-dd s 2) (-vdir t 1 / 2) (dd t 1) (-vdir t 2 / 2) (-dd t 2) (-1)
    _ _ _ _ _ _ (fun x => kap_eq_k c s x.1 x.2) (fun x => kap_eq_k c t x.1 x.2) (fun x => by simp only [Xpos, Ypos]; ring) (fun x => by simp only [Xpos, Ypos]; ring) (fun x => by simp only [Xpos, Ypos]; ring)
    (fun x => by simp only [Xpos, Ypos]; ring) hD (Or.inl ?_)
  unfold m11f m12f m21f m22f
  rw [C3f_div _ _ _ _ _ _ hD]
  refine div_ne_zero ?_ (pow_ne_zero _ hD)
  rw [show -((c * 3 * t * (t + 1))) * ((-dd t 2) * (dd s 1) - (dd t 1) * (-dd s 2)) * (36 * ((-vdir t 1 / 2) * (-dd s 2) - (-vdir t 2 / 2) * (dd s 1)) ^ 2 - ((-dd t 2) * (dd s 1) - (dd t 1) * (-dd s 2)) ^ 2) = -(2 ^ 2 * 3 ^ 4 * c * t * (t + 1) * (2 * t + 1) * (s - t) * (s + t + 1)) by simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
  exact (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)) hc) ht0) ht1) h2t) hd1) hd2))

theorem Z_M_20 (h5 : 5 ≤ p) {c s t : ZMod p} (hc : c ≠ 0) (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0)
    (ht : regRow t) (hd : distinctCl s t) :
    (((univ : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p))).filter
      (gcond (fun x => kap c s x.1 x.2) (fun x => Xpos s 2 x.1 x.2) (fun x => -Ypos s 0 x.1 x.2) (fun x => kap c t x.1 x.2) (fun x => Xpos t 2 x.1 x.2) (fun x => -Ypos t 0 x.1 x.2) (-1))).filter
        fun y => (fun x => -Ypos s 0 x.1 x.2) y.1 - (fun x => -Ypos t 0 x.1 x.2) y.2 = 0).card ≤ 3 * p := by
  have h2 := two_ne (p := p) h5
  have h3 := three_ne (p := p) h5
  obtain ⟨ht0, ht1, htm, ht2, h2t, hiso⟩ := ht
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6⟩ := hd
  have hD : (-vdir t 2 / 2) * (-dd t 0) - (-vdir t 0 / 2) * (dd t 2) ≠ 0 := by
    rw [show (-vdir t 2 / 2) * (-dd t 0) - (-vdir t 0 / 2) * (dd t 2) = -(t * (t + 2)) by simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
    exact (neg_ne_zero.mpr (mul_ne_zero ht0 ht2))
  refine card_Z_le (c * 3 * s * (s + 1)) (c * 3 * t * (t + 1)) (-vdir s 2 / 2) (dd s 2) (-vdir s 0 / 2) (-dd s 0) (-vdir t 2 / 2) (dd t 2) (-vdir t 0 / 2) (-dd t 0) (-1)
    _ _ _ _ _ _ (fun x => kap_eq_k c s x.1 x.2) (fun x => kap_eq_k c t x.1 x.2) (fun x => by simp only [Xpos, Ypos]; ring) (fun x => by simp only [Xpos, Ypos]; ring) (fun x => by simp only [Xpos, Ypos]; ring)
    (fun x => by simp only [Xpos, Ypos]; ring) hD (Or.inl ?_)
  unfold m11f m12f m21f m22f
  rw [C3f_div _ _ _ _ _ _ hD]
  refine div_ne_zero ?_ (pow_ne_zero _ hD)
  rw [show -((c * 3 * t * (t + 1))) * ((-dd t 0) * (dd s 2) - (dd t 2) * (-dd s 0)) * (36 * ((-vdir t 2 / 2) * (-dd s 0) - (-vdir t 0 / 2) * (dd s 2)) ^ 2 - ((-dd t 0) * (dd s 2) - (dd t 2) * (-dd s 0)) ^ 2) = -(2 ^ 2 * 3 ^ 4 * c * s * t * (t + 1) * (t + 2) * (s - t) * (s * t + s + t)) by simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
  exact (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)) hc) hs0) ht0) ht1) ht2) hd1) hd4))

theorem Z_M_21 (h5 : 5 ≤ p) {c s t : ZMod p} (hc : c ≠ 0) (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0)
    (ht : regRow t) (hd : distinctCl s t) :
    (((univ : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p))).filter
      (gcond (fun x => kap c s x.1 x.2) (fun x => Xpos s 2 x.1 x.2) (fun x => -Ypos s 1 x.1 x.2) (fun x => kap c t x.1 x.2) (fun x => Xpos t 2 x.1 x.2) (fun x => -Ypos t 1 x.1 x.2) (-1))).filter
        fun y => (fun x => -Ypos s 1 x.1 x.2) y.1 - (fun x => -Ypos t 1 x.1 x.2) y.2 = 0).card ≤ 3 * p := by
  have h2 := two_ne (p := p) h5
  have h3 := three_ne (p := p) h5
  obtain ⟨ht0, ht1, htm, ht2, h2t, hiso⟩ := ht
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6⟩ := hd
  have hD : (-vdir t 2 / 2) * (-dd t 1) - (-vdir t 1 / 2) * (dd t 2) ≠ 0 := by
    rw [show (-vdir t 2 / 2) * (-dd t 1) - (-vdir t 1 / 2) * (dd t 2) = (2 * t + 1) by simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
    exact h2t
  refine card_Z_le (c * 3 * s * (s + 1)) (c * 3 * t * (t + 1)) (-vdir s 2 / 2) (dd s 2) (-vdir s 1 / 2) (-dd s 1) (-vdir t 2 / 2) (dd t 2) (-vdir t 1 / 2) (-dd t 1) (-1)
    _ _ _ _ _ _ (fun x => kap_eq_k c s x.1 x.2) (fun x => kap_eq_k c t x.1 x.2) (fun x => by simp only [Xpos, Ypos]; ring) (fun x => by simp only [Xpos, Ypos]; ring) (fun x => by simp only [Xpos, Ypos]; ring)
    (fun x => by simp only [Xpos, Ypos]; ring) hD (Or.inl ?_)
  unfold m11f m12f m21f m22f
  rw [C3f_div _ _ _ _ _ _ hD]
  refine div_ne_zero ?_ (pow_ne_zero _ hD)
  rw [show -((c * 3 * t * (t + 1))) * ((-dd t 1) * (dd s 2) - (dd t 2) * (-dd s 1)) * (36 * ((-vdir t 2 / 2) * (-dd s 1) - (-vdir t 1 / 2) * (dd s 2)) ^ 2 - ((-dd t 1) * (dd s 2) - (dd t 2) * (-dd s 1)) ^ 2) = 2 ^ 2 * 3 ^ 4 * c * t * (t + 1) * (2 * t + 1) * (s - t) * (s + t + 1) by simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)) hc) ht0) ht1) h2t) hd1) hd2)

theorem Z_M_22 (h5 : 5 ≤ p) {c s t : ZMod p} (hc : c ≠ 0) (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0)
    (ht : regRow t) (hd : distinctCl s t) :
    (((univ : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p))).filter
      (gcond (fun x => kap c s x.1 x.2) (fun x => Xpos s 2 x.1 x.2) (fun x => -Ypos s 2 x.1 x.2) (fun x => kap c t x.1 x.2) (fun x => Xpos t 2 x.1 x.2) (fun x => -Ypos t 2 x.1 x.2) (-1))).filter
        fun y => (fun x => -Ypos s 2 x.1 x.2) y.1 - (fun x => -Ypos t 2 x.1 x.2) y.2 = 0).card ≤ 3 * p := by
  have h2 := two_ne (p := p) h5
  have h3 := three_ne (p := p) h5
  obtain ⟨ht0, ht1, htm, ht2, h2t, hiso⟩ := ht
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6⟩ := hd
  have hD : (-vdir t 2 / 2) * (-dd t 2) - (-vdir t 2 / 2) * (dd t 2) ≠ 0 := by
    rw [show (-vdir t 2 / 2) * (-dd t 2) - (-vdir t 2 / 2) * (dd t 2) = (t + 1) * (t - 1) by simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
    exact (mul_ne_zero ht1 htm)
  refine card_Z_le (c * 3 * s * (s + 1)) (c * 3 * t * (t + 1)) (-vdir s 2 / 2) (dd s 2) (-vdir s 2 / 2) (-dd s 2) (-vdir t 2 / 2) (dd t 2) (-vdir t 2 / 2) (-dd t 2) (-1)
    _ _ _ _ _ _ (fun x => kap_eq_k c s x.1 x.2) (fun x => kap_eq_k c t x.1 x.2) (fun x => by simp only [Xpos, Ypos]; ring) (fun x => by simp only [Xpos, Ypos]; ring) (fun x => by simp only [Xpos, Ypos]; ring)
    (fun x => by simp only [Xpos, Ypos]; ring) hD (Or.inr ?_)
  unfold m11f m12f m21f m22f
  rw [C2f_div _ _ _ _ _ _ _ hD]
  refine div_ne_zero ?_ (pow_ne_zero _ hD)
  rw [show 36 * (c * 3 * s * (s + 1)) * ((-vdir t 2 / 2) * (-dd t 2) - (-vdir t 2 / 2) * (dd t 2)) ^ 3 - (c * 3 * t * (t + 1)) * (((-dd t 2) * (-vdir s 2 / 2) - (dd t 2) * (-vdir s 2 / 2)) * (36 * ((-vdir t 2 / 2) * (-dd s 2) - (-vdir t 2 / 2) * (dd s 2)) ^ 2 - ((-dd t 2) * (dd s 2) - (dd t 2) * (-dd s 2)) ^ 2) + ((-dd t 2) * (dd s 2) - (dd t 2) * (-dd s 2)) * (72 * ((-vdir t 2 / 2) * (-vdir s 2 / 2) - (-vdir t 2 / 2) * (-vdir s 2 / 2)) * ((-vdir t 2 / 2) * (-dd s 2) - (-vdir t 2 / 2) * (dd s 2)) - 2 * ((-dd t 2) * (-vdir s 2 / 2) - (dd t 2) * (-vdir s 2 / 2)) * ((-dd t 2) * (dd s 2) - (dd t 2) * (-dd s 2)))) = -(2 ^ 2 * 3 ^ 3 * c * (s + 1) * (t + 1) ^ 3 * (t - 1) * (s - t) * (s * t - 1)) by simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
  exact (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)) hc) hs1) (pow_ne_zero _ ht1)) htm) hd1) hd3))

theorem Z_S_01 (h5 : 5 ≤ p) {c s t : ZMod p} (hc : c ≠ 0) (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0)
    (ht : regRow t) (hd : distinctCl s t) :
    (((univ : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p))).filter
      (gcond (fun x => kap c s x.1 x.2) (fun x => Xpos s 0 x.1 x.2) (fun x => Xpos s 1 x.1 x.2) (fun x => kap c t x.1 x.2) (fun x => Xpos t 0 x.1 x.2) (fun x => Xpos t 1 x.1 x.2) (1))).filter
        fun y => (fun x => Xpos s 1 x.1 x.2) y.1 - (fun x => Xpos t 1 x.1 x.2) y.2 = 0).card ≤ 3 * p := by
  have h2 := two_ne (p := p) h5
  have h3 := three_ne (p := p) h5
  obtain ⟨ht0, ht1, htm, ht2, h2t, hiso⟩ := ht
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6⟩ := hd
  have hD : (-vdir t 0 / 2) * (dd t 1) - (-vdir t 1 / 2) * (dd t 0) ≠ 0 := by
    rw [show (-vdir t 0 / 2) * (dd t 1) - (-vdir t 1 / 2) * (dd t 0) = (t ^ 2 + t + 1) by simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
    exact hiso
  refine card_Z_le (c * 3 * s * (s + 1)) (c * 3 * t * (t + 1)) (-vdir s 0 / 2) (dd s 0) (-vdir s 1 / 2) (dd s 1) (-vdir t 0 / 2) (dd t 0) (-vdir t 1 / 2) (dd t 1) (1)
    _ _ _ _ _ _ (fun x => kap_eq_k c s x.1 x.2) (fun x => kap_eq_k c t x.1 x.2) (fun x => by simp only [Xpos]; ring) (fun x => by simp only [Xpos]; ring) (fun x => by simp only [Xpos]; ring)
    (fun x => by simp only [Xpos]; ring) hD (Or.inl ?_)
  unfold m11f m12f m21f m22f
  rw [C3f_div _ _ _ _ _ _ hD]
  refine div_ne_zero ?_ (pow_ne_zero _ hD)
  rw [show -((c * 3 * t * (t + 1))) * ((dd t 1) * (dd s 0) - (dd t 0) * (dd s 1)) * (36 * ((-vdir t 0 / 2) * (dd s 1) - (-vdir t 1 / 2) * (dd s 0)) ^ 2 - ((dd t 1) * (dd s 0) - (dd t 0) * (dd s 1)) ^ 2) = 2 ^ 2 * 3 ^ 4 * c * t * (t + 1) * (s - t) * (s * t + s + 1) * (s * t + t + 1) by simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)) hc) ht0) ht1) hd1) hd5) hd6)

theorem Z_S_02 (h5 : 5 ≤ p) {c s t : ZMod p} (hc : c ≠ 0) (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0)
    (ht : regRow t) (hd : distinctCl s t) :
    (((univ : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p))).filter
      (gcond (fun x => kap c s x.1 x.2) (fun x => Xpos s 0 x.1 x.2) (fun x => Xpos s 2 x.1 x.2) (fun x => kap c t x.1 x.2) (fun x => Xpos t 0 x.1 x.2) (fun x => Xpos t 2 x.1 x.2) (1))).filter
        fun y => (fun x => Xpos s 2 x.1 x.2) y.1 - (fun x => Xpos t 2 x.1 x.2) y.2 = 0).card ≤ 3 * p := by
  have h2 := two_ne (p := p) h5
  have h3 := three_ne (p := p) h5
  obtain ⟨ht0, ht1, htm, ht2, h2t, hiso⟩ := ht
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6⟩ := hd
  have hD : (-vdir t 0 / 2) * (dd t 2) - (-vdir t 2 / 2) * (dd t 0) ≠ 0 := by
    rw [show (-vdir t 0 / 2) * (dd t 2) - (-vdir t 2 / 2) * (dd t 0) = -((t ^ 2 + t + 1)) by simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
    exact (neg_ne_zero.mpr hiso)
  refine card_Z_le (c * 3 * s * (s + 1)) (c * 3 * t * (t + 1)) (-vdir s 0 / 2) (dd s 0) (-vdir s 2 / 2) (dd s 2) (-vdir t 0 / 2) (dd t 0) (-vdir t 2 / 2) (dd t 2) (1)
    _ _ _ _ _ _ (fun x => kap_eq_k c s x.1 x.2) (fun x => kap_eq_k c t x.1 x.2) (fun x => by simp only [Xpos]; ring) (fun x => by simp only [Xpos]; ring) (fun x => by simp only [Xpos]; ring)
    (fun x => by simp only [Xpos]; ring) hD (Or.inl ?_)
  unfold m11f m12f m21f m22f
  rw [C3f_div _ _ _ _ _ _ hD]
  refine div_ne_zero ?_ (pow_ne_zero _ hD)
  rw [show -((c * 3 * t * (t + 1))) * ((dd t 2) * (dd s 0) - (dd t 0) * (dd s 2)) * (36 * ((-vdir t 0 / 2) * (dd s 2) - (-vdir t 2 / 2) * (dd s 0)) ^ 2 - ((dd t 2) * (dd s 0) - (dd t 0) * (dd s 2)) ^ 2) = -(2 ^ 2 * 3 ^ 4 * c * t * (t + 1) * (s - t) * (s * t + s + 1) * (s * t + t + 1)) by simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
  exact (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)) hc) ht0) ht1) hd1) hd5) hd6))

theorem Z_S_12 (h5 : 5 ≤ p) {c s t : ZMod p} (hc : c ≠ 0) (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0)
    (ht : regRow t) (hd : distinctCl s t) :
    (((univ : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p))).filter
      (gcond (fun x => kap c s x.1 x.2) (fun x => Xpos s 1 x.1 x.2) (fun x => Xpos s 2 x.1 x.2) (fun x => kap c t x.1 x.2) (fun x => Xpos t 1 x.1 x.2) (fun x => Xpos t 2 x.1 x.2) (1))).filter
        fun y => (fun x => Xpos s 2 x.1 x.2) y.1 - (fun x => Xpos t 2 x.1 x.2) y.2 = 0).card ≤ 3 * p := by
  have h2 := two_ne (p := p) h5
  have h3 := three_ne (p := p) h5
  obtain ⟨ht0, ht1, htm, ht2, h2t, hiso⟩ := ht
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6⟩ := hd
  have hD : (-vdir t 1 / 2) * (dd t 2) - (-vdir t 2 / 2) * (dd t 1) ≠ 0 := by
    rw [show (-vdir t 1 / 2) * (dd t 2) - (-vdir t 2 / 2) * (dd t 1) = (t ^ 2 + t + 1) by simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
    exact hiso
  refine card_Z_le (c * 3 * s * (s + 1)) (c * 3 * t * (t + 1)) (-vdir s 1 / 2) (dd s 1) (-vdir s 2 / 2) (dd s 2) (-vdir t 1 / 2) (dd t 1) (-vdir t 2 / 2) (dd t 2) (1)
    _ _ _ _ _ _ (fun x => kap_eq_k c s x.1 x.2) (fun x => kap_eq_k c t x.1 x.2) (fun x => by simp only [Xpos]; ring) (fun x => by simp only [Xpos]; ring) (fun x => by simp only [Xpos]; ring)
    (fun x => by simp only [Xpos]; ring) hD (Or.inl ?_)
  unfold m11f m12f m21f m22f
  rw [C3f_div _ _ _ _ _ _ hD]
  refine div_ne_zero ?_ (pow_ne_zero _ hD)
  rw [show -((c * 3 * t * (t + 1))) * ((dd t 2) * (dd s 1) - (dd t 1) * (dd s 2)) * (36 * ((-vdir t 1 / 2) * (dd s 2) - (-vdir t 2 / 2) * (dd s 1)) ^ 2 - ((dd t 2) * (dd s 1) - (dd t 1) * (dd s 2)) ^ 2) = 2 ^ 2 * 3 ^ 4 * c * t * (t + 1) * (s - t) * (s * t + s + 1) * (s * t + t + 1) by simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)) hc) ht0) ht1) hd1) hd5) hd6)

theorem Z_Sp_01 (h5 : 5 ≤ p) {c s t : ZMod p} (hc : c ≠ 0) (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0)
    (ht : regRow t) (hd : distinctCl s t) :
    (((univ : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p))).filter
      (gcond (fun x => -kap c s x.1 x.2) (fun x => -Ypos s 0 x.1 x.2) (fun x => -Ypos s 1 x.1 x.2) (fun x => -kap c t x.1 x.2) (fun x => -Ypos t 0 x.1 x.2) (fun x => -Ypos t 1 x.1 x.2) (1))).filter
        fun y => (fun x => -Ypos s 1 x.1 x.2) y.1 - (fun x => -Ypos t 1 x.1 x.2) y.2 = 0).card ≤ 3 * p := by
  have h2 := two_ne (p := p) h5
  have h3 := three_ne (p := p) h5
  obtain ⟨ht0, ht1, htm, ht2, h2t, hiso⟩ := ht
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6⟩ := hd
  have hD : (-vdir t 0 / 2) * (-dd t 1) - (-vdir t 1 / 2) * (-dd t 0) ≠ 0 := by
    rw [show (-vdir t 0 / 2) * (-dd t 1) - (-vdir t 1 / 2) * (-dd t 0) = -((t ^ 2 + t + 1)) by simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
    exact (neg_ne_zero.mpr hiso)
  refine card_Z_le (-(c * 3 * s * (s + 1))) (-(c * 3 * t * (t + 1))) (-vdir s 0 / 2) (-dd s 0) (-vdir s 1 / 2) (-dd s 1) (-vdir t 0 / 2) (-dd t 0) (-vdir t 1 / 2) (-dd t 1) (1)
    _ _ _ _ _ _ (fun x => by beta_reduce; rw [kap_eq_k]; ring) (fun x => by beta_reduce; rw [kap_eq_k]; ring) (fun x => by simp only [Ypos]; ring) (fun x => by simp only [Ypos]; ring) (fun x => by simp only [Ypos]; ring)
    (fun x => by simp only [Ypos]; ring) hD (Or.inl ?_)
  unfold m11f m12f m21f m22f
  rw [C3f_div _ _ _ _ _ _ hD]
  refine div_ne_zero ?_ (pow_ne_zero _ hD)
  rw [show -(-(c * 3 * t * (t + 1))) * ((-dd t 1) * (-dd s 0) - (-dd t 0) * (-dd s 1)) * (36 * ((-vdir t 0 / 2) * (-dd s 1) - (-vdir t 1 / 2) * (-dd s 0)) ^ 2 - ((-dd t 1) * (-dd s 0) - (-dd t 0) * (-dd s 1)) ^ 2) = -(2 ^ 2 * 3 ^ 4 * c * t * (t + 1) * (s - t) * (s * t + s + 1) * (s * t + t + 1)) by simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
  exact (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)) hc) ht0) ht1) hd1) hd5) hd6))

theorem Z_Sp_02 (h5 : 5 ≤ p) {c s t : ZMod p} (hc : c ≠ 0) (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0)
    (ht : regRow t) (hd : distinctCl s t) :
    (((univ : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p))).filter
      (gcond (fun x => -kap c s x.1 x.2) (fun x => -Ypos s 0 x.1 x.2) (fun x => -Ypos s 2 x.1 x.2) (fun x => -kap c t x.1 x.2) (fun x => -Ypos t 0 x.1 x.2) (fun x => -Ypos t 2 x.1 x.2) (1))).filter
        fun y => (fun x => -Ypos s 2 x.1 x.2) y.1 - (fun x => -Ypos t 2 x.1 x.2) y.2 = 0).card ≤ 3 * p := by
  have h2 := two_ne (p := p) h5
  have h3 := three_ne (p := p) h5
  obtain ⟨ht0, ht1, htm, ht2, h2t, hiso⟩ := ht
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6⟩ := hd
  have hD : (-vdir t 0 / 2) * (-dd t 2) - (-vdir t 2 / 2) * (-dd t 0) ≠ 0 := by
    rw [show (-vdir t 0 / 2) * (-dd t 2) - (-vdir t 2 / 2) * (-dd t 0) = (t ^ 2 + t + 1) by simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
    exact hiso
  refine card_Z_le (-(c * 3 * s * (s + 1))) (-(c * 3 * t * (t + 1))) (-vdir s 0 / 2) (-dd s 0) (-vdir s 2 / 2) (-dd s 2) (-vdir t 0 / 2) (-dd t 0) (-vdir t 2 / 2) (-dd t 2) (1)
    _ _ _ _ _ _ (fun x => by beta_reduce; rw [kap_eq_k]; ring) (fun x => by beta_reduce; rw [kap_eq_k]; ring) (fun x => by simp only [Ypos]; ring) (fun x => by simp only [Ypos]; ring) (fun x => by simp only [Ypos]; ring)
    (fun x => by simp only [Ypos]; ring) hD (Or.inl ?_)
  unfold m11f m12f m21f m22f
  rw [C3f_div _ _ _ _ _ _ hD]
  refine div_ne_zero ?_ (pow_ne_zero _ hD)
  rw [show -(-(c * 3 * t * (t + 1))) * ((-dd t 2) * (-dd s 0) - (-dd t 0) * (-dd s 2)) * (36 * ((-vdir t 0 / 2) * (-dd s 2) - (-vdir t 2 / 2) * (-dd s 0)) ^ 2 - ((-dd t 2) * (-dd s 0) - (-dd t 0) * (-dd s 2)) ^ 2) = 2 ^ 2 * 3 ^ 4 * c * t * (t + 1) * (s - t) * (s * t + s + 1) * (s * t + t + 1) by simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)) hc) ht0) ht1) hd1) hd5) hd6)

theorem Z_Sp_12 (h5 : 5 ≤ p) {c s t : ZMod p} (hc : c ≠ 0) (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0)
    (ht : regRow t) (hd : distinctCl s t) :
    (((univ : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p))).filter
      (gcond (fun x => -kap c s x.1 x.2) (fun x => -Ypos s 1 x.1 x.2) (fun x => -Ypos s 2 x.1 x.2) (fun x => -kap c t x.1 x.2) (fun x => -Ypos t 1 x.1 x.2) (fun x => -Ypos t 2 x.1 x.2) (1))).filter
        fun y => (fun x => -Ypos s 2 x.1 x.2) y.1 - (fun x => -Ypos t 2 x.1 x.2) y.2 = 0).card ≤ 3 * p := by
  have h2 := two_ne (p := p) h5
  have h3 := three_ne (p := p) h5
  obtain ⟨ht0, ht1, htm, ht2, h2t, hiso⟩ := ht
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6⟩ := hd
  have hD : (-vdir t 1 / 2) * (-dd t 2) - (-vdir t 2 / 2) * (-dd t 1) ≠ 0 := by
    rw [show (-vdir t 1 / 2) * (-dd t 2) - (-vdir t 2 / 2) * (-dd t 1) = -((t ^ 2 + t + 1)) by simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
    exact (neg_ne_zero.mpr hiso)
  refine card_Z_le (-(c * 3 * s * (s + 1))) (-(c * 3 * t * (t + 1))) (-vdir s 1 / 2) (-dd s 1) (-vdir s 2 / 2) (-dd s 2) (-vdir t 1 / 2) (-dd t 1) (-vdir t 2 / 2) (-dd t 2) (1)
    _ _ _ _ _ _ (fun x => by beta_reduce; rw [kap_eq_k]; ring) (fun x => by beta_reduce; rw [kap_eq_k]; ring) (fun x => by simp only [Ypos]; ring) (fun x => by simp only [Ypos]; ring) (fun x => by simp only [Ypos]; ring)
    (fun x => by simp only [Ypos]; ring) hD (Or.inl ?_)
  unfold m11f m12f m21f m22f
  rw [C3f_div _ _ _ _ _ _ hD]
  refine div_ne_zero ?_ (pow_ne_zero _ hD)
  rw [show -(-(c * 3 * t * (t + 1))) * ((-dd t 2) * (-dd s 1) - (-dd t 1) * (-dd s 2)) * (36 * ((-vdir t 1 / 2) * (-dd s 2) - (-vdir t 2 / 2) * (-dd s 1)) ^ 2 - ((-dd t 2) * (-dd s 1) - (-dd t 1) * (-dd s 2)) ^ 2) = -(2 ^ 2 * 3 ^ 4 * c * t * (t + 1) * (s - t) * (s * t + s + 1) * (s * t + t + 1)) by simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
  exact (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)) hc) ht0) ht1) hd1) hd5) hd6))

end CliffordOrbit
