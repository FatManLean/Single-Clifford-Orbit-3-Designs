import CliffordOrbit.Horizontal
import Mathlib.FieldTheory.Finite.Basic

/-!
# The Gram matrix `J Jᵀ` for `p ≡ 3 (mod 4)`

`Every-Prime.pdf`, page I2: "When `p ≡ 3 (mod 4)`, dilation and conjugation give `J Jᵀ = 36 G`
for each `c`." Here `G = Ḡ` is the average over phases,
`Ḡ_{uv} = p⁻² ∑_{q ≠ 0} Re(B_u(q) conj B_v(q))` (`PhaseDesigns`, Part II, Section 2).

* `sum_fourth_power`: for `p ≡ 3 (mod 4)`, `κ ≠ 0` and `f` even, `∑_{t ≠ 0} f(κ t⁴) = ∑_{q ≠ 0} f(q)`.
  The map `t ↦ κ t^{(p−1)/2 + 4}` is a bijection of `F_p^×` and agrees with `κ t⁴` up to sign.
* `Jp_mul_transpose`: `J Jᵀ = 36 Ḡ` for every `c ≠ 0`.
* `exists_fiducial_gram`: the conditional theorem with `J Jᵀ = 36 G` replaced by the statement
  that `Ḡ` has the block form of Part K.
-/

open Finset ComplexConjugate Matrix

namespace CliffordOrbit

variable {p : ℕ} [hp : Fact p.Prime]

omit hp in
/-- For `p ≡ 3 (mod 4)` the exponent `(p − 1)/2 + 4` is prime to `p − 1`. -/
lemma coprime_exponent (hp4 : p % 4 = 3) : Nat.Coprime ((p - 1) / 2 + 4) (p - 1) := by
  obtain ⟨j, hj⟩ : ∃ j, p = 4 * j + 3 := ⟨p / 4, by omega⟩
  have hk : (p - 1) / 2 = 2 * j + 1 := by omega
  have hp1 : p - 1 = 2 * (2 * j + 1) := by omega
  rw [hk, hp1]
  apply Nat.Coprime.mul_right
  · rw [Nat.coprime_two_right]
    exact ⟨j + 2, by ring⟩
  · rw [show 2 * j + 1 + 4 = 4 + (2 * j + 1) by ring, Nat.coprime_add_self_left]
    have : Nat.Coprime (2 ^ 2) (2 * j + 1) :=
      Nat.Coprime.pow_left 2 (Nat.coprime_two_left.mpr ⟨j, rfl⟩)
    simpa using this

lemma pow_mod_card (t : ZMod p) (ht : t ≠ 0) (n : ℕ) : t ^ n = t ^ (n % (p - 1)) := by
  conv_lhs => rw [← Nat.div_add_mod n (p - 1), pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one ht,
    one_pow, one_mul]

/-- **Fourth powers for `p ≡ 3 (mod 4)`.** For `κ ≠ 0` and `f` even,
`∑_{t ≠ 0} f(κ t⁴) = ∑_{q ≠ 0} f(q)`. -/
theorem sum_fourth_power (hp4 : p % 4 = 3) (κ : ZMod p) (hκ : κ ≠ 0) (f : ZMod p → ℝ)
    (hf : ∀ q, f (-q) = f q) :
    ∑ t : {t : ZMod p // t ≠ 0}, f (κ * t.1 ^ 4) = ∑ q : {q : ZMod p // q ≠ 0}, f q.1 := by
  set m := (p - 1) / 2 + 4 with hm
  have hp1 : 1 < p - 1 := by
    have := hp.out.two_le
    omega
  obtain ⟨a, ha⟩ := Nat.exists_mul_emod_eq_one_of_coprime (coprime_exponent hp4) hp1
  -- `t ↦ κ t^m` is a bijection of the nonzero residues
  let σ : {t : ZMod p // t ≠ 0} → {t : ZMod p // t ≠ 0} :=
    fun t => ⟨κ * t.1 ^ m, mul_ne_zero hκ (pow_ne_zero _ t.2)⟩
  have hσ : Function.Bijective σ := by
    refine Function.Injective.bijective_of_finite fun t u htu => ?_
    have h1 : t.1 ^ m = u.1 ^ m := by
      have := congrArg Subtype.val htu
      exact mul_left_cancel₀ hκ this
    apply Subtype.ext
    calc t.1 = t.1 ^ (m * a % (p - 1)) := by rw [ha, pow_one]
      _ = (t.1 ^ m) ^ a := by rw [← pow_mod_card t.1 t.2, pow_mul]
      _ = (u.1 ^ m) ^ a := by rw [h1]
      _ = u.1 ^ (m * a % (p - 1)) := by rw [← pow_mul, ← pow_mod_card u.1 u.2]
      _ = u.1 := by rw [ha, pow_one]
  -- and agrees with `κ t⁴` up to sign
  have hval : ∀ t : {t : ZMod p // t ≠ 0}, f (κ * t.1 ^ 4) = f (σ t).1 := by
    intro t
    have hsq : t.1 ^ ((p - 1) / 2) * t.1 ^ ((p - 1) / 2) = 1 := by
      rw [← pow_add, show (p - 1) / 2 + (p - 1) / 2 = p - 1 by omega,
        ZMod.pow_card_sub_one_eq_one t.2]
    change f (κ * t.1 ^ 4) = f (κ * t.1 ^ ((p - 1) / 2 + 4))
    rw [pow_add]
    rcases mul_self_eq_one_iff.mp hsq with h | h
    · rw [h, one_mul]
    · rw [h, neg_one_mul, mul_neg, hf]
  rw [Fintype.sum_congr _ _ hval]
  exact Fintype.sum_bijective σ hσ _ _ fun _ => rfl

section rows

variable {ρ : Type*} [Fintype ρ]

/-- The averaged Gram matrix: `Ḡ_{uv} = p⁻² ∑_{q ≠ 0} Re(B_u(q) conj B_v(q))`. -/
noncomputable def Gbar (rowOf : ρ → ZMod p) : Matrix ρ ρ ℝ := fun u v =>
  ((p : ℝ) ^ 2)⁻¹ * ∑ q : {q : ZMod p // q ≠ 0},
    (Bsum (vdir (rowOf u)) q.1 * conj (Bsum (vdir (rowOf v)) q.1)).re

omit [Fintype ρ] in
/-- **`J Jᵀ = 36 Ḡ` for every phase `c ≠ 0`, when `p ≡ 3 (mod 4)`** (page I2). -/
theorem Jp_mul_transpose (h5 : 5 ≤ p) (hp4 : p % 4 = 3) (c : ZMod p) (hc : c ≠ 0)
    (rowOf : ρ → ZMod p) : Jp c rowOf * (Jp c rowOf)ᵀ = (36 : ℝ) • Gbar rowOf := by
  have h3 := three_ne (p := p) h5
  have h2 := two_ne (p := p) h5
  ext u v
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Gbar]
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  set κ : ZMod p := 2 / (3 * c) with hκ
  have hκ0 : κ ≠ 0 := div_ne_zero h2 (mul_ne_zero h3 hc)
  have hq : ∀ t : ZMod p, 2 * t ^ 4 / (3 * c) = κ * t ^ 4 := fun t => by rw [hκ]; ring
  set f : ZMod p → ℝ := fun q =>
    (Bsum (vdir (rowOf u)) q * conj (Bsum (vdir (rowOf v)) q)).re with hf
  have hfeven : ∀ q, f (-q) = f q := by
    intro q
    simp only [hf, ← conj_Bsum, ← map_mul, Complex.conj_re]
  refine (Fintype.sum_congr _ (fun t : {t : ZMod p // t ≠ 0} => 36 / (p : ℝ) ^ 2 *
    f (κ * t.1 ^ 4)) fun t => ?_).trans ?_
  · simp only [Jp, amp, Matrix.cons_val_zero, Matrix.cons_val_one, hq, hf, one_mul,
      Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, zero_sub, Complex.conj_re,
      Complex.conj_im]
    ring
  rw [← Finset.mul_sum, sum_fourth_power hp4 κ hκ0 f hfeven]
  field_simp
  rfl

end rows

open Matrix in
/-- **The conditional theorem for `p ≡ 7, 19 (mod 24)` in the paper's coordinates, with
`J Jᵀ = 36 Ḡ` proved.** The hypothesis on `J` is replaced by the block form of the explicit
averaged Gram matrix `Ḡ`, which is what Part K computes. -/
theorem exists_fiducial_gram {ι κ μ γ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] [Fintype γ] [DecidableEq γ]
    (hp4900 : 4900 ≤ p) (hp4 : p % 4 = 3) (c : ZMod p) (hc : c ≠ 0) (rowOf : ι ⊕ μ → ZMod p)
    (hrow : ∀ r, rowOf r ≠ 0 ∧ rowOf r ≠ -1) (hcard : 6 * Fintype.card (ι ⊕ μ) ≤ p + 5)
    (hcover : ∀ s : ZMod p, s ≠ 0 → s ≠ -1 → ∃ r, Relation.ReflTransGen RowStep s (rowOf r))
    (h : EuclideanSpace ℝ (HIdx p)) (hdisp : √(p : ℝ) * ‖h‖ < 1 / 3)
    (hHess : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (HIdx p)) (21 / 1000 / √(p : ℝ)),
      ‖fderiv ℝ (fderiv ℝ (fun x => paperMap rowOf (wc c + Φp c h + Φp c x))) x‖ ≤
        95 * √(p : ℝ))
    (hlin : √(p : ℝ) * ‖paperMap rowOf (wc c) + Corollary.toE (Jp c rowOf) h‖ ≤
      52 / 100 * ‖paperMap rowOf (wc c)‖)
    (hN : √(p : ℝ) * ‖paperMap rowOf (wc c + Φp c h) - paperMap rowOf (wc c) -
      Corollary.toE (Jp c rowOf) h‖ ≤ 38 / 100 * ‖paperMap rowOf (wc c)‖)
    (L : Matrix ι ι ℝ) (U₀ : Matrix ι κ ℝ) (C₀ : Matrix κ κ ℝ) (Bm : Matrix ι μ ℝ)
    (D : Matrix μ μ ℝ) (Q : Matrix ι γ ℝ) (a b : ℝ)
    (hG : Gbar rowOf = fromBlocks (L + U₀ * C₀ * U₀ᵀ) Bm Bmᵀ D)
    (hab : 4 / 25 < a) (hb : b ≠ 0) (hC₀ : C₀ᵀ = C₀)
    (hL : (L - a • 1).PosSemidef) (hD : (D - (4 / 25 : ℝ) • 1).PosDef)
    (hS : (Transfer.Smat L Q a (4 / 25)).PosDef)
    (hH : (Transfer.Hmat L Q (fromCols U₀ (b • Bm)) a (4 / 25)).PosDef)
    (hHK : ((Transfer.Hmat L Q (fromCols U₀ (b • Bm)) a (4 / 25))⁻¹ +
      fromBlocks C₀ 0 0 (-(b ^ 2)⁻¹ • (D - (4 / 25 : ℝ) • 1)⁻¹)).PosDef)
    (hR : let Δ := Mof (fderiv ℝ (fun x => paperMap rowOf (wc c + Φp c h + Φp c x)) 0) -
        Jp c rowOf
      ∑ u, ∑ v, (∑ j, Δ u j * Δ v j) ^ 2 ≤ 16 / 625) :
    ∃ z : ZMod p → ℂ, ∑ i, Complex.normSq (z i) = 1 ∧
      ∀ s : ZMod p, s ≠ 0 → s ≠ -1 → lineTest s z = 3 / ((p : ℂ) + 2) :=
  exists_fiducial_paper hp4900 c hc rowOf hrow hcard hcover h hdisp hHess hlin hN L U₀ C₀ Bm D Q
    a b (by rw [Jp_mul_transpose (by omega) hp4 c hc, hG]) hab hb hC₀ hL hD hS hH hHK hR

end CliffordOrbit
