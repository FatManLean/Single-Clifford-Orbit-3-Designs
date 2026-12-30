import CliffordOrbit.Gram
import CliffordOrbit.Counts
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The Gram identity

`PhaseDesigns.pdf`, Part II, Section 2, equation (1):
`∑_{q ≠ 0} B_u(q) conj B_w(q) = p ∑_{z ≠ 0} D_u(z) D_w(z) + b_u b_w/(p − 1)`, with
`D_v(z) = M_v(z) − (p − 3 + a_v)/(p − 1)` and `b_v = 2 − p a_v`.

The proof is the paper's: multiplicative Fourier transformation on `F_p^×`.
* `gs_mul_conj`: the Gauss sum `g_χ = ∑ χ(x) e(x/6)` has `|g_χ|² = p` for `χ ≠ 1`;
* `Bhat_ne`: `∑_q χ(q) B_v(q) = (g_χ³/p) ∑_z χ⁻¹(z) M_v(z)` for `χ ≠ 1`;
* `parseval_char`: Parseval for the characters of `F_p^×`;
* `gram_identity`: the identity above.
-/

open Finset ComplexConjugate

namespace CliffordOrbit

variable {p : ℕ} [hp : Fact p.Prime]

lemma char_zero_apply (χ : DirichletCharacter ℂ p) : χ 0 = 0 :=
  MulChar.map_nonunit χ not_isUnit_zero

lemma char_pow_sub_one (χ : DirichletCharacter ℂ p) {a : ZMod p} (ha : a ≠ 0) :
    χ a ^ (p - 1) = 1 := by
  rw [← map_pow, ZMod.pow_card_sub_one_eq_one ha, map_one]

lemma char_ne_zero (χ : DirichletCharacter ℂ p) {a : ZMod p} (ha : a ≠ 0) : χ a ≠ 0 := by
  intro h
  have := char_pow_sub_one χ ha
  rw [h, zero_pow (by have := hp.out.two_le; omega)] at this
  exact zero_ne_one this

lemma conj_char (χ : DirichletCharacter ℂ p) (a : ZMod p) : conj (χ a) = χ⁻¹ a := by
  by_cases ha : a = 0
  · subst ha
    rw [char_zero_apply, char_zero_apply, map_zero]
  · have hp1 : p - 1 ≠ 0 := by have := hp.out.two_le; omega
    have hn : ‖χ a‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (char_pow_sub_one χ ha) hp1
    rw [MulChar.inv_apply_eq_inv', Complex.inv_def, Complex.normSq_eq_norm_sq, hn]
    simp

lemma char_mul_inv (χ : DirichletCharacter ℂ p) {a : ZMod p} (ha : a ≠ 0) :
    χ a * χ⁻¹ a = 1 := by
  rw [MulChar.inv_apply_eq_inv', mul_inv_cancel₀ (char_ne_zero χ ha)]

/-- The Gauss sum `g_χ = ∑_x χ(x) e(x/6)`. -/
noncomputable def gs (χ : DirichletCharacter ℂ p) : ℂ := ∑ x : ZMod p, χ x * psi (x / 6)

/-- `∑_x χ(x) e(w x/6) = χ⁻¹(w) g_χ` for `χ ≠ 1`. -/
lemma sum_char_psi (χ : DirichletCharacter ℂ p) (hχ : χ ≠ 1) (w : ZMod p) :
    ∑ x : ZMod p, χ x * psi (w * x / 6) = χ⁻¹ w * gs χ := by
  by_cases hw : w = 0
  · subst hw
    simp only [zero_mul, zero_div, psi_zero, mul_one, char_zero_apply]
    exact MulChar.sum_eq_zero_of_ne_one hχ
  · unfold gs
    rw [Finset.mul_sum]
    refine Fintype.sum_bijective (fun x => w * x) (mulLeft_bijective₀ w hw) _ _ fun x => ?_
    symm
    rw [map_mul, show χ⁻¹ w * (χ w * χ x * psi (w * x / 6)) =
      (χ w * χ⁻¹ w) * (χ x * psi (w * x / 6)) by ring, char_mul_inv χ hw, one_mul]

/-- `|g_χ|² = p` for `χ ≠ 1`. -/
theorem gs_mul_conj (h6 : (6 : ZMod p) ≠ 0) (χ : DirichletCharacter ℂ p) (hχ : χ ≠ 1) :
    gs χ * conj (gs χ) = p := by
  have e1 : conj (gs χ) = ∑ y : ZMod p, χ⁻¹ y * psi (-(y / 6)) := by
    unfold gs
    rw [map_sum]
    refine Fintype.sum_congr _ _ fun y => ?_
    rw [map_mul, conj_char, conj_psi]
  rw [e1, Finset.mul_sum]
  -- for each `y`, substitute `x = a y`
  have e2 : ∀ y : ZMod p, gs χ * (χ⁻¹ y * psi (-(y / 6))) =
      if y = 0 then 0 else ∑ a : ZMod p, χ a * psi (y * (a - 1) / 6) := by
    intro y
    split_ifs with hy
    · subst hy; simp [char_zero_apply]
    · unfold gs
      rw [Finset.sum_mul]
      refine Fintype.sum_bijective (fun x => x * y⁻¹) (mulRight_bijective₀ y⁻¹ (inv_ne_zero hy))
        _ _ fun x => ?_
      show χ x * psi (x / 6) * (χ⁻¹ y * psi (-(y / 6))) =
        χ (x * y⁻¹) * psi (y * (x * y⁻¹ - 1) / 6)
      rw [map_mul, ← MulChar.inv_apply', show y * (x * y⁻¹ - 1) / 6 = x / 6 + -(y / 6) by
        field_simp; ring, psi_add]
      ring
  simp_rw [e2]
  -- sum over `y ≠ 0` first
  have e3 : ∀ y : ZMod p, (if y = 0 then (0 : ℂ) else
      ∑ a : ZMod p, χ a * psi (y * (a - 1) / 6)) =
      ∑ a : ZMod p, χ a * (psi ((a - 1) * y / 6) - if y = 0 then 1 else 0) := by
    intro y
    split_ifs with hy
    · subst hy
      simp only [mul_zero, zero_div, psi_zero, sub_self, mul_zero, sum_const_zero]
    · simp only [sub_zero]
      refine Fintype.sum_congr _ _ fun a => ?_
      congr 2
      ring
  simp_rw [e3]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_psi_lin h6, Finset.sum_ite_eq',
    mem_univ, if_true, sub_eq_zero]
  have e4 : ∀ a : ZMod p, χ a * ((if a = 1 then (p : ℂ) else 0) - 1) =
      (if a = 1 then (p : ℂ) * χ a else 0) - χ a := by
    intro a
    split_ifs <;> ring
  simp_rw [e4, Finset.sum_sub_distrib, Finset.sum_ite_eq', mem_univ, if_true, map_one, mul_one,
    MulChar.sum_eq_zero_of_ne_one hχ, sub_zero]

lemma one_char_apply {a : ZMod p} (ha : a ≠ 0) : (1 : DirichletCharacter ℂ p) a = 1 :=
  MulChar.one_apply (Ne.isUnit ha)

/-- Parseval for the characters of `F_p^×`. -/
theorem parseval_char (X Y : ZMod p → ℂ) :
    ∑ χ : DirichletCharacter ℂ p, (∑ q, χ q * X q) * conj (∑ q, χ q * Y q) =
      ((p : ℂ) - 1) * ∑ q : {q : ZMod p // q ≠ 0}, X q.1 * conj (Y q.1) := by
  have horth : ∀ q q' : ZMod p, ∑ χ : DirichletCharacter ℂ p, χ⁻¹ q' * χ q =
      if q' ≠ 0 ∧ q' = q then (p : ℂ) - 1 else 0 := by
    intro q q'
    by_cases hq' : q' = 0
    · subst hq'
      simp [char_zero_apply]
    · simp_rw [MulChar.inv_apply']
      rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ (Ne.isUnit hq') q,
        Nat.totient_prime hp.out]
      simp [hq', Nat.cast_sub hp.out.one_le]
  have e1 : ∀ χ : DirichletCharacter ℂ p, (∑ q, χ q * X q) * conj (∑ q, χ q * Y q) =
      ∑ q, ∑ q', X q * conj (Y q') * (χ⁻¹ q' * χ q) := by
    intro χ
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => ?_
    rw [map_mul, conj_char]
    ring
  simp_rw [e1]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (γ := DirichletCharacter ℂ p), ← Finset.mul_sum, horth]
  have e2 : ∀ q : ZMod p, (∑ q' : ZMod p, X q * conj (Y q') *
      (if q' ≠ 0 ∧ q' = q then (p : ℂ) - 1 else 0)) =
      ((p : ℂ) - 1) * (if q = 0 then 0 else X q * conj (Y q)) := by
    intro q
    by_cases hq : q = 0
    · subst hq
      simp
    · rw [Finset.sum_eq_single q]
      · simp [hq]; ring
      · intro b _ hb; simp [hb]
      · simp
  simp_rw [e2]
  rw [← Finset.mul_sum, sum_eq_sum_ne (fun q => X q * conj (Y q))]
  congr 1
  rw [Fintype.sum_eq_add_sum_compl 0]
  simp only [if_true, zero_add]
  rw [Fintype.sum_eq_add_sum_compl 0 (fun q => X q * conj (Y q)), add_sub_cancel_left]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [if_neg (by simpa using hq)]

/-- The transform of `B_v` at a nontrivial character:
`∑_q χ(q) B_v(q) = (g_χ³/p) ∑_z χ⁻¹(z) M_v(z)`. -/
theorem Bhat_ne (h6 : (6 : ZMod p) ≠ 0) (χ : DirichletCharacter ℂ p) (hχ : χ ≠ 1)
    (v : Fin 3 → ZMod p) (hV : ∏ i, v i ≠ 0) :
    ∑ q, χ q * Bsum v q = gs χ ^ 3 / p * ∑ z, χ⁻¹ z * Mcount v z := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  -- collapse the sum over `q`
  have e1 : ∑ q, χ q * Bsum v q = ∑ u : Fin 3 → ZMod p,
      if ∑ i, u i = 0 then χ ((∏ i, v i) * ∏ i, u i) * psi ((∑ i, v i * u i) / 6) else 0 := by
    unfold Bsum
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Fintype.sum_congr _ _ fun u => ?_
    simp_rw [ite_and]
    split_ifs with h
    · simp_rw [mul_ite, mul_zero]
      rw [Finset.sum_ite_eq]
      simp
    · simp
  -- insert the plane by additive orthogonality
  have e2 : ∀ u : Fin 3 → ZMod p, (if ∑ i, u i = 0 then
      χ ((∏ i, v i) * ∏ i, u i) * psi ((∑ i, v i * u i) / 6) else 0) =
      (1 / p) * ∑ t : ZMod p, χ (∏ i, v i) *
        ∏ i, (χ (u i) * psi ((v i + t) * u i / 6)) := by
    intro u
    have hs : ∑ t : ZMod p, psi ((∑ i, u i) * t / 6) =
        if ∑ i, u i = 0 then (p : ℂ) else 0 := sum_psi_lin h6 _
    have : ∀ t : ZMod p, χ (∏ i, v i) * ∏ i, (χ (u i) * psi ((v i + t) * u i / 6)) =
        χ ((∏ i, v i) * ∏ i, u i) * psi ((∑ i, v i * u i) / 6) *
          psi ((∑ i, u i) * t / 6) := by
      intro t
      simp only [Fin.prod_univ_three, Fin.sum_univ_three, map_mul]
      have hL : psi ((v 0 + t) * u 0 / 6) * psi ((v 1 + t) * u 1 / 6) *
          psi ((v 2 + t) * u 2 / 6) =
          psi ((v 0 * u 0 + v 1 * u 1 + v 2 * u 2) / 6) * psi ((u 0 + u 1 + u 2) * t / 6) := by
        rw [← psi_add, ← psi_add, ← psi_add]
        congr 1
        ring
      calc χ (v 0) * χ (v 1) * χ (v 2) *
            (χ (u 0) * psi ((v 0 + t) * u 0 / 6) * (χ (u 1) * psi ((v 1 + t) * u 1 / 6)) *
              (χ (u 2) * psi ((v 2 + t) * u 2 / 6)))
          = χ (v 0) * χ (v 1) * χ (v 2) * (χ (u 0) * χ (u 1) * χ (u 2)) *
              (psi ((v 0 + t) * u 0 / 6) * psi ((v 1 + t) * u 1 / 6) *
                psi ((v 2 + t) * u 2 / 6)) := by ring
        _ = _ := by rw [hL]; ring
    simp_rw [this]
    rw [← Finset.mul_sum, hs]
    split_ifs
    · field_simp
    · simp
  simp_rw [e1, e2]
  rw [← Finset.mul_sum, Finset.sum_comm]
  -- factor the sum over `u`
  have e3 : ∀ t : ZMod p, ∑ u : Fin 3 → ZMod p, χ (∏ i, v i) *
      ∏ i, (χ (u i) * psi ((v i + t) * u i / 6)) =
      χ (∏ i, v i) * (gs χ ^ 3 * χ⁻¹ (∏ i, (v i + t))) := by
    intro t
    rw [← Finset.mul_sum]
    congr 1
    have := (Finset.prod_univ_sum (fun i : Fin 3 => (Finset.univ : Finset (ZMod p)))
      (fun i x => χ x * psi ((v i + t) * x / 6))).symm
    rw [Fintype.piFinset_univ] at this
    rw [this]
    simp_rw [sum_char_psi χ hχ]
    simp only [Fin.prod_univ_three, map_mul]
    ring
  simp_rw [e3]
  -- regroup by the value `z = ∏ (v i + t) / V`
  have e4 : ∑ z : ZMod p, χ⁻¹ z * Mcount v z =
      ∑ t : ZMod p, χ (∏ i, v i) * χ⁻¹ (∏ i, (v i + t)) := by
    unfold Mcount
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Fintype.sum_congr _ _ fun t => ?_
    have : ∀ z : ZMod p, (∏ i, (v i + t) = z * ∏ i, v i) ↔ z = (∏ i, (v i + t)) / ∏ i, v i :=
      fun z => by rw [eq_div_iff hV, eq_comm]
    simp_rw [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_univ, if_true]
    rw [div_eq_mul_inv, map_mul, MulChar.inv_apply' χ ((∏ i, v i)⁻¹), inv_inv]
    ring
  rw [e4, Finset.mul_sum, Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun t => ?_
  field_simp

lemma one_sum (f : ZMod p → ℂ) :
    ∑ q, (1 : DirichletCharacter ℂ p) q * f q = ∑ q, f q - f 0 := by
  rw [Fintype.sum_eq_add_sum_compl 0, Fintype.sum_eq_add_sum_compl 0 f, char_zero_apply,
    zero_mul, zero_add, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [one_char_apply (by simpa using hq), one_mul]

lemma sum_Mcount_ne (v : Fin 3 → ZMod p) (hV : ∏ i, v i ≠ 0) (hnc : ¬(v 0 = v 1 ∧ v 1 = v 2)) :
    ∑ z, Mcount v z - Mcount v 0 = p - 3 + coinc v := by
  rw [sum_Mcount v hV, Mcount_zero v hnc]
  ring

omit hp in
open Classical in
lemma sum_inv_compl (G : DirichletCharacter ℂ p → ℂ) :
    ∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ p)), G χ⁻¹ =
      ∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ p)), G χ := by
  have h1 := Fintype.sum_eq_add_sum_compl 1 (fun χ : DirichletCharacter ℂ p => G χ⁻¹)
  have h2 := Fintype.sum_eq_add_sum_compl 1 G
  have h3 : ∑ χ : DirichletCharacter ℂ p, G χ⁻¹ = ∑ χ, G χ :=
    Fintype.sum_equiv (Equiv.inv _) _ _ fun _ => rfl
  simp only [inv_one] at h1
  linear_combination -h1 + h3 + h2

open Classical in
/-- **The Gram identity** (`PhaseDesigns`, Part II, Section 2, equation (1)):
`∑_{q ≠ 0} B_u(q) conj B_w(q) = p ∑_{z ≠ 0} D_u(z) conj D_w(z) + b_u conj b_w/(p − 1)`,
with `D_v(z) = M_v(z) − (p − 3 + a_v)/(p − 1)` and `b_v = 2 − p a_v`. -/
theorem gram_identity (h5 : 5 ≤ p) (u w : Fin 3 → ZMod p) (hu : ∏ i, u i ≠ 0)
    (hw : ∏ i, w i ≠ 0) (hnu : ¬(u 0 = u 1 ∧ u 1 = u 2)) (hnw : ¬(w 0 = w 1 ∧ w 1 = w 2)) :
    ∑ q : {q : ZMod p // q ≠ 0}, Bsum u q.1 * conj (Bsum w q.1) =
      p * ∑ z : {z : ZMod p // z ≠ 0},
        (Mcount u z.1 - ((p : ℂ) - 3 + coinc u) / ((p : ℂ) - 1)) *
          conj (Mcount w z.1 - ((p : ℂ) - 3 + coinc w) / ((p : ℂ) - 1)) +
      (2 - p * coinc u) * conj (2 - p * coinc w) / ((p : ℂ) - 1) := by
  have h6 := six_ne (p := p) h5
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hp1 : (p : ℂ) - 1 ≠ 0 := by
    have : (p : ℂ) ≠ 1 := by exact_mod_cast hp.out.one_lt.ne'
    exact sub_ne_zero.mpr this
  have hu' : ¬(u 0 = u 2 ∧ u 1 = u 2) := fun ⟨a, b⟩ => hnu ⟨a.trans b.symm, b⟩
  have hw' : ¬(w 0 = w 2 ∧ w 1 = w 2) := fun ⟨a, b⟩ => hnw ⟨a.trans b.symm, b⟩
  -- the two Parseval identities
  have P := parseval_char (Bsum u) (Bsum w)
  have Q := parseval_char (Mcount u) (Mcount w)
  set S := ∑ q : {q : ZMod p // q ≠ 0}, Bsum u q.1 * conj (Bsum w q.1) with hS
  set T := ∑ z : {z : ZMod p // z ≠ 0}, Mcount u z.1 * conj (Mcount w z.1) with hT
  set mu := (p : ℂ) - 3 + coinc u with hmu
  set mw := (p : ℂ) - 3 + coinc w with hmw
  -- trivial character
  have hBu : ∑ q, (1 : DirichletCharacter ℂ p) q * Bsum u q = 2 - p * coinc u := by
    rw [one_sum, ← sum_eq_sum_ne, sum_Bsum_ne h6 u hu hu']
  have hBw : ∑ q, (1 : DirichletCharacter ℂ p) q * Bsum w q = 2 - p * coinc w := by
    rw [one_sum, ← sum_eq_sum_ne, sum_Bsum_ne h6 w hw hw']
  have hMu : ∑ z, (1 : DirichletCharacter ℂ p) z * Mcount u z = mu := by
    rw [one_sum, sum_Mcount_ne u hu hnu]
  have hMw : ∑ z, (1 : DirichletCharacter ℂ p) z * Mcount w z = mw := by
    rw [one_sum, sum_Mcount_ne w hw hnw]
  -- nontrivial characters
  set G : DirichletCharacter ℂ p → ℂ := fun χ =>
    (∑ z, χ z * Mcount u z) * conj (∑ z, χ z * Mcount w z) with hG
  have hne : ∀ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ p)),
      (∑ q, χ q * Bsum u q) * conj (∑ q, χ q * Bsum w q) = p * G χ⁻¹ := by
    intro χ hχ
    have hχ' : χ ≠ 1 := by simpa using hχ
    rw [Bhat_ne h6 χ hχ' u hu, Bhat_ne h6 χ hχ' w hw, hG]
    have hg := gs_mul_conj h6 χ hχ'
    simp only [map_mul, map_div₀, map_pow, Complex.conj_natCast]
    have : gs χ ^ 3 / p * (conj (gs χ) ^ 3 / p) = p := by
      rw [div_mul_div_comm, ← mul_pow, hg]
      field_simp
    calc gs χ ^ 3 / ↑p * (∑ z, χ⁻¹ z * Mcount u z) *
          (conj (gs χ) ^ 3 / ↑p * conj (∑ z, χ⁻¹ z * Mcount w z))
        = (gs χ ^ 3 / p * (conj (gs χ) ^ 3 / p)) *
          ((∑ z, χ⁻¹ z * Mcount u z) * conj (∑ z, χ⁻¹ z * Mcount w z)) := by ring
      _ = _ := by rw [this]
  rw [Fintype.sum_eq_add_sum_compl 1, hBu, hBw, Finset.sum_congr rfl hne, ← Finset.mul_sum,
    sum_inv_compl G] at P
  rw [Fintype.sum_eq_add_sum_compl 1] at Q
  simp only [hG] at P
  rw [hMu, hMw] at Q
  -- the centered sum
  have hsum_u : ∑ z : {z : ZMod p // z ≠ 0}, Mcount u z.1 = mu := by
    rw [sum_eq_sum_ne (Mcount u), sum_Mcount_ne u hu hnu]
  have hsum_w : ∑ z : {z : ZMod p // z ≠ 0}, conj (Mcount w z.1) = conj mw := by
    rw [← map_sum, sum_eq_sum_ne (Mcount w), sum_Mcount_ne w hw hnw]
  have hcard : (Fintype.card {z : ZMod p // z ≠ 0} : ℂ) = (p : ℂ) - 1 := by
    rw [Fintype.card_subtype_compl, ZMod.card, Fintype.card_unique]
    push_cast [Nat.cast_sub hp.out.one_le]
    ring
  have hcent : ∑ z : {z : ZMod p // z ≠ 0},
      (Mcount u z.1 - mu / ((p : ℂ) - 1)) * conj (Mcount w z.1 - mw / ((p : ℂ) - 1)) =
      T - mu * conj mw / ((p : ℂ) - 1) := by
    have e : ∀ z : {z : ZMod p // z ≠ 0},
        (Mcount u z.1 - mu / ((p : ℂ) - 1)) * conj (Mcount w z.1 - mw / ((p : ℂ) - 1)) =
        Mcount u z.1 * conj (Mcount w z.1) - Mcount u z.1 * (conj mw / ((p : ℂ) - 1)) -
          mu / ((p : ℂ) - 1) * conj (Mcount w z.1) +
          mu / ((p : ℂ) - 1) * (conj mw / ((p : ℂ) - 1)) := by
      intro z
      simp only [map_sub, map_div₀, map_sub, map_natCast, map_one]
      ring
    rw [Fintype.sum_congr _ _ e]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    rw [hsum_u, hsum_w]
    field_simp
    ring
  rw [hcent]
  -- solve for `S`
  have key : ((p : ℂ) - 1) * S = (2 - p * coinc u) * conj (2 - p * coinc w) +
      p * (((p : ℂ) - 1) * T - mu * conj mw) := by
    rw [← P]
    have hQ' : ∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ p)), G χ =
        ((p : ℂ) - 1) * T - mu * conj mw := by
      rw [hG]
      linear_combination Q
    rw [hG] at hQ'
    rw [hQ']
  field_simp
  linear_combination key

/-! ### The Gram identity for the averaged matrix `Ḡ` -/

/-- `M_v(z)` as a real number. -/
noncomputable def McountR (v : Fin 3 → ZMod p) (z : ZMod p) : ℝ := (Mcount v z).re

/-- `a_v` as a real number. -/
noncomputable def coincR (v : Fin 3 → ZMod p) : ℝ := (coinc v).re

lemma Mcount_eq_ofReal (v : Fin 3 → ZMod p) (z : ZMod p) : Mcount v z = (McountR v z : ℂ) := by
  apply Complex.ext
  · simp [McountR]
  · simp only [Mcount, McountR, Complex.ofReal_im, Complex.im_sum, apply_ite Complex.im,
      Complex.one_im, Complex.zero_im, ite_self, Finset.sum_const_zero]

omit hp in
lemma coinc_eq_ofReal (v : Fin 3 → ZMod p) : coinc v = (coincR v : ℂ) := by
  apply Complex.ext
  · simp [coincR]
  · simp only [coinc, coincR, Complex.ofReal_im, Complex.add_im, apply_ite Complex.im,
      Complex.one_im, Complex.zero_im, ite_self, add_zero]

/-- The centered counts `D_v(z) = M_v(z) − (p − 3 + a_v)/(p − 1)`. -/
noncomputable def Dcount (v : Fin 3 → ZMod p) (z : ZMod p) : ℝ :=
  McountR v z - ((p : ℝ) - 3 + coincR v) / ((p : ℝ) - 1)

/-- `b_v = 2 − p a_v`. -/
noncomputable def bcount (v : Fin 3 → ZMod p) : ℝ := 2 - p * coincR v

lemma vdir_prod_ne (s : ZMod p) (hs0 : s ≠ 0) (hs1 : s ≠ -1) : ∏ i, vdir s i ≠ 0 := by
  simp only [Fin.prod_univ_three, vdir, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, one_mul]
  refine mul_ne_zero hs0 fun h => hs1 ?_
  linear_combination -h

lemma vdir_not_const (h5 : 5 ≤ p) (s : ZMod p) : ¬(vdir s 0 = vdir s 1 ∧ vdir s 1 = vdir s 2) := by
  rintro ⟨h1, h2⟩
  simp only [vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons] at h1 h2
  apply three_ne (p := p) h5
  linear_combination h2 + 2 * h1

/-- **`Ḡ` from cubic counts** (`PhaseDesigns`, Part II, Section 2, equation (1)):
`Ḡ_{uw} = p⁻¹ ∑_{z ≠ 0} D_u(z) D_w(z) + b_u b_w/(p²(p − 1))`. -/
theorem Gbar_eq_counts {ρ : Type*} (h5 : 5 ≤ p) (rowOf : ρ → ZMod p)
    (hrow : ∀ r, rowOf r ≠ 0 ∧ rowOf r ≠ -1) (u w : ρ) :
    Gbar rowOf u w = ((p : ℝ))⁻¹ * ∑ z : {z : ZMod p // z ≠ 0},
        Dcount (vdir (rowOf u)) z.1 * Dcount (vdir (rowOf w)) z.1 +
      bcount (vdir (rowOf u)) * bcount (vdir (rowOf w)) / ((p : ℝ) ^ 2 * ((p : ℝ) - 1)) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have : (p : ℝ) ≠ 1 := by exact_mod_cast hp.out.one_lt.ne'
    exact sub_ne_zero.mpr this
  have hg := gram_identity h5 (vdir (rowOf u)) (vdir (rowOf w))
    (vdir_prod_ne _ (hrow u).1 (hrow u).2) (vdir_prod_ne _ (hrow w).1 (hrow w).2)
    (vdir_not_const h5 _) (vdir_not_const h5 _)
  unfold Gbar
  rw [← Complex.re_sum, hg]
  simp only [Mcount_eq_ofReal, coinc_eq_ofReal, Dcount, bcount]
  have e : ∀ z : {z : ZMod p // z ≠ 0},
      ((McountR (vdir (rowOf u)) z.1 : ℂ) - ((p : ℂ) - 3 + coincR (vdir (rowOf u))) /
          ((p : ℂ) - 1)) *
        conj ((McountR (vdir (rowOf w)) z.1 : ℂ) - ((p : ℂ) - 3 + coincR (vdir (rowOf w))) /
          ((p : ℂ) - 1)) =
      ((((McountR (vdir (rowOf u)) z.1 - ((p : ℝ) - 3 + coincR (vdir (rowOf u))) /
          ((p : ℝ) - 1)) *
        (McountR (vdir (rowOf w)) z.1 - ((p : ℝ) - 3 + coincR (vdir (rowOf w))) /
          ((p : ℝ) - 1))) : ℝ) : ℂ) := by
    intro z
    simp only [map_sub, map_div₀, map_add, Complex.conj_ofReal, map_natCast, map_one,
      map_ofNat]
    push_cast
    ring
  rw [Fintype.sum_congr _ _ e]
  have e2 : (2 - (p : ℂ) * (coincR (vdir (rowOf u)) : ℂ)) *
      conj (2 - (p : ℂ) * (coincR (vdir (rowOf w)) : ℂ)) / ((p : ℂ) - 1) =
      (((2 - p * coincR (vdir (rowOf u))) * (2 - p * coincR (vdir (rowOf w))) /
        ((p : ℝ) - 1) : ℝ) : ℂ) := by
    simp only [map_sub, map_mul, Complex.conj_ofReal, map_natCast, map_ofNat]
    push_cast
    ring
  rw [e2, ← Complex.ofReal_sum]
  rw [show ((p : ℂ) * ((∑ z : {z : ZMod p // z ≠ 0}, (McountR (vdir (rowOf u)) z.1 -
      ((p : ℝ) - 3 + coincR (vdir (rowOf u))) / ((p : ℝ) - 1)) *
        (McountR (vdir (rowOf w)) z.1 - ((p : ℝ) - 3 + coincR (vdir (rowOf w))) /
          ((p : ℝ) - 1)) : ℝ) : ℂ)) = (((p : ℝ) * ∑ z : {z : ZMod p // z ≠ 0},
        (McountR (vdir (rowOf u)) z.1 - ((p : ℝ) - 3 + coincR (vdir (rowOf u))) /
          ((p : ℝ) - 1)) *
        (McountR (vdir (rowOf w)) z.1 - ((p : ℝ) - 3 + coincR (vdir (rowOf w))) /
          ((p : ℝ) - 1)) : ℝ) : ℂ) by push_cast; ring]
  rw [← Complex.ofReal_add, Complex.ofReal_re]
  have key : ∀ X Y : ℝ, ((p : ℝ) ^ 2)⁻¹ * ((p : ℝ) * X + Y / ((p : ℝ) - 1)) =
      ((p : ℝ))⁻¹ * X + Y / ((p : ℝ) ^ 2 * ((p : ℝ) - 1)) := by
    intro X Y
    field_simp
  exact key _ _

/-- The count matrix `p⁻¹ D Dᵀ + b bᵀ/(p²(p − 1))`, which equals `Ḡ` (`Gbar_eq_counts`). -/
noncomputable def Gcount {ρ : Type*} (rowOf : ρ → ZMod p) : Matrix ρ ρ ℝ := fun u w =>
  ((p : ℝ))⁻¹ * ∑ z : {z : ZMod p // z ≠ 0},
      Dcount (vdir (rowOf u)) z.1 * Dcount (vdir (rowOf w)) z.1 +
    bcount (vdir (rowOf u)) * bcount (vdir (rowOf w)) / ((p : ℝ) ^ 2 * ((p : ℝ) - 1))

theorem Gbar_eq_Gcount {ρ : Type*} (h5 : 5 ≤ p) (rowOf : ρ → ZMod p)
    (hrow : ∀ r, rowOf r ≠ 0 ∧ rowOf r ≠ -1) : Gbar rowOf = Gcount rowOf := by
  ext u w
  exact Gbar_eq_counts h5 rowOf hrow u w

open Matrix in
/-- **The conditional theorem with `J Jᵀ = 36 G` reduced to cubic counts.** As
`exists_fiducial_gram`, with the block-form hypothesis now about the explicit count matrix
`p⁻¹ D Dᵀ + b bᵀ/(p²(p − 1))` of `PhaseDesigns`, Part II, Section 2. -/
theorem exists_fiducial_counts {ι κ μ γ : Type*} [Fintype ι] [DecidableEq ι]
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
    (hG : Gcount rowOf = fromBlocks (L + U₀ * C₀ * U₀ᵀ) Bm Bmᵀ D)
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
  exists_fiducial_gram hp4900 hp4 c hc rowOf hrow hcard hcover h hdisp hHess hlin hN L U₀ C₀ Bm D Q
    a b (by rw [Gbar_eq_Gcount (by omega) rowOf hrow, hG]) hab hb hC₀ hL hD hS hH hHK hR

end CliffordOrbit
