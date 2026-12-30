import CliffordOrbit.Kernel
import CliffordOrbit.Gram

/-!
# The explicit correction `h₀` of page I3

`Every-Prime.pdf`, page I3, for `p ≡ 3 (mod 4)`. With `q_t = 2t⁴/(3c)` and `λ₀ = −δ m/(12 p)`
(`δ = 4(p − 1)/(p(p + 2))`, `m = p − 1`), put `z_t = λ₀ conj K(2 q_t)` and let `h₀` have real
coordinates `(Re z_t, Im z_t)` in the basis `d_t, i d_t`. Then
* `paperMap_add_Jp_h0`: `F(w_c) + J h₀ = (δ/2) a`, where `a_v` counts the coincidences among the
  entries of the row `v` (so `a = 1` on the repeated row and `0` on every other row);
* `norm_sq_h0`: `‖h₀‖² = δ² m (p − 2)/(144 p)`, so `√p ‖h₀‖ < 1/3` (`sqrt_mul_norm_h0`).
-/

open Finset ComplexConjugate

namespace CliffordOrbit

open Classical

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### Symmetries of `K` -/

lemma char_neg_one_sq (χ : DirichletCharacter ℂ p) : χ (-1) * χ (-1) = 1 := by
  rw [← map_mul, neg_one_mul, neg_neg, map_one]

lemma inv_char_neg_one (χ : DirichletCharacter ℂ p) : χ⁻¹ (-1) = χ (-1) := by
  rw [MulChar.inv_apply', inv_neg, inv_one]

lemma conj_gs_inv (χ : DirichletCharacter ℂ p) : conj (gs χ⁻¹) = χ (-1) * gs χ := by
  unfold gs
  rw [map_sum, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ fun x => ?_
  rw [map_mul, conj_char, inv_inv, conj_psi, Equiv.neg_apply, neg_div]
  have h1 : χ (-x) = χ (-1) * χ x := by rw [← map_mul, neg_one_mul]
  rw [h1, show χ (-1) * (χ (-1) * χ x * psi (-(x / 6))) =
    (χ (-1) * χ (-1)) * (χ x * psi (-(x / 6))) by ring, char_neg_one_sq, one_mul]

lemma conj_acoef_inv (χ : DirichletCharacter ℂ p) : conj (acoef χ⁻¹) = χ (-1) * acoef χ := by
  by_cases hχ : χ = 1
  · subst hχ
    simp [acoef]
  · have hχ' : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ
    simp only [acoef, if_neg hχ, if_neg hχ', map_div₀, map_pow, Complex.conj_natCast, conj_gs_inv]
    have h3 : χ (-1) ^ 3 = χ (-1) := by rw [pow_succ, sq, char_neg_one_sq, one_mul]
    rw [mul_pow, h3, mul_div_assoc]

/-- `conj K(t) = K(−t)`. -/
lemma conj_Kk (t : ZMod p) : conj (Kk t) = Kk (-t) := by
  unfold Kk
  rw [map_mul, map_inv₀, map_sub, Complex.conj_natCast, map_one, map_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv (DirichletCharacter ℂ p)) _ _ fun χ => ?_
  simp only [Equiv.inv_apply, inv_inv]
  have h := conj_acoef_inv χ⁻¹
  rw [inv_inv, inv_char_neg_one] at h
  rw [map_mul, h, conj_char, inv_inv, show -t = -1 * t by ring, map_mul]
  ring

/-- `∑_t K(t) = 0`. -/
lemma sum_Kk : ∑ t : ZMod p, Kk t = 0 := by
  have h := Khat (p := p) 1
  rw [acoef, if_pos rfl] at h
  rw [← h]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ht : t = 0
  · subst ht
    rw [Kk_zero, mul_zero]
  · rw [one_char_apply ht, one_mul]

/-- `M_v(2) = M_v(0)` when the entries of `v` sum to `0` (`t ↦ −t`). -/
lemma Mcount_two (v : Fin 3 → ZMod p) (hsum : v 0 + v 1 + v 2 = 0) :
    Mcount v 2 = Mcount v 0 := by
  unfold Mcount
  refine Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ fun t => ?_
  simp only [Equiv.neg_apply]
  have key : ∏ i, (v i + -t) = 2 * ∏ i, v i - ∏ i, (v i + t) := by
    simp only [Fin.prod_univ_three]
    have : v 2 = -v 0 - v 1 := by linear_combination hsum
    rw [this]
    ring
  rw [key]
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
  · linear_combination -h
  · linear_combination -h

/-! ### The sum `∑_q B_v(q) conj K(2q)` -/

/-- **Page I3**: `∑_{q ≠ 0} B_v(q) conj K(2q) = p² (2 − a_v)/(p − 1)`. -/
theorem sum_Bsum_conj_Kk (h5 : 5 ≤ p) (v : Fin 3 → ZMod p) (hV : ∏ i, v i ≠ 0)
    (hnc : ¬(v 0 = v 1 ∧ v 1 = v 2)) (hsum : v 0 + v 1 + v 2 = 0) :
    ∑ q : {q : ZMod p // q ≠ 0}, Bsum v q.1 * conj (Kk (2 * q.1)) =
      (p : ℂ) ^ 2 * (2 - coinc v) / ((p : ℂ) - 1) := by
  have h6 := six_ne (p := p) h5
  have h2 := two_ne (p := p) h5
  have hm := pm1_ne (p := p)
  rw [sum_eq_sum_ne (fun q => Bsum v q * conj (Kk (2 * q)))]
  simp only [mul_zero, Kk_zero, map_zero, sub_zero]
  set b : ℂ := (2 - p * coinc v) / ((p : ℂ) - 1) with hb
  have hrep : ∀ q : ZMod p, Bsum v q * conj (Kk (2 * q)) =
      b * conj (Kk (2 * q)) + ∑ u, Mcount v u * (Kk (q * u) * conj (Kk (2 * q))) := by
    intro q
    by_cases hq : q = 0
    · subst hq
      simp [Kk_zero]
    · rw [Bsum_kernel h5 v hV hnc hq, add_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      ring
  rw [Finset.sum_congr rfl fun q _ => hrep q, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_comm]
  have hK2 : ∑ q : ZMod p, conj (Kk (2 * q)) = 0 := by
    rw [← map_sum, Fintype.sum_bijective (fun q => 2 * q) (mulLeft_bijective₀ 2 h2) _
      (fun t => Kk t) (fun _ => rfl), sum_Kk, map_zero]
  have hP : ∀ u : ZMod p, ∑ q : ZMod p, Kk (q * u) * conj (Kk (2 * q)) =
      p * ((if u = 2 then 1 else 0) - ((p : ℂ) - 1)⁻¹) +
        (if u = 0 then p * ((p : ℂ) - 1)⁻¹ else 0) := by
    intro u
    by_cases hu : u = 0
    · subst hu
      rw [if_neg (Ne.symm h2), if_pos rfl]
      simp [Kk_zero]
    · rw [if_neg hu, add_zero, ← kernel_parseval h6 hu h2]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [mul_comm q u]
  simp_rw [← Finset.mul_sum, hP]
  have hsplit : ∑ u : ZMod p, Mcount v u * (p * ((if u = 2 then 1 else 0) - ((p : ℂ) - 1)⁻¹) +
      (if u = 0 then p * ((p : ℂ) - 1)⁻¹ else 0)) =
      p * Mcount v 2 - p * ((p : ℂ) - 1)⁻¹ * ∑ u, Mcount v u +
        p * ((p : ℂ) - 1)⁻¹ * Mcount v 0 := by
    have e : ∀ u : ZMod p, Mcount v u * (p * ((if u = 2 then 1 else 0) - ((p : ℂ) - 1)⁻¹) +
        (if u = 0 then p * ((p : ℂ) - 1)⁻¹ else 0)) =
        (if u = 2 then p * Mcount v u else 0) - p * ((p : ℂ) - 1)⁻¹ * Mcount v u +
          (if u = 0 then p * ((p : ℂ) - 1)⁻¹ * Mcount v u else 0) := by
      intro u
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun u _ => e u, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq', ← Finset.mul_sum]
    simp
  rw [hsplit, hK2, mul_zero, zero_add, Mcount_two v hsum, sum_Mcount v hV, Mcount_zero v hnc]
  field_simp
  ring

/-! ### The vector `h₀` -/

/-- Real coordinates `(Re z_t, Im z_t)` in the basis `d_t, i d_t`. -/
noncomputable def ofC (z : {t : ZMod p // t ≠ 0} → ℂ) : EuclideanSpace ℝ (HIdx p) :=
  (EuclideanSpace.equiv (HIdx p) ℝ).symm fun i => (![(z i.1).re, (z i.1).im] : Fin 2 → ℝ) i.2

omit hp in
lemma ofC_apply (z : {t : ZMod p // t ≠ 0} → ℂ) (i : HIdx p) :
    ofC z i = (![(z i.1).re, (z i.1).im] : Fin 2 → ℝ) i.2 := rfl

lemma norm_sq_ofC (z : {t : ZMod p // t ≠ 0} → ℂ) :
    ‖ofC z‖ ^ 2 = ∑ t, Complex.normSq (z t) := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Fin.sum_univ_two, ofC_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs, Complex.normSq_apply]
  ring

open Matrix in
lemma Jp_mulVec_ofC {ρ : Type*} (c : ZMod p) (rowOf : ρ → ZMod p)
    (z : {t : ZMod p // t ≠ 0} → ℂ) (r : ρ) :
    (Jp c rowOf *ᵥ (EuclideanSpace.equiv (HIdx p) ℝ (ofC z))) r =
      6 / (p : ℝ) * ∑ t, (Bsum (vdir (rowOf r)) (2 * t.1 ^ 4 / (3 * c)) * z t).re := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  change Jp c rowOf r (t, 0) * ofC z (t, 0) + Jp c rowOf r (t, 1) * ofC z (t, 1) = _
  simp only [Jp, ofC_apply, amp, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
    Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, zero_sub]
  ring

/-- The phase `δ = 4(p − 1)/(p(p + 2))` of `F(w_c) = δ 1`. -/
noncomputable def δp (p : ℕ) : ℝ := 4 * ((p : ℝ) - 1) / (p * (p + 2))

/-- The coefficients `z_t = λ₀ conj K(2 q_t)`, `λ₀ = −δ m/(12 p)`. -/
noncomputable def zh0 (c : ZMod p) (t : {t : ZMod p // t ≠ 0}) : ℂ :=
  ((-(δp p) * ((p : ℝ) - 1) / (12 * p) : ℝ) : ℂ) * conj (Kk (2 * (2 * t.1 ^ 4 / (3 * c))))

/-- **The explicit correction `h₀`** of page I3. -/
noncomputable def h0 (c : ZMod p) : EuclideanSpace ℝ (HIdx p) := ofC (zh0 c)

lemma Kk_normSq_even (q : ZMod p) : Complex.normSq (Kk (-q)) = Complex.normSq (Kk q) := by
  rw [← conj_Kk, Complex.normSq_conj]

/-- `‖h₀‖² = δ² (p − 1)(p − 2)/(144 p)`. -/
theorem norm_sq_h0 (h5 : 5 ≤ p) (hp4 : p % 4 = 3) (c : ZMod p) (hc : c ≠ 0) :
    ‖h0 c‖ ^ 2 = δp p ^ 2 * ((p : ℝ) - 1) * ((p : ℝ) - 2) / (144 * p) := by
  have h6 := six_ne (p := p) h5
  have h2 := two_ne (p := p) h5
  have h3 := three_ne (p := p) h5
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hpm : (p : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    linarith
  set κ : ZMod p := 2 / (3 * c) with hκ
  have hκ0 : κ ≠ 0 := div_ne_zero h2 (mul_ne_zero h3 hc)
  have hq : ∀ t : ZMod p, 2 * t ^ 4 / (3 * c) = κ * t ^ 4 := fun t => by rw [hκ]; ring
  rw [h0, norm_sq_ofC]
  simp only [zh0, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_conj, hq]
  rw [← Finset.mul_sum, sum_fourth_power hp4 κ hκ0 (fun q => Complex.normSq (Kk (2 * q)))
    (fun q => by simp only [mul_neg, Kk_normSq_even])]
  -- `∑_{q ≠ 0} |K(2q)|² = p (p − 2)/(p − 1)`
  have hPK : ∑ q : {q : ZMod p // q ≠ 0}, Complex.normSq (Kk (2 * q.1)) =
      (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
    apply Complex.ofReal_injective
    push_cast
    have e : ∀ q : ZMod p, (Complex.normSq (Kk (2 * q)) : ℂ) = Kk (2 * q) * conj (Kk (2 * q)) :=
      fun q => (Complex.mul_conj _).symm
    simp_rw [e]
    rw [sum_eq_sum_ne (fun q => Kk (2 * q) * conj (Kk (2 * q))), mul_zero, Kk_zero, zero_mul,
      sub_zero, kernel_parseval h6 h2 h2, if_pos rfl]
    have hm := pm1_ne (p := p)
    field_simp
    ring
  rw [hPK]
  field_simp
  ring

/-- `√p ‖h₀‖ < 1/3`. -/
theorem sqrt_mul_norm_h0 (h5 : 5 ≤ p) (hp4 : p % 4 = 3) (c : ZMod p) (hc : c ≠ 0) :
    √(p : ℝ) * ‖h0 c‖ < 1 / 3 := by
  have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast h5
  have hsq : (√(p : ℝ) * ‖h0 c‖) ^ 2 < (1 / 3) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith), norm_sq_h0 h5 hp4 c hc, δp]
    rw [div_pow, mul_pow]
    rw [show (p : ℝ) * ((4 : ℝ) ^ 2 * ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) + 2)) ^ 2 *
      ((p : ℝ) - 1) * ((p : ℝ) - 2) / (144 * p)) =
      ((p : ℝ) - 1) ^ 3 * ((p : ℝ) - 2) / (9 * (p : ℝ) ^ 2 * ((p : ℝ) + 2) ^ 2) by
        field_simp; ring]
    have hp0 : (0 : ℝ) < p := by linarith
    rw [div_lt_iff₀ (by positivity)]
    have h1 : ((p : ℝ) - 1) ^ 3 * ((p : ℝ) - 2) ≤ ((p : ℝ) - 1) ^ 4 := by
      have : (0 : ℝ) ≤ ((p : ℝ) - 1) ^ 3 := pow_nonneg (by linarith) 3
      nlinarith
    have h2 : ((p : ℝ) - 1) ^ 4 < (p : ℝ) ^ 2 * ((p : ℝ) + 2) ^ 2 := by
      have ha : ((p : ℝ) - 1) ^ 2 < (p : ℝ) * ((p : ℝ) + 2) := by nlinarith
      have hb : (0 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by positivity
      calc ((p : ℝ) - 1) ^ 4 = (((p : ℝ) - 1) ^ 2) ^ 2 := by ring
        _ < ((p : ℝ) * ((p : ℝ) + 2)) ^ 2 := by gcongr
        _ = (p : ℝ) ^ 2 * ((p : ℝ) + 2) ^ 2 := by ring
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq

/-- **`F(w_c) + J h₀ = (δ/2) a`** (page I3): the correction cancels `F(w_c)` on every row except
the repeated one, where half of it is left. -/
theorem paperMap_add_Jp_h0 {ρ : Type*} [Fintype ρ] (h5 : 5 ≤ p) (hp4 : p % 4 = 3) (c : ZMod p)
    (hc : c ≠ 0) (rowOf : ρ → ZMod p) (hrow : ∀ r, rowOf r ≠ 0 ∧ rowOf r ≠ -1) :
    paperMap rowOf (wc c) + Corollary.toE (Jp c rowOf) (h0 c) =
      (EuclideanSpace.equiv ρ ℝ).symm fun r => δp p / 2 * coincR (vdir (rowOf r)) := by
  have h2 := two_ne (p := p) h5
  have h3 := three_ne (p := p) h5
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hpm : (p : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    linarith
  set κ : ZMod p := 2 / (3 * c) with hκ
  have hκ0 : κ ≠ 0 := div_ne_zero h2 (mul_ne_zero h3 hc)
  have hq : ∀ t : ZMod p, 2 * t ^ 4 / (3 * c) = κ * t ^ 4 := fun t => by rw [hκ]; ring
  apply (EuclideanSpace.equiv ρ ℝ).injective
  rw [map_add, paperMap_wc h5 c hc rowOf hrow, Corollary.toE_apply,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  funext r
  rw [Pi.add_apply, h0, Jp_mulVec_ofC]
  set v := vdir (rowOf r) with hv
  have hV : ∏ i, v i ≠ 0 := vdir_prod_ne _ (hrow r).1 (hrow r).2
  have hnc := vdir_not_const h5 (rowOf r)
  have hsum : v 0 + v 1 + v 2 = 0 := by
    simp only [hv, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    ring
  set l0 : ℝ := -(δp p) * ((p : ℝ) - 1) / (12 * p) with hl0
  have e : ∀ t : {t : ZMod p // t ≠ 0}, (Bsum v (2 * t.1 ^ 4 / (3 * c)) * zh0 c t).re =
      l0 * (fun q => (Bsum v q * conj (Kk (2 * q))).re) (κ * t.1 ^ 4) := by
    intro t
    simp only [zh0, hq]
    rw [show Bsum v (κ * t.1 ^ 4) * ((l0 : ℂ) * conj (Kk (2 * (κ * t.1 ^ 4)))) =
      (l0 : ℂ) * (Bsum v (κ * t.1 ^ 4) * conj (Kk (2 * (κ * t.1 ^ 4)))) by ring,
      Complex.re_ofReal_mul]
  rw [Finset.sum_congr rfl fun t _ => e t, ← Finset.mul_sum,
    sum_fourth_power hp4 κ hκ0 (fun q => (Bsum v q * conj (Kk (2 * q))).re) (fun q => by
      simp only
      rw [← conj_Bsum, show 2 * -q = -(2 * q) by ring, ← conj_Kk, ← map_mul, Complex.conj_re])]
  rw [← Complex.re_sum, sum_Bsum_conj_Kk h5 v hV hnc hsum, coinc_eq_ofReal]
  rw [show (p : ℂ) ^ 2 * (2 - (coincR v : ℂ)) / ((p : ℂ) - 1) =
    (((p : ℝ) ^ 2 * (2 - coincR v) / ((p : ℝ) - 1) : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_re, hl0, δp]
  field_simp
  ring

end CliffordOrbit
