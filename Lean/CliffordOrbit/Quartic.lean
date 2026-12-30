import CliffordOrbit.Conditional

/-!
# The quartic state

`Every-Prime.pdf`, page I2: `w_c(j) = p^{-1/2} e(−c j⁴)` and `F(w_c) = δ 1` with
`δ = 4(p − 1)/(p(p + 2))`. Here, for every prime `p ≥ 5`, every `c ≠ 0` and every row
`s ≠ 0, −1`:

* `lineTest_wq`: `R_s(w_c) = (3p − 2)/p²`;
* `paperRow_wq`: `F_v(w_c) = δ`;
* `norm_wc`: `‖w_c‖ = 1`;
* `sqrt_mul_norm_paperMap_wc`: `√p ‖F(w_c)‖ ≤ 1.637` when there are at most `(p + 5)/6` rows.

The proof: write the admissible pairs as `A = J − av/2`, `B = J + av/2` with `J = h1 + qd`,
`d = (1 + 2s, −2 − s, 1 − s)`. The quartic phases combine to `e(3c s(s+1) · a h (36q² − a²))`,
so the sum over `h` leaves `p` exactly when `a = 0` or `q = ±a/6`: `3p − 2` pairs `(a, q)`.
-/

open Finset ComplexConjugate

namespace CliffordOrbit

variable {p : ℕ} [hp : Fact p.Prime]

/-- The second direction spanning `v^⊥` together with `1`. -/
def dd (s : ZMod p) : Fin 3 → ZMod p := ![1 + 2 * s, -2 - s, 1 - s]

/-- `v^⊥ = {h 1 + q d}`, one point for each `(h, q)`. -/
lemma sum_perp (h3 : (3 : ZMod p) ≠ 0) (s : ZMod p) (hs1 : s + 1 ≠ 0)
    (f : (Fin 3 → ZMod p) → ℂ) :
    ∑ J : Fin 3 → ZMod p, (if ∑ i, vdir s i * J i = 0 then f J else 0) =
      ∑ h : ZMod p, ∑ q : ZMod p, f (fun i => h + q * dd s i) := by
  classical
  set φ : ZMod p × ZMod p → (Fin 3 → ZMod p) := fun x i => x.1 + x.2 * dd s i with hφ
  have hinj : Function.Injective φ := by
    rintro ⟨h, q⟩ ⟨h', q'⟩ he
    have e0 := congrFun he 0
    have e1 := congrFun he 1
    simp only [hφ, dd, Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
    have hq : q = q' := by
      have : (q - q') * (3 * (s + 1)) = 0 := by linear_combination e0 - e1
      have := (mul_eq_zero.mp this).resolve_right (mul_ne_zero h3 hs1)
      linear_combination this
    subst hq
    have : h = h' := by linear_combination e0
    rw [this]
  have himage : univ.filter (fun J : Fin 3 → ZMod p => ∑ i, vdir s i * J i = 0) =
      univ.image φ := by
    ext J
    simp only [mem_filter, mem_univ, true_and, mem_image, Prod.exists]
    constructor
    · intro hJ
      simp [Fin.sum_univ_three, vdir] at hJ
      obtain ⟨q, hq⟩ : ∃ q : ZMod p, q * (3 * (s + 1)) = J 0 - J 1 :=
        ⟨(J 0 - J 1) / (3 * (s + 1)), div_mul_cancel₀ _ (mul_ne_zero h3 hs1)⟩
      refine ⟨J 0 - q * (1 + 2 * s), q, ?_⟩
      funext i
      fin_cases i
      · simp [hφ, dd]
      · simp [hφ, dd]
        linear_combination -hq
      · simp [hφ, dd]
        apply mul_left_cancel₀ hs1
        linear_combination hJ - s * hq
    · rintro ⟨h, q, rfl⟩
      simp [hφ, dd, vdir, Fin.sum_univ_three]
      ring
  rw [← Finset.sum_filter, himage, Finset.sum_image (fun x _ y _ hxy => hinj hxy),
    Fintype.sum_prod_type]

/-- The quartic state `w_c(j) = e(−c j⁴)/√p` as a function. -/
noncomputable def wq (c : ZMod p) (j : ZMod p) : ℂ := psi (-c * j ^ 4) / (Real.sqrt p : ℂ)

omit hp in
lemma sqrt_mul_sqrt_p : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = p := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg p)]
  simp

lemma wq_mul_conj (c x y : ZMod p) :
    wq c x * conj (wq c y) = psi (c * (y ^ 4 - x ^ 4)) / p := by
  unfold wq
  rw [map_div₀, conj_psi, Complex.conj_ofReal, div_mul_div_comm, ← psi_add, sqrt_mul_sqrt_p]
  congr 2
  ring

lemma normSq_wq (c j : ZMod p) : Complex.normSq (wq c j) = 1 / p := by
  unfold wq
  rw [Complex.normSq_div, normSq_psi, Complex.normSq_ofReal,
    Real.mul_self_sqrt (Nat.cast_nonneg p)]

lemma massSq_wq (c : ZMod p) : massSq (p := p) (wq c) = 1 := by
  unfold massSq
  simp only [normSq_wq, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  field_simp

/-- The exponent identity: with `J = h1 + qd` and `a = 2u`,
`∑ᵢ (J_i + v_i u)⁴ − (J_i − v_i u)⁴ = 3 s (s+1) · 2u · h (36 q² − 4u²)`. -/
lemma exponent (s h q u : ZMod p) :
    ∑ i, ((h + q * dd s i + vdir s i * u) ^ 4 - (h + q * dd s i - vdir s i * u) ^ 4) =
      3 * s * (s + 1) * (2 * u) * h * (36 * q ^ 2 - (2 * u) ^ 2) := by
  simp only [Fin.sum_univ_three, dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  ring

lemma count_q (h2 : (2 : ZMod p) ≠ 0) (h3 : (3 : ZMod p) ≠ 0) (a : ZMod p) (ha : a ≠ 0) :
    ∑ q : ZMod p, (if 36 * q ^ 2 - a ^ 2 = 0 then (p : ℂ) else 0) = 2 * p := by
  have h6 : (6 : ZMod p) ≠ 0 := by
    have : (6 : ZMod p) = 2 * 3 := by norm_num
    rw [this]; exact mul_ne_zero h2 h3
  have hne : a / 6 ≠ -(a / 6) := by
    intro h
    have : 2 * (a / 6) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact h2 h'
    · exact ha (by simpa [h6] using h')
  have hiff : ∀ q : ZMod p, 36 * q ^ 2 - a ^ 2 = 0 ↔ q = a / 6 ∨ q = -(a / 6) := by
    intro q
    have e : 36 * q ^ 2 - a ^ 2 = 36 * ((q - a / 6) * (q + a / 6)) := by
      field_simp
      ring
    rw [e, mul_eq_zero, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
    have : (36 : ZMod p) ≠ 0 := by
      have : (36 : ZMod p) = 6 * 6 := by norm_num
      rw [this]; exact mul_ne_zero h6 h6
    simp [this]
  have hsplit : ∀ q : ZMod p, (if 36 * q ^ 2 - a ^ 2 = 0 then (p : ℂ) else 0) =
      (if q = a / 6 then (p : ℂ) else 0) + (if q = -(a / 6) then (p : ℂ) else 0) := by
    intro q
    by_cases h1 : q = a / 6
    · have h0 : 36 * q ^ 2 - a ^ 2 = 0 := (hiff q).mpr (Or.inl h1)
      have h1' : q ≠ -(a / 6) := fun h => hne (h1 ▸ h)
      rw [if_pos h0, if_pos h1, if_neg h1', add_zero]
    · by_cases h2' : q = -(a / 6)
      · have h0 : 36 * q ^ 2 - a ^ 2 = 0 := (hiff q).mpr (Or.inr h2')
        rw [if_pos h0, if_neg h1, if_pos h2', zero_add]
      · have h0 : 36 * q ^ 2 - a ^ 2 ≠ 0 := fun h => ((hiff q).mp h).elim h1 h2'
        rw [if_neg h0, if_neg h1, if_neg h2', add_zero]
  simp only [hsplit, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
  ring

/-- **Page I2:** `R_s(w_c) = (3p − 2)/p²` for every row `s ≠ 0, −1` and every `c ≠ 0`. -/
theorem lineTest_wq (h5 : 5 ≤ p) (c : ZMod p) (hc : c ≠ 0) (s : ZMod p) (hs0 : s ≠ 0)
    (hs1 : s ≠ -1) :
    lineTest s (wq c) = (3 * p - 2) / (p : ℂ) ^ 2 := by
  have h2 := two_ne (p := p) h5
  have h3 := three_ne (p := p) h5
  have hs1' : s + 1 ≠ 0 := fun h => hs1 (by linear_combination h)
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [lineTest_eq_V, lineTestV_eq_sum_aJ h2 _ (by simp [vdir])]
  -- the sum over `J ∈ v^⊥` for fixed `a`
  have hinner : ∀ a : ZMod p, (∑ J : Fin 3 → ZMod p, if ∑ i, vdir s i * J i = 0 then
        ∏ i, (wq c (J i - vdir s i * a / 2) * conj (wq c (J i + vdir s i * a / 2))) else 0) =
      ∑ h : ZMod p, ∑ q : ZMod p,
        psi (h * (c * (3 * s * (s + 1) * a * (36 * q ^ 2 - a ^ 2)))) / (p : ℂ) ^ 3 := by
    intro a
    rw [sum_perp h3 s hs1' (fun J => ∏ i, (wq c (J i - vdir s i * a / 2) *
      conj (wq c (J i + vdir s i * a / 2))))]
    refine sum_congr rfl fun h _ => sum_congr rfl fun q _ => ?_
    simp only [wq_mul_conj, Fin.prod_univ_three]
    rw [div_mul_div_comm, div_mul_div_comm, ← psi_add, ← psi_add]
    congr 1
    · congr 1
      simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons]
      field_simp
      ring
    · ring
  refine (sum_congr rfl fun a _ => hinner a).trans ?_
  have hval : ∀ a : ZMod p, (∑ h : ZMod p, ∑ q : ZMod p,
        psi (h * (c * (3 * s * (s + 1) * a * (36 * q ^ 2 - a ^ 2)))) / (p : ℂ) ^ 3) =
      (if a = 0 then (p : ℂ) * p else 2 * p) / (p : ℂ) ^ 3 := by
    intro a
    rw [sum_comm]
    simp_rw [← sum_div, sum_psi_mul]
    congr 1
    split_ifs with ha
    · subst ha
      simp
    · rw [← count_q h2 h3 a ha]
      refine sum_congr rfl fun q _ => ?_
      refine if_congr ?_ rfl rfl
      simp [mul_eq_zero, hc, h3, hs0, hs1', ha]
  refine (sum_congr rfl fun a _ => hval a).trans ?_
  rw [← sum_div]
  have hsplit : ∀ a : ZMod p, (if a = 0 then (p : ℂ) * p else 2 * p) =
      2 * p + (if a = 0 then (p : ℂ) * p - 2 * p else 0) := by
    intro a
    split_ifs <;> ring
  simp_rw [hsplit]
  rw [sum_add_distrib, sum_const, card_univ, ZMod.card, sum_ite_eq', if_pos (mem_univ _),
    nsmul_eq_mul]
  field_simp
  ring

/-- `F_v(w_c) = δ = 4(p − 1)/(p(p + 2))` for every row (page I2). -/
theorem paperRow_wq (h5 : 5 ≤ p) (c : ZMod p) (hc : c ≠ 0) (s : ZMod p) (hs0 : s ≠ 0)
    (hs1 : s ≠ -1) :
    paperRow (vdir s) (wq c) = 4 * ((p : ℂ) - 1) / (p * (p + 2)) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hp2 : (p : ℂ) + 2 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (p + 1))
  rw [paperRow_eq (two_ne h5) _ (by simp [vdir]), ← lineTest_eq_V, lineTest_wq h5 c hc s hs0 hs1,
    massSq_wq]
  simp only [Complex.ofReal_one, one_pow, mul_one]
  field_simp
  ring

/-- The quartic state `w_c` as a vector of `ℂ^p`. -/
noncomputable def wc (c : ZMod p) : EuclideanSpace ℂ (ZMod p) :=
  (EuclideanSpace.equiv (ZMod p) ℂ).symm (wq c)

lemma wc_coe (c : ZMod p) : ((wc c : EuclideanSpace ℂ (ZMod p)) : ZMod p → ℂ) = wq c := rfl

lemma norm_wc (c : ZMod p) : ‖wc c‖ = 1 := by
  have h : massSq (p := p) (wq c) = ‖wc c‖ ^ 2 := massSq_eq_norm_sq (p := p) (wc c)
  rw [massSq_wq] at h
  have h1 : ‖wc c‖ ^ 2 = 1 ^ 2 := by rw [← h]; ring
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp h1

section rows

variable {ρ : Type*} [Fintype ρ]

omit [Fintype ρ] in
/-- `F(w_c) = δ 1`. -/
theorem paperMap_wc (h5 : 5 ≤ p) (c : ZMod p) (hc : c ≠ 0) (rowOf : ρ → ZMod p)
    (hrow : ∀ r, rowOf r ≠ 0 ∧ rowOf r ≠ -1) :
    paperMap rowOf (wc c) =
      (EuclideanSpace.equiv ρ ℝ).symm fun _ => 4 * ((p : ℝ) - 1) / (p * (p + 2)) := by
  unfold paperMap
  congr 1
  funext r
  rw [wc_coe, paperRow_wq h5 c hc _ (hrow r).1 (hrow r).2]
  have e : 4 * ((p : ℂ) - 1) / (p * (p + 2)) = ((4 * ((p : ℝ) - 1) / (p * (p + 2)) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e, Complex.ofReal_re]

/-- `√p ‖F(w_c)‖ ≤ 1.637` with at most `(p + 5)/6` rows (page I7). -/
theorem sqrt_mul_norm_paperMap_wc (h5 : 5 ≤ p) (c : ZMod p) (hc : c ≠ 0) (rowOf : ρ → ZMod p)
    (hrow : ∀ r, rowOf r ≠ 0 ∧ rowOf r ≠ -1) (hcard : 6 * Fintype.card ρ ≤ p + 5) :
    √(p : ℝ) * ‖paperMap rowOf (wc c)‖ ≤ 1637 / 1000 := by
  rw [paperMap_wc h5 c hc rowOf hrow, EuclideanSpace.norm_eq]
  set P : ℝ := (p : ℝ) with hP
  set δ : ℝ := 4 * (P - 1) / (P * (P + 2)) with hδ
  have hsum : ∑ r : ρ, ‖((EuclideanSpace.equiv ρ ℝ).symm fun _ => δ) r‖ ^ 2 =
      (Fintype.card ρ : ℝ) * δ ^ 2 := by
    simp [sq_abs]
  rw [hsum, ← Real.sqrt_mul (by positivity)]
  have hP5 : (5 : ℝ) ≤ P := by rw [hP]; exact_mod_cast h5
  have hk : 6 * (Fintype.card ρ : ℝ) ≤ P + 5 := by rw [hP]; exact_mod_cast hcard
  have hk0 : (0 : ℝ) ≤ Fintype.card ρ := Nat.cast_nonneg _
  have key : P * ((Fintype.card ρ : ℝ) * δ ^ 2) ≤ (1637 / 1000) ^ 2 := by
    have hden : 0 < P * (P + 2) ^ 2 := by positivity
    have e : P * ((Fintype.card ρ : ℝ) * δ ^ 2) =
        16 * (Fintype.card ρ : ℝ) * (P - 1) ^ 2 / (P * (P + 2) ^ 2) := by
      rw [hδ]
      field_simp
      ring
    rw [e, div_le_iff₀ hden]
    have h1 : 16 * (Fintype.card ρ : ℝ) * (P - 1) ^ 2 ≤ 16 / 6 * (P + 5) * (P - 1) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hk (sq_nonneg (P - 1))
      nlinarith
    have h2 : 16 / 6 * (P + 5) * (P - 1) ^ 2 ≤ (1637 / 1000) ^ 2 * (P * (P + 2) ^ 2) := by
      nlinarith [sq_nonneg (P - 1), sq_nonneg P, mul_pos (by linarith : (0 : ℝ) < P)
        (by linarith : (0 : ℝ) < P + 2)]
    linarith
  calc √(P * ((Fintype.card ρ : ℝ) * δ ^ 2)) ≤ √((1637 / 1000) ^ 2) := Real.sqrt_le_sqrt key
    _ = 1637 / 1000 := Real.sqrt_sq (by norm_num)

end rows

/-! ### The conditional theorem at the quartic state -/

open Matrix in
/-- **The conditional theorem at `w = w_c`.** `exists_fiducial_of_transfer_tests` with
`‖w‖ = 1` and `√p ‖F(w)‖ ≤ 1.637` proved: they hold for `w_c` with `c ≠ 0`, when every row is
some `s ≠ 0, −1` and there are at most `(p + 5)/6` rows. -/
theorem exists_fiducial_of_transfer_tests_wc {ι κ μ γ ν : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] [Fintype γ] [DecidableEq γ]
    [Fintype ν]
    (hp4900 : 4900 ≤ p) (c : ZMod p) (hc : c ≠ 0) (rowOf : ι ⊕ μ → ZMod p)
    (hrow : ∀ r, rowOf r ≠ 0 ∧ rowOf r ≠ -1) (hcard : 6 * Fintype.card (ι ⊕ μ) ≤ p + 5)
    (hcover : ∀ s : ZMod p, s ≠ 0 → s ≠ -1 → ∃ r, Relation.ReflTransGen RowStep s (rowOf r))
    (Φ : EuclideanSpace ℝ ν →L[ℝ] EuclideanSpace ℂ (ZMod p)) (hΦ : ‖Φ‖ ≤ 1)
    (h : EuclideanSpace ℝ ν) (hdisp : √(p : ℝ) * ‖h‖ < 1 / 3)
    (J Δ : Matrix (ι ⊕ μ) ν ℝ)
    (hA : fderiv ℝ (fun x => paperMap rowOf (wc c + Φ h + Φ x)) 0 =
      Corollary.toE (J + Δ))
    (hHess : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ ν) (21 / 1000 / √(p : ℝ)),
      ‖fderiv ℝ (fderiv ℝ (fun x => paperMap rowOf (wc c + Φ h + Φ x))) x‖ ≤ 95 * √(p : ℝ))
    (hlin : √(p : ℝ) * ‖paperMap rowOf (wc c) + Corollary.toE J h‖ ≤
      52 / 100 * ‖paperMap rowOf (wc c)‖)
    (hN : √(p : ℝ) * ‖paperMap rowOf (wc c + Φ h) - paperMap rowOf (wc c) -
      Corollary.toE J h‖ ≤ 38 / 100 * ‖paperMap rowOf (wc c)‖)
    (L : Matrix ι ι ℝ) (U₀ : Matrix ι κ ℝ) (C₀ : Matrix κ κ ℝ) (Bm : Matrix ι μ ℝ)
    (D : Matrix μ μ ℝ) (Q : Matrix ι γ ℝ) (a b : ℝ)
    (hG : J * Jᵀ = (36 : ℝ) • fromBlocks (L + U₀ * C₀ * U₀ᵀ) Bm Bmᵀ D)
    (hab : 4 / 25 < a) (hb : b ≠ 0) (hC₀ : C₀ᵀ = C₀)
    (hL : (L - a • 1).PosSemidef) (hD : (D - (4 / 25 : ℝ) • 1).PosDef)
    (hS : (Transfer.Smat L Q a (4 / 25)).PosDef)
    (hH : (Transfer.Hmat L Q (fromCols U₀ (b • Bm)) a (4 / 25)).PosDef)
    (hHK : ((Transfer.Hmat L Q (fromCols U₀ (b • Bm)) a (4 / 25))⁻¹ +
      fromBlocks C₀ 0 0 (-(b ^ 2)⁻¹ • (D - (4 / 25 : ℝ) • 1)⁻¹)).PosDef)
    (hR : ∑ u, ∑ v, (∑ j, Δ u j * Δ v j) ^ 2 ≤ 16 / 625) :
    ∃ z : ZMod p → ℂ, ∑ i, Complex.normSq (z i) = 1 ∧
      ∀ s : ZMod p, s ≠ 0 → s ≠ -1 → lineTest s z = 3 / ((p : ℂ) + 2) :=
  exists_fiducial_of_transfer_tests hp4900 rowOf hcover (wc c) (norm_wc c) Φ hΦ h hdisp J Δ hA
    hHess (sqrt_mul_norm_paperMap_wc (by omega) c hc rowOf hrow hcard) hlin hN L U₀ C₀ Bm D Q a b
    hG hab hb hC₀ hL hD hS hH hHK hR

end CliffordOrbit
