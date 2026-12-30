import CliffordOrbit.HessKernel

/-!
# A line meets a level set of `κ` in at most three points

For `κ(a, q) = k a (36 q² − a²)` with `k ≠ 0`, a nonzero value `λ` and a nonzero linear form
`α a + β q`, the set `{κ = λ, α a + β q = μ}` has at most three points (`card_line_level_le`).
On the line, `κ − λ` is a polynomial of degree at most three with constant term `−λ ≠ 0`
(or, on a line `a = a₀`, a nonzero polynomial in `q`).
-/

open Finset Polynomial

namespace CliffordOrbit

open Classical

variable {p : ℕ} [hp : Fact p.Prime]

lemma card_roots_le_of (P : (ZMod p)[X]) (hP : P ≠ 0) (hdeg : P.natDegree ≤ 3) :
    ((univ : Finset (ZMod p)).filter fun a => P.eval a = 0).card ≤ 3 := by
  calc _ ≤ P.roots.toFinset.card := by
        refine card_le_card fun a ha => ?_
        simp only [mem_filter, mem_univ, true_and] at ha
        rw [Multiset.mem_toFinset, mem_roots hP]
        exact ha
    _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := card_roots' P
    _ ≤ 3 := hdeg

/-- **A line meets a level set of `κ` in at most three points.** -/
theorem card_line_level_le (h5 : 5 ≤ p) (k : ZMod p) (hk : k ≠ 0) (lam : ZMod p) (hl : lam ≠ 0)
    (α β μ : ZMod p) (hαβ : α ≠ 0 ∨ β ≠ 0) :
    ((univ : Finset (ZMod p × ZMod p)).filter fun x =>
      k * x.1 * (36 * x.2 ^ 2 - x.1 ^ 2) = lam ∧ α * x.1 + β * x.2 = μ).card ≤ 3 := by
  by_cases hβ : β = 0
  · -- the line is `a = μ/α`
    have hα : α ≠ 0 := hαβ.resolve_right (by simpa using hβ)
    set a₀ := μ / α with ha₀
    set P : (ZMod p)[X] := C (k * a₀ * 36) * X ^ 2 - C (k * a₀ ^ 3 + lam) with hP
    have hP0 : P ≠ 0 := by
      intro h
      by_cases h0 : a₀ = 0
      · have := congrArg (Polynomial.eval 0) h
        simp [hP, h0, hl] at this
      · have := congrArg (fun P => Polynomial.coeff P 2) h
        simp only [hP, coeff_sub, coeff_C_mul_X_pow, coeff_C, if_true, coeff_zero] at this
        norm_num at this
        have h36 : (36 : ZMod p) ≠ 0 := by
          rw [show (36 : ZMod p) = (2 * 3) * (2 * 3) by norm_num]
          exact mul_ne_zero (mul_ne_zero (two_ne h5) (three_ne h5))
            (mul_ne_zero (two_ne h5) (three_ne h5))
        rcases this with (h1 | h1) | h1
        · exact hk h1
        · exact h0 h1
        · exact h36 h1
    have hdeg : P.natDegree ≤ 3 := by
      rw [hP]; compute_degree; norm_num
    calc _ ≤ ((univ : Finset (ZMod p)).filter fun q => P.eval q = 0).card := by
          refine card_le_card_of_injOn (fun x => x.2) (fun x hx => ?_) (fun x hx y hy hxy => ?_)
          · simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hx ⊢
            obtain ⟨h1, h2⟩ := hx
            rw [hβ, zero_mul, add_zero] at h2
            have : x.1 = a₀ := by rw [ha₀]; field_simp; linear_combination h2
            simp only [hP, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
            rw [← this]
            linear_combination h1
          · simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hx hy
            have e1 : x.1 = a₀ := by
              rw [ha₀]; field_simp; have := hx.2; rw [hβ, zero_mul, add_zero] at this
              linear_combination this
            have e2 : y.1 = a₀ := by
              rw [ha₀]; field_simp; have := hy.2; rw [hβ, zero_mul, add_zero] at this
              linear_combination this
            exact Prod.ext (e1.trans e2.symm) hxy
      _ ≤ 3 := card_roots_le_of P hP0 hdeg
  · -- the line is `q = (μ − α a)/β`
    set P : (ZMod p)[X] :=
      C k * X * (C 36 * (C (μ / β) - C (α / β) * X) ^ 2 - X ^ 2) - C lam with hP
    have hP0 : P ≠ 0 := by
      intro h
      have := congrArg (Polynomial.eval 0) h
      simp [hP, hl] at this
    have hdeg : P.natDegree ≤ 3 := by
      rw [hP]; compute_degree
    calc _ ≤ ((univ : Finset (ZMod p)).filter fun a => P.eval a = 0).card := by
          refine card_le_card_of_injOn (fun x => x.1) (fun x hx => ?_) (fun x hx y hy hxy => ?_)
          · simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hx ⊢
            obtain ⟨h1, h2⟩ := hx
            have hq : x.2 = μ / β - α / β * x.1 := by field_simp; linear_combination h2
            simp only [hP, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
            rw [← hq]
            linear_combination h1
          · simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hx hy
            have hqx : x.2 = μ / β - α / β * x.1 := by field_simp; linear_combination hx.2
            have hqy : y.2 = μ / β - α / β * y.1 := by field_simp; linear_combination hy.2
            have : (fun x : ZMod p × ZMod p => x.1) x = (fun x : ZMod p × ZMod p => x.1) y := hxy
            simp only at this
            exact Prod.ext this (by rw [hqx, hqy, this])
      _ ≤ 3 := card_roots_le_of P hP0 hdeg

/-! ### Parseval and the Frobenius norm of a level-set kernel -/

/-- Parseval for the additive characters of `ZMod p`. -/
theorem parseval_full (c : ZMod p → ℂ) :
    ∑ t : ZMod p, Complex.normSq (∑ μ, c μ * psi (t * μ)) = p * ∑ μ, Complex.normSq (c μ) := by
  apply Complex.ofReal_injective
  push_cast
  have e : ∀ t : ZMod p, ((Complex.normSq (∑ μ, c μ * psi (t * μ)) : ℝ) : ℂ) =
      ∑ μ, ∑ μ', c μ * (starRingEnd ℂ) (c μ') * psi (t * (μ - μ')) := fun t => by
    rw [← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun μ' _ => ?_
    rw [map_mul, conj_psi, show t * (μ - μ') = t * μ + -(t * μ') by ring, psi_add]
    ring
  simp_rw [e]
  have hswap : ∀ F : ZMod p → ZMod p → ZMod p → ℂ,
      ∑ t, ∑ μ, ∑ μ', F t μ μ' = ∑ μ, ∑ μ', ∑ t, F t μ μ' := fun F => by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_comm
  rw [hswap]
  have e2 : ∀ μ μ' : ZMod p, ∑ t : ZMod p, c μ * (starRingEnd ℂ) (c μ') * psi (t * (μ - μ')) =
      if μ = μ' then (p : ℂ) * (c μ * (starRingEnd ℂ) (c μ)) else 0 := fun μ μ' => by
    rw [← Finset.mul_sum, sum_psi_mul]
    by_cases h : μ = μ'
    · subst h; simp; ring
    · rw [if_neg (sub_ne_zero.mpr h), if_neg h, mul_zero]
  simp_rw [e2]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun μ _ => by rw [Complex.mul_conj]

/-- A sum over a set meeting every level of `D` in at most three points. -/
theorem sum_normSq_le_three (C : Finset (ZMod p × ZMod p)) (D φ : ZMod p × ZMod p → ZMod p)
    (hC : ∀ μ, (C.filter fun x => D x = μ).card ≤ 3) :
    ∑ t : ZMod p, Complex.normSq (∑ x ∈ C, psi (t * D x + φ x)) ≤ 3 * p * C.card := by
  have e : ∀ t : ZMod p, ∑ x ∈ C, psi (t * D x + φ x) =
      ∑ μ, (∑ x ∈ C.filter fun x => D x = μ, psi (φ x)) * psi (t * μ) := fun t => by
    rw [← Finset.sum_fiberwise C D (fun x => psi (t * D x + φ x))]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(Finset.mem_filter.mp hx).2, psi_add, mul_comm]
  simp_rw [e]
  rw [parseval_full]
  have hb : ∀ μ, Complex.normSq (∑ x ∈ C.filter fun x => D x = μ, psi (φ x)) ≤
      3 * (C.filter fun x => D x = μ).card := fun μ => by
    rw [Complex.normSq_eq_norm_sq]
    have h1 : ‖∑ x ∈ C.filter fun x => D x = μ, psi (φ x)‖ ≤
        (C.filter fun x => D x = μ).card := by
      refine (norm_sum_le _ _).trans ?_
      have hn : ∀ x, ‖psi (φ x)‖ ≤ 1 := fun x => by
        have := normSq_psi (φ x)
        rw [Complex.normSq_eq_norm_sq] at this
        nlinarith [norm_nonneg (psi (φ x))]
      calc ∑ x ∈ C.filter fun x => D x = μ, ‖psi (φ x)‖
          ≤ ∑ x ∈ C.filter fun x => D x = μ, (1 : ℝ) := Finset.sum_le_sum fun x _ => hn x
        _ = _ := by simp
    have h2 : (((C.filter fun x => D x = μ).card : ℕ) : ℝ) ≤ 3 := by exact_mod_cast hC μ
    have h0 : 0 ≤ ‖∑ x ∈ C.filter fun x => D x = μ, psi (φ x)‖ := norm_nonneg _
    nlinarith
  calc (p : ℝ) * ∑ μ, Complex.normSq (∑ x ∈ C.filter fun x => D x = μ, psi (φ x))
      ≤ p * ∑ μ, 3 * ((C.filter fun x => D x = μ).card : ℝ) := by
        gcongr with μ
        exact hb μ
    _ = 3 * p * C.card := by
        rw [← Finset.mul_sum]
        have : ∑ μ, ((C.filter fun x => D x = μ).card : ℝ) = C.card := by
          exact_mod_cast (Finset.card_eq_sum_card_fiberwise (f := D) (t := univ)
            (fun x _ => mem_univ _)).symm
        rw [this]
        ring

/-- **The Frobenius norm of a level-set kernel.** For
`K(t,t') = p⁻¹ ∑_{x : κ(x) ≠ 0, κ(x) + t + u t' = 0} e(t A(x) + t' B(x))` with `u² = 1`, if every level
set `κ = λ ≠ 0` meets each line `A − uB = μ` in at most three points, then `‖K‖_F² ≤ 3p`. -/
theorem frob_level (κf A B : ZMod p × ZMod p → ZMod p) (u : ZMod p) (hu : u * u = 1)
    (hD : ∀ lam : ZMod p, lam ≠ 0 → ∀ μ,
      (((univ : Finset (ZMod p × ZMod p)).filter fun x => κf x = lam).filter
        fun x => A x - u * B x = μ).card ≤ 3) :
    ∑ t : ZMod p, ∑ t' : ZMod p, Complex.normSq ((p : ℂ)⁻¹ * ∑ x : ZMod p × ZMod p,
      if κf x ≠ 0 ∧ κf x + t + u * t' = 0 then psi (t * A x + t' * B x) else 0) ≤ 3 * p := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hpp : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hu0 : u ≠ 0 := fun h => by rw [h, zero_mul] at hu; exact zero_ne_one hu
  -- reparametrize `t' = u (−λ − t)`
  have hre : ∀ t : ZMod p, ∀ F : ZMod p → ℝ, ∑ t', F t' = ∑ lam, F (u * (-lam - t)) := by
    intro t F
    refine (Fintype.sum_bijective (fun lam => u * (-lam - t)) ?_ _ _ fun _ => rfl).symm
    refine Function.Injective.bijective_of_finite fun l l' h => ?_
    have := mul_left_cancel₀ hu0 h
    linear_combination -this
  set C : ZMod p → Finset (ZMod p × ZMod p) := fun lam =>
    (univ : Finset (ZMod p × ZMod p)).filter fun x => κf x ≠ 0 ∧ κf x = lam with hCdef
  have hterm : ∀ t lam : ZMod p, (∑ x : ZMod p × ZMod p,
      if κf x ≠ 0 ∧ κf x + t + u * (u * (-lam - t)) = 0 then
        psi (t * A x + u * (-lam - t) * B x) else 0) =
      ∑ x ∈ C lam, psi (t * (A x - u * B x) + -(u * lam) * B x) := by
    intro t lam
    rw [hCdef, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    have e1 : κf x + t + u * (u * (-lam - t)) = κf x - lam := by linear_combination (-lam - t) * hu
    have e2 : t * A x + u * (-lam - t) * B x = t * (A x - u * B x) + -(u * lam) * B x := by ring
    simp only [e1, e2, sub_eq_zero]
  calc ∑ t : ZMod p, ∑ t' : ZMod p, Complex.normSq ((p : ℂ)⁻¹ * ∑ x : ZMod p × ZMod p,
        if κf x ≠ 0 ∧ κf x + t + u * t' = 0 then psi (t * A x + t' * B x) else 0)
      = ∑ lam : ZMod p, (p : ℝ)⁻¹ ^ 2 * ∑ t : ZMod p,
          Complex.normSq (∑ x ∈ C lam, psi (t * (A x - u * B x) + -(u * lam) * B x)) := by
        rw [Finset.sum_congr rfl fun t _ => hre t _]
        simp_rw [hterm, Complex.normSq_mul, Complex.normSq_inv, Complex.normSq_natCast]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun lam _ => ?_
        rw [Finset.mul_sum, inv_pow]
        exact Finset.sum_congr rfl fun t _ => by rw [sq]
    _ ≤ ∑ lam : ZMod p, (p : ℝ)⁻¹ ^ 2 * (3 * p * (C lam).card) := by
        gcongr with lam
        refine sum_normSq_le_three _ _ _ fun μ => ?_
        by_cases hl : lam = 0
        · refine le_trans (card_le_card (filter_subset _ _)) ?_
          simp [hCdef, hl]
        · refine le_trans (le_of_eq ?_) (hD lam hl μ)
          congr 1
          ext x
          simp only [hCdef, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨h1 ▸ hl, h1⟩, h2⟩
    _ ≤ 3 * p := by
        have hsum : ∑ lam : ZMod p, ((C lam).card : ℝ) ≤ (p : ℝ) ^ 2 := by
          have h1 : ∑ lam : ZMod p, (C lam).card =
              ((univ : Finset (ZMod p × ZMod p)).filter fun x => κf x ≠ 0).card := by
            rw [Finset.card_eq_sum_card_fiberwise (f := κf) (t := univ) (fun x _ => mem_univ _)]
            refine Finset.sum_congr rfl fun lam _ => ?_
            congr 1
            ext x
            simp [hCdef, and_comm, eq_comm]
          have h2 : ((univ : Finset (ZMod p × ZMod p)).filter fun x => κf x ≠ 0).card ≤ p ^ 2 := by
            refine (card_filter_le _ _).trans ?_
            simp [Finset.card_univ, ZMod.card, sq]
          have := h1 ▸ h2
          exact_mod_cast this
        calc ∑ lam : ZMod p, (p : ℝ)⁻¹ ^ 2 * (3 * p * (C lam).card)
            = (p : ℝ)⁻¹ ^ 2 * (3 * p) * ∑ lam : ZMod p, ((C lam).card : ℝ) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ (p : ℝ)⁻¹ ^ 2 * (3 * p) * (p : ℝ) ^ 2 := by gcongr
          _ = 3 * p := by field_simp

end CliffordOrbit
