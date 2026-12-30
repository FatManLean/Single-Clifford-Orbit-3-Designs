import CliffordOrbit.GramOff

/-!
# The curvature bound, stage 5: the Hessian at `w_c` has norm `O(√p)`

Rows lie in pairwise distinct classes (`rows_injective`), at most two of them are exceptional
(repeated or isotropic), and every other pair of rows satisfies `distinctCl`. Combined with the
Frobenius bound `3p` on the diagonal and `3p/(p − 1)` off it, `frob_le_gram` bounds each of the
fifteen weighted kernels, and `kernel_cs` turns this into the operator bound.
-/

open Finset ComplexConjugate

namespace CliffordOrbit

open Classical

variable {p : ℕ} [hp : Fact p.Prime]

/-- Two parameters in the same class have the same invariant `T`. -/
lemma Tinv_eq_of_not_distinct {s t : ZMod p} (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) (ht0 : t ≠ 0)
    (ht1 : t + 1 ≠ 0) (h : ¬distinctCl s t) : Tinv s = Tinv t := by
  unfold Tinv
  rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero _ hs0) (pow_ne_zero _ hs1))
    (mul_ne_zero (pow_ne_zero _ ht0) (pow_ne_zero _ ht1))]
  simp only [distinctCl, not_and_or, not_not] at h
  rcases h with h | h | h | h | h | h
  · linear_combination (-(-s^5*t^4 - 2*s^5*t^3 - s^5*t^2 - s^4*t^5 - 5*s^4*t^4 - 7*s^4*t^3 - 3*s^4*t^2 - 2*s^3*t^5 - 7*s^3*t^4 - 8*s^3*t^3 + 3*s^3*t + s^3 - s^2*t^5 - 3*s^2*t^4 + 8*s^2*t^2 + 7*s^2*t + 2*s^2 + 3*s*t^3 + 7*s*t^2 + 5*s*t + s + t^3 + 2*t^2 + t)) * h
  · linear_combination (-(-s^5*t^4 - 2*s^5*t^3 - s^5*t^2 + s^4*t^5 - 3*s^4*t^3 - 2*s^4*t^2 + 2*s^3*t^5 + 3*s^3*t^4 + 2*s^3*t^2 + 3*s^3*t + s^3 + s^2*t^5 + 2*s^2*t^4 - 2*s^2*t^3 + 2*s^2*t + s^2 - 3*s*t^3 - 2*s*t^2 - t^3 - t^2)) * h
  · linear_combination (-(-s^5*t^3 - 2*s^5*t^2 - s^5*t - 3*s^4*t^3 - 7*s^4*t^2 - 5*s^4*t - s^4 + s^3*t^5 + 3*s^3*t^4 - 8*s^3*t^2 - 7*s^3*t - 2*s^3 + 2*s^2*t^5 + 7*s^2*t^4 + 8*s^2*t^3 - 3*s^2*t - s^2 + s*t^5 + 5*s*t^4 + 7*s*t^3 + 3*s*t^2 + t^4 + 2*t^3 + t^2)) * h
  · linear_combination (-(-s^5*t^3 - s^5*t^2 - 2*s^4*t^3 - 3*s^4*t^2 + s^3*t^5 + 2*s^3*t^4 - 2*s^3*t^2 + 2*s^3*t + s^3 + s^2*t^5 + 3*s^2*t^4 + 2*s^2*t^3 + 3*s^2*t + 2*s^2 - 2*s*t^3 - 3*s*t^2 + s - t^3 - 2*t^2 - t)) * h
  · linear_combination (-(-s^5*t^3 - s^5*t^2 - 3*s^4*t^3 - 2*s^4*t^2 + s^3*t^5 + 2*s^3*t^4 - 2*s^3*t^3 + 2*s^3*t + s^3 + 2*s^2*t^5 + 3*s^2*t^4 + 2*s^2*t^2 + 3*s^2*t + s^2 + s*t^5 - 3*s*t^3 - 2*s*t^2 - t^4 - 2*t^3 - t^2)) * h
  · linear_combination (-(-s^5*t^3 - 2*s^5*t^2 - s^5*t - 2*s^4*t^3 - 3*s^4*t^2 + s^4 + s^3*t^5 + 3*s^3*t^4 + 2*s^3*t^3 + 3*s^3*t + 2*s^3 + s^2*t^5 + 2*s^2*t^4 - 2*s^2*t^2 + 2*s^2*t + s^2 - 2*s*t^3 - 3*s*t^2 - t^3 - t^2)) * h

/-- Rows in different classes satisfy `distinctCl`. -/
lemma distinctCl_of_Tinv_ne {s t : ZMod p} (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) (ht0 : t ≠ 0)
    (ht1 : t + 1 ≠ 0) (h : Tinv s ≠ Tinv t) : distinctCl s t := by
  by_contra h'
  exact h (Tinv_eq_of_not_distinct hs0 hs1 ht0 ht1 h')

section rows

variable {ρ : Type*} [Fintype ρ]

/-- **Rows lie in pairwise distinct classes.** -/
theorem rows_injective (h5 : 5 ≤ p) (rowOf : ρ → ZMod p)
    (hcover : ∀ s : ZMod p, s ≠ 0 → s ≠ -1 → ∃ r, Relation.ReflTransGen RowStep s (rowOf r))
    (hcard : 6 * Fintype.card ρ ≤ p + 5) :
    Function.Injective (fun r => Tinv (rowOf r)) := by
  by_contra hni
  have h2 := two_ne (p := p) h5
  set img := (univ : Finset ρ).image (fun r => Tinv (rowOf r)) with himgdef
  have hlt : img.card < Fintype.card ρ := by
    rw [← Finset.card_univ]
    refine lt_of_le_of_ne Finset.card_image_le fun h => hni ?_
    rw [himgdef, Finset.card_image_iff] at h
    exact fun a b hab => h (mem_coe.mpr (mem_univ a)) (mem_coe.mpr (mem_univ b)) hab
  have h1ne : (1 : ZMod p) ≠ -1 := fun h => h2 (by linear_combination h)
  have hT1 : Tinv 1 ∈ img := by
    obtain ⟨r, hr⟩ := hcover 1 one_ne_zero h1ne
    exact mem_image.mpr ⟨r, mem_univ _, Tinv_of_reflTransGen hr one_ne_zero h1ne⟩
  set S := (univ : Finset (ZMod p)).filter fun s => s ≠ 0 ∧ s ≠ -1 with hS
  set fib := fun c : ZMod p =>
    (univ : Finset (ZMod p)).filter fun s => s ≠ 0 ∧ s ≠ -1 ∧ Tinv s = c with hfib
  have hSsub : S ⊆ img.biUnion fib := by
    intro s hs
    simp only [hS, mem_filter, mem_univ, true_and] at hs
    obtain ⟨r, hr⟩ := hcover s hs.1 hs.2
    refine mem_biUnion.mpr ⟨Tinv (rowOf r), mem_image.mpr ⟨r, mem_univ _, rfl⟩, ?_⟩
    simp [hfib, hs.1, hs.2, (Tinv_of_reflTransGen hr hs.1 hs.2).symm]
  have hScard : S.card = p - 2 := by
    have : S = (univ.erase 0).erase (-1) := by
      ext s
      simp [hS, and_comm]
    rw [this, card_erase_of_mem, card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
    · omega
    · simp only [mem_erase, mem_univ, and_true]
      exact neg_ne_zero.mpr one_ne_zero
  have hbound : p - 2 ≤ 3 + 6 * (img.card - 1) := by
    rw [← hScard]
    calc S.card ≤ (img.biUnion fib).card := card_le_card hSsub
      _ ≤ ∑ c ∈ img, (fib c).card := card_biUnion_le
      _ = (fib (Tinv 1)).card + ∑ c ∈ img.erase (Tinv 1), (fib c).card :=
          (Finset.add_sum_erase _ _ hT1).symm
      _ ≤ 3 + ∑ c ∈ img.erase (Tinv 1), 6 :=
          add_le_add (card_fiber_one_le h5) (sum_le_sum fun c _ => card_fiber_le c)
      _ = 3 + 6 * (img.card - 1) := by
          rw [sum_const, card_erase_of_mem hT1, smul_eq_mul, mul_comm]
  have hp2 : 2 ≤ p := hp.out.two_le
  have hpos : 1 ≤ img.card := card_pos.mpr ⟨_, hT1⟩
  omega

/-- The exceptional rows: repeated or isotropic. -/
noncomputable def excRows (rowOf : ρ → ZMod p) : Finset ρ :=
  (univ : Finset ρ).filter fun r => Tinv (rowOf r) = Tinv 1 ∨ Tinv (rowOf r) = 0

/-- **At most two rows are exceptional.** -/
theorem card_excRows_le (h5 : 5 ≤ p) (rowOf : ρ → ZMod p)
    (hcover : ∀ s : ZMod p, s ≠ 0 → s ≠ -1 → ∃ r, Relation.ReflTransGen RowStep s (rowOf r))
    (hcard : 6 * Fintype.card ρ ≤ p + 5) : (excRows rowOf).card ≤ 2 := by
  have hinj := rows_injective h5 rowOf hcover hcard
  calc (excRows rowOf).card ≤ ({Tinv 1, 0} : Finset (ZMod p)).card :=
        card_le_card_of_injOn (fun r => Tinv (rowOf r))
          (fun r hr => by
            simp only [excRows, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hr
            rcases hr with h | h <;> simp [h])
          (fun a _ b _ hab => hinj hab)
    _ ≤ 2 := card_le_two

end rows

/-- A row off the repeated and isotropic classes satisfies `regRow`. -/
lemma regRow_of (h5 : 5 ≤ p) {t : ZMod p} (ht0 : t ≠ 0) (htm : t ≠ -1) (hT1 : Tinv t ≠ Tinv 1)
    (hT0 : Tinv t ≠ 0) : regRow t := by
  have ht1 : t + 1 ≠ 0 := fun h => htm (by linear_combination h)
  have hiff := Tinv_eq_one_iff h5 ht0 htm
  refine ⟨ht0, ht1, fun h => hT1 (hiff.mpr (Or.inl h)), fun h => hT1 (hiff.mpr (Or.inr (Or.inl h))),
    fun h => hT1 (hiff.mpr (Or.inr (Or.inr h))), fun h => hT0 ?_⟩
  unfold Tinv
  rw [show t ^ 2 + t + 1 = 0 from h]
  simp

/-! ### A family of kernels with an almost diagonal Gram matrix -/

section family

variable {ρ : Type*} [Fintype ρ]

/-- **Weighted Frobenius bound** for a family whose Gram matrix, off an exceptional set `E`, has
diagonal at most `3p` and off-diagonal entries at most `3p/(p − 1)`. -/
theorem frob_family (E : Finset ρ) (K : ρ → ZMod p → ZMod p → ℂ)
    (hcard : 6 * Fintype.card ρ ≤ p + 5)
    (hdiag : ∀ r, r ∉ E → ∑ t, ∑ t', Complex.normSq (K r t t') ≤ 3 * p)
    (hoff : ∀ r, r ∉ E → ∀ r', r' ∉ E → r ≠ r' →
      |(∑ t, ∑ t', K r t t' * conj (K r' t t')).re| ≤ 3 * p / ((p : ℝ) - 1))
    (g : ρ → ℝ) :
    ∑ t, ∑ t', Complex.normSq (∑ r ∈ (univ : Finset ρ).filter (· ∉ E), (g r : ℂ) * K r t t') ≤
      7 * p / 2 * ∑ r, g r ^ 2 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hpm : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  set K' : ρ → ZMod p × ZMod p → ℂ := fun v k => if v ∈ E then 0 else K v k.1 k.2 with hK'
  have hC : ∀ v, ∑ v', |(∑ k, K' v k * conj (K' v' k)).re| ≤ 7 * p / 2 := by
    intro v
    by_cases hv : v ∈ E
    · have : ∀ v', |(∑ k, K' v k * conj (K' v' k)).re| = 0 := fun v' => by simp [hK', hv]
      simp only [this, Finset.sum_const_zero]
      positivity
    have hterm : ∀ v', |(∑ k, K' v k * conj (K' v' k)).re| =
        if v' ∈ E then 0 else |(∑ t, ∑ t', K v t t' * conj (K v' t t')).re| := by
      intro v'
      by_cases hv' : v' ∈ E
      · simp [hK', hv']
      · simp only [hK', hv, hv', if_false, Fintype.sum_prod_type]
    rw [← Finset.add_sum_erase _ _ (mem_univ v)]
    have hd : |(∑ k, K' v k * conj (K' v k)).re| ≤ 3 * p := by
      rw [hterm, if_neg hv]
      have e : (∑ t, ∑ t', K v t t' * conj (K v t t')).re = ∑ t, ∑ t', Complex.normSq (K v t t') := by
        simp_rw [Complex.mul_conj, Complex.re_sum, Complex.ofReal_re]
      rw [e, abs_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Complex.normSq_nonneg _)]
      exact hdiag v hv
    have ho : ∑ v' ∈ univ.erase v, |(∑ k, K' v k * conj (K' v' k)).re| ≤
        ∑ _v' ∈ univ.erase v, 3 * p / ((p : ℝ) - 1) := by
      refine Finset.sum_le_sum fun v' hv' => ?_
      rw [hterm]
      split_ifs with h
      · positivity
      · exact hoff v hv v' h (Finset.ne_of_mem_erase hv').symm
    have hn : (((univ : Finset ρ).erase v).card : ℝ) * (3 * p / ((p : ℝ) - 1)) ≤ p / 2 := by
      rw [card_erase_of_mem (mem_univ v), card_univ]
      have h1 : 1 ≤ Fintype.card ρ := Fintype.card_pos_iff.mpr ⟨v⟩
      have h6 : (6 : ℝ) * ((Fintype.card ρ - 1 : ℕ) : ℝ) ≤ (p : ℝ) - 1 := by
        rw [Nat.cast_sub h1]; push_cast
        have : (6 : ℝ) * Fintype.card ρ ≤ p + 5 := by exact_mod_cast hcard
        linarith
      rw [mul_div_assoc', div_le_div_iff₀ hpm (by norm_num)]
      have hp0 : (0 : ℝ) ≤ p := by positivity
      nlinarith
    calc _ ≤ 3 * p + ∑ _v' ∈ univ.erase v, 3 * p / ((p : ℝ) - 1) := add_le_add hd ho
      _ = 3 * p + (((univ : Finset ρ).erase v).card : ℝ) * (3 * p / ((p : ℝ) - 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 7 * p / 2 := by linarith
  have key := frob_le_gram K' g (7 * p / 2) hC
  refine le_trans (le_of_eq ?_) key
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : r ∈ E <;> simp [hK', hr]

/-- **The weighted form bound** for a family of kernels and a linear form `Q` bounded by the
Frobenius norm. -/
theorem weighted_form_bound (E : Finset ρ) (hE : E.card ≤ 2) (K : ρ → ZMod p → ZMod p → ℂ)
    (hcard : 6 * Fintype.card ρ ≤ p + 5)
    (hdiag : ∀ r, ∑ t, ∑ t', Complex.normSq (K r t t') ≤ 3 * p)
    (hoff : ∀ r, r ∉ E → ∀ r', r' ∉ E → r ≠ r' →
      |(∑ t, ∑ t', K r t t' * conj (K r' t t')).re| ≤ 3 * p / ((p : ℝ) - 1))
    (Q : (ZMod p → ZMod p → ℂ) → ℂ) (N : ℝ) (hN : 0 ≤ N)
    (hQ : ∀ L, ‖Q L‖ ≤ √(∑ t, ∑ t', Complex.normSq (L t t')) * N)
    (hlin : ∀ (c : ρ → ℂ) (S : Finset ρ),
      Q (fun t t' => ∑ r ∈ S, c r * K r t t') = ∑ r ∈ S, c r * Q (K r))
    (g : ρ → ℝ) :
    |∑ r, g r * (Q (K r)).re| ≤ (√(7 * p / 2) + √(6 * p)) * √(∑ r, g r ^ 2) * N := by
  set R := (univ : Finset ρ).filter (· ∉ E)
  set G := √(∑ r, g r ^ 2)
  have hsplit : ∑ r, g r * (Q (K r)).re =
      (Q (fun t t' => ∑ r ∈ R, (g r : ℂ) * K r t t')).re +
        (Q (fun t t' => ∑ r ∈ univ.filter (· ∈ E), (g r : ℂ) * K r t t')).re := by
    rw [hlin, hlin, Complex.re_sum, Complex.re_sum]
    simp only [Complex.re_ofReal_mul]
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : r ∈ E <;> simp [hr]
  rw [hsplit]
  -- the regular rows
  have h1 : |(Q (fun t t' => ∑ r ∈ R, (g r : ℂ) * K r t t')).re| ≤ √(7 * p / 2) * G * N := by
    refine (Complex.abs_re_le_norm _).trans ((hQ _).trans ?_)
    gcongr
    rw [show √(7 * (p : ℝ) / 2) * G = √(7 * p / 2 * ∑ r, g r ^ 2) by
      rw [Real.sqrt_mul (by positivity)]]
    exact Real.sqrt_le_sqrt (frob_family E K hcard (fun r _ => hdiag r) hoff g)
  -- the exceptional rows
  have h2 : |(Q (fun t t' => ∑ r ∈ univ.filter (· ∈ E), (g r : ℂ) * K r t t')).re| ≤
      √(6 * p) * G * N := by
    rw [hlin]
    refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    have hQK : ∀ r, ‖(g r : ℂ) * Q (K r)‖ ≤ |g r| * (√(3 * p) * N) := fun r => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      gcongr
      exact (hQ _).trans (by gcongr; exact hdiag r)
    refine (Finset.sum_le_sum fun r _ => hQK r).trans ?_
    rw [← Finset.sum_mul]
    have hEf : (univ.filter (· ∈ E) : Finset ρ) = E := by ext r; simp
    rw [hEf]
    have hcs : (∑ r ∈ E, |g r|) ^ 2 ≤ 2 * G ^ 2 := by
      have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq E (fun r => |g r|) (fun _ => (1 : ℝ))
      simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at hcs0
      refine hcs0.trans ?_
      rw [Real.sq_sqrt (by positivity)]
      have : ∑ r ∈ E, |g r| ^ 2 ≤ ∑ r, g r ^ 2 := by
        simp_rw [sq_abs]
        exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
      have hc : (E.card : ℝ) ≤ 2 := by exact_mod_cast hE
      nlinarith [Finset.sum_nonneg (fun r (_ : r ∈ E) => sq_nonneg (|g r|))]
    have hG : 0 ≤ G := Real.sqrt_nonneg _
    have hsum : ∑ r ∈ E, |g r| ≤ √2 * G := by
      rw [← Real.sqrt_sq (Finset.sum_nonneg fun r _ => abs_nonneg (g r)),
        ← Real.sqrt_sq hG, ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt hcs
    calc (∑ r ∈ E, |g r|) * (√(3 * p) * N) ≤ √2 * G * (√(3 * p) * N) := by gcongr
      _ = √(6 * p) * G * N := by
        have e6 : √(6 * (p : ℝ)) = √2 * √(3 * p) := by
          rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
        rw [e6]; ring
  calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
    _ ≤ √(7 * p / 2) * G * N + √(6 * p) * G * N := add_le_add h1 h2
    _ = _ := by ring

end family

/-! ### The three kinds of kernel as level-set kernels -/

section kinds

variable {c s : ZMod p}

lemma MkerN_eq_lkern (c s : ZMod p) (i j : Fin 3) (t t' : ZMod p) :
    MkerN c s i j t t' = lkern (fun x => kap c s x.1 x.2) (fun x => Xpos s i x.1 x.2)
      (fun x => -Ypos s j x.1 x.2) (-1) t t' := by
  unfold MkerN lkern
  rw [sum_prod_eq]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  exact if_congr (by rw [neg_one_mul, ← sub_eq_add_neg]) (by ring_nf) rfl

lemma SkerN_eq_lkern (c s : ZMod p) (i j : Fin 3) (t t' : ZMod p) :
    SkerN c s i j t t' = lkern (fun x => kap c s x.1 x.2) (fun x => Xpos s i x.1 x.2)
      (fun x => Xpos s j x.1 x.2) 1 t t' := by
  unfold SkerN lkern
  rw [sum_prod_eq]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  exact if_congr (by rw [one_mul]) rfl rfl

lemma Sker'N_eq_lkern (c s : ZMod p) (i j : Fin 3) (t t' : ZMod p) :
    Sker'N c s i j t t' = lkern (fun x => -kap c s x.1 x.2) (fun x => -Ypos s i x.1 x.2)
      (fun x => -Ypos s j x.1 x.2) 1 t t' := by
  unfold Sker'N lkern
  rw [sum_prod_eq]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  exact if_congr ⟨fun ⟨h1, h2⟩ => ⟨neg_ne_zero.mpr h1, by linear_combination -h2⟩,
    fun ⟨h1, h2⟩ => ⟨neg_ne_zero.mp h1, by linear_combination -h2⟩⟩ (by ring_nf) rfl

lemma kap_smul (c s l : ZMod p) (x : ZMod p × ZMod p) :
    kap c s (l • x).1 (l • x).2 = l ^ 3 * kap c s x.1 x.2 := by
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, kap]; ring

lemma Xpos_smul (s l : ZMod p) (k : Fin 3) (x : ZMod p × ZMod p) :
    Xpos s k (l • x).1 (l • x).2 = l * Xpos s k x.1 x.2 := by
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Xpos]; ring

lemma Ypos_smul (s l : ZMod p) (k : Fin 3) (x : ZMod p × ZMod p) :
    Ypos s k (l • x).1 (l • x).2 = l * Ypos s k x.1 x.2 := by
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Ypos]; ring

lemma lineM (h5 : 5 ≤ p) (hc : c ≠ 0) (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) (i j : Fin 3) :
    ∀ lam : ZMod p, lam ≠ 0 → ∀ μ,
      (((univ : Finset (ZMod p × ZMod p)).filter fun x => kap c s x.1 x.2 = lam).filter
        fun x => Xpos s i x.1 x.2 - -1 * -Ypos s j x.1 x.2 = μ).card ≤ 3 := by
  have h3 := three_ne (p := p) h5
  have hk : c * 3 * s * (s + 1) ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hc h3) hs0) hs1
  intro lam hl μ
  refine le_trans (card_le_card fun x hx => ?_)
    (card_line_level_le h5 _ hk lam hl (-(vdir s i + vdir s j) / 2) (dd s i - dd s j) μ ?_)
  · simp only [mem_filter, mem_univ, true_and] at hx ⊢
    obtain ⟨h1, h2'⟩ := hx
    refine ⟨by rw [← h1, kap_eq_k], ?_⟩
    rw [← h2']; unfold Xpos Ypos; ring
  · by_cases hij : i = j
    · subst hij
      left
      have h2 := two_ne (p := p) h5
      rw [show -(vdir s i + vdir s i) / 2 = -vdir s i by field_simp; ring]
      exact neg_ne_zero.mpr (vdir_ne hs0 hs1 i)
    · exact Or.inr (dd_sub_ne h5 hs0 hs1 hij)

lemma lineS (h5 : 5 ≤ p) (hc : c ≠ 0) (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) {i j : Fin 3}
    (hij : i ≠ j) : ∀ lam : ZMod p, lam ≠ 0 → ∀ μ,
      (((univ : Finset (ZMod p × ZMod p)).filter fun x => kap c s x.1 x.2 = lam).filter
        fun x => Xpos s i x.1 x.2 - 1 * Xpos s j x.1 x.2 = μ).card ≤ 3 := by
  have h3 := three_ne (p := p) h5
  have hk : c * 3 * s * (s + 1) ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hc h3) hs0) hs1
  intro lam hl μ
  refine le_trans (card_le_card fun x hx => ?_)
    (card_line_level_le h5 _ hk lam hl (-(vdir s i - vdir s j) / 2) (dd s i - dd s j) μ
      (Or.inr (dd_sub_ne h5 hs0 hs1 hij)))
  simp only [mem_filter, mem_univ, true_and] at hx ⊢
  obtain ⟨h1, h2'⟩ := hx
  refine ⟨by rw [← h1, kap_eq_k], ?_⟩
  rw [← h2']; unfold Xpos; ring

lemma lineS' (h5 : 5 ≤ p) (hc : c ≠ 0) (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) {i j : Fin 3}
    (hij : i ≠ j) : ∀ lam : ZMod p, lam ≠ 0 → ∀ μ,
      (((univ : Finset (ZMod p × ZMod p)).filter fun x => -kap c s x.1 x.2 = lam).filter
        fun x => -Ypos s i x.1 x.2 - 1 * -Ypos s j x.1 x.2 = μ).card ≤ 3 := by
  have h3 := three_ne (p := p) h5
  have hk : -(c * 3 * s * (s + 1)) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero hc h3) hs0) hs1)
  intro lam hl μ
  refine le_trans (card_le_card fun x hx => ?_)
    (card_line_level_le h5 _ hk lam hl (-(vdir s i - vdir s j) / 2) (-(dd s i - dd s j)) μ
      (Or.inr (neg_ne_zero.mpr (dd_sub_ne h5 hs0 hs1 hij))))
  simp only [mem_filter, mem_univ, true_and] at hx ⊢
  obtain ⟨h1, h2'⟩ := hx
  refine ⟨by rw [← h1, kap_eq_k]; ring, ?_⟩
  rw [← h2']; unfold Ypos; ring

end kinds

/-! ### Gram entries of the three kinds -/

section gram

variable {c s t : ZMod p}

theorem gram_MkerN (hp4 : p % 4 = 3) (h5 : 5 ≤ p) (hc : c ≠ 0) (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0)
    (ht : regRow t) (hd : distinctCl s t) (i j : Fin 3) :
    |(∑ t1, ∑ t2, MkerN c s i j t1 t2 * conj (MkerN c t i j t1 t2)).re| ≤
      3 * p / ((p : ℝ) - 1) := by
  simp only [MkerN_eq_lkern]
  have hZ : (((univ : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p))).filter
      (gcond (fun x => kap c s x.1 x.2) (fun x => Xpos s i x.1 x.2) (fun x => -Ypos s j x.1 x.2)
        (fun x => kap c t x.1 x.2) (fun x => Xpos t i x.1 x.2) (fun x => -Ypos t j x.1 x.2)
        (-1))).filter fun y => (fun x => -Ypos s j x.1 x.2) y.1 -
          (fun x => -Ypos t j x.1 x.2) y.2 = 0).card ≤ 3 * p := by
    match i, j with
    | 0, 0 => exact Z_M_00 h5 hc hs0 hs1 ht hd
    | 0, 1 => exact Z_M_01 h5 hc hs0 hs1 ht hd
    | 0, 2 => exact Z_M_02 h5 hc hs0 hs1 ht hd
    | 1, 0 => exact Z_M_10 h5 hc hs0 hs1 ht hd
    | 1, 1 => exact Z_M_11 h5 hc hs0 hs1 ht hd
    | 1, 2 => exact Z_M_12 h5 hc hs0 hs1 ht hd
    | 2, 0 => exact Z_M_20 h5 hc hs0 hs1 ht hd
    | 2, 1 => exact Z_M_21 h5 hc hs0 hs1 ht hd
    | 2, 2 => exact Z_M_22 h5 hc hs0 hs1 ht hd
  exact abs_re_gram_le hp4 _ _ _ _ _ _ (-1) (by ring) (fun l x => kap_smul c s l x)
    (fun l x => kap_smul c t l x) (fun l x => Xpos_smul s l i x) (fun l x => Xpos_smul t l i x)
    (fun l x => by simp only [Ypos_smul]; ring) (fun l x => by simp only [Ypos_smul]; ring)
    (lineM h5 hc ht.1 ht.2.1 i j) hZ

theorem gram_SkerN (hp4 : p % 4 = 3) (h5 : 5 ≤ p) (hc : c ≠ 0) (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0)
    (ht : regRow t) (hd : distinctCl s t) {i j : Fin 3}
    (hij : (i, j) = (0, 1) ∨ (i, j) = (0, 2) ∨ (i, j) = (1, 2)) :
    |(∑ t1, ∑ t2, SkerN c s i j t1 t2 * conj (SkerN c t i j t1 t2)).re| ≤
      3 * p / ((p : ℝ) - 1) := by
  simp only [SkerN_eq_lkern]
  have hne : i ≠ j := by rcases hij with h | h | h <;> simp only [Prod.mk.injEq] at h <;>
    rw [h.1, h.2] <;> decide
  have hZ : (((univ : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p))).filter
      (gcond (fun x => kap c s x.1 x.2) (fun x => Xpos s i x.1 x.2) (fun x => Xpos s j x.1 x.2)
        (fun x => kap c t x.1 x.2) (fun x => Xpos t i x.1 x.2) (fun x => Xpos t j x.1 x.2)
        1)).filter fun y => (fun x => Xpos s j x.1 x.2) y.1 -
          (fun x => Xpos t j x.1 x.2) y.2 = 0).card ≤ 3 * p := by
    rcases hij with h | h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
    · exact Z_S_01 h5 hc hs0 hs1 ht hd
    · exact Z_S_02 h5 hc hs0 hs1 ht hd
    · exact Z_S_12 h5 hc hs0 hs1 ht hd
  exact abs_re_gram_le hp4 _ _ _ _ _ _ 1 (by ring) (fun l x => kap_smul c s l x)
    (fun l x => kap_smul c t l x) (fun l x => Xpos_smul s l i x) (fun l x => Xpos_smul t l i x)
    (fun l x => Xpos_smul s l j x) (fun l x => Xpos_smul t l j x)
    (lineS h5 hc ht.1 ht.2.1 hne) hZ

theorem gram_Sker'N (hp4 : p % 4 = 3) (h5 : 5 ≤ p) (hc : c ≠ 0) (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0)
    (ht : regRow t) (hd : distinctCl s t) {i j : Fin 3}
    (hij : (i, j) = (0, 1) ∨ (i, j) = (0, 2) ∨ (i, j) = (1, 2)) :
    |(∑ t1, ∑ t2, Sker'N c s i j t1 t2 * conj (Sker'N c t i j t1 t2)).re| ≤
      3 * p / ((p : ℝ) - 1) := by
  simp only [Sker'N_eq_lkern]
  have hne : i ≠ j := by rcases hij with h | h | h <;> simp only [Prod.mk.injEq] at h <;>
    rw [h.1, h.2] <;> decide
  have hZ : (((univ : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p))).filter
      (gcond (fun x => -kap c s x.1 x.2) (fun x => -Ypos s i x.1 x.2) (fun x => -Ypos s j x.1 x.2)
        (fun x => -kap c t x.1 x.2) (fun x => -Ypos t i x.1 x.2) (fun x => -Ypos t j x.1 x.2)
        1)).filter fun y => (fun x => -Ypos s j x.1 x.2) y.1 -
          (fun x => -Ypos t j x.1 x.2) y.2 = 0).card ≤ 3 * p := by
    rcases hij with h | h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
    · exact Z_Sp_01 h5 hc hs0 hs1 ht hd
    · exact Z_Sp_02 h5 hc hs0 hs1 ht hd
    · exact Z_Sp_12 h5 hc hs0 hs1 ht hd
  exact abs_re_gram_le hp4 _ _ _ _ _ _ 1 (by ring)
    (fun l x => by simp only [kap_smul]; ring) (fun l x => by simp only [kap_smul]; ring)
    (fun l x => by simp only [Ypos_smul]; ring) (fun l x => by simp only [Ypos_smul]; ring)
    (fun l x => by simp only [Ypos_smul]; ring) (fun l x => by simp only [Ypos_smul]; ring)
    (lineS' h5 hc ht.1 ht.2.1 hne) hZ

end gram

/-! ### Quadratic forms bounded by the Frobenius norm -/

/-- `∑ a_t b_{t'} L(t, t')`. -/
noncomputable def qGen (a b : ZMod p → ℂ) (L : ZMod p → ZMod p → ℂ) : ℂ :=
  ∑ t, ∑ t', a t * b t' * L t t'

lemma norm_qGen (a b : ZMod p → ℂ) (L : ZMod p → ZMod p → ℂ) :
    ‖qGen a b L‖ ≤ √(∑ t, ∑ t', Complex.normSq (L t t')) *
      (√(∑ t, Complex.normSq (a t)) * √(∑ t, Complex.normSq (b t))) := by
  have h := kernel_cs L a b
  have e : qGen a b L = ∑ t, ∑ t', L t t' * a t * b t' := by
    unfold qGen
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => by ring
  rw [e, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _),
    ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Complex.normSq_nonneg _), ← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq]
  exact Real.sqrt_le_sqrt h

lemma qGen_lin {ρ : Type*} (a b : ZMod p → ℂ) (K : ρ → ZMod p → ZMod p → ℂ) (cf : ρ → ℂ)
    (S : Finset ρ) :
    qGen a b (fun t t' => ∑ r ∈ S, cf r * K r t t') = ∑ r ∈ S, cf r * qGen a b (K r) := by
  unfold qGen
  simp_rw [Finset.mul_sum]
  set F : ZMod p → ZMod p → ρ → ℂ := fun t t' r => a t * b t' * (cf r * K r t t')
  have e : ∀ t t' r, cf r * (a t * b t' * K r t t') = F t t' r := fun t t' r => by
    simp only [F]; ring
  simp_rw [e]
  calc ∑ t, ∑ t', ∑ r ∈ S, F t t' r = ∑ t, ∑ r ∈ S, ∑ t', F t t' r :=
        Finset.sum_congr rfl fun t _ => Finset.sum_comm
    _ = ∑ r ∈ S, ∑ t, ∑ t', F t t' r := Finset.sum_comm

lemma sum_normSq_conj (α : ZMod p → ℂ) :
    ∑ t, Complex.normSq (conj (α t)) = ∑ t, Complex.normSq (α t) := by
  simp only [Complex.normSq_conj]

/-! ### Assembly -/

section assembly

variable {ρ : Type*} [Fintype ρ]

/-- One kernel type, summed over the rows. -/
theorem row_family_bound (hp4 : p % 4 = 3) (h5 : 5 ≤ p) (rowOf : ρ → ZMod p)
    (hrow : ∀ r, rowOf r ≠ 0 ∧ rowOf r ≠ -1)
    (hcover : ∀ s : ZMod p, s ≠ 0 → s ≠ -1 → ∃ r, Relation.ReflTransGen RowStep s (rowOf r))
    (hcard : 6 * Fintype.card ρ ≤ p + 5)
    (kern : ZMod p → ZMod p → ZMod p → ℂ)
    (hfrob : ∀ s : ZMod p, s ≠ 0 → s + 1 ≠ 0 → ∑ t, ∑ t', Complex.normSq (kern s t t') ≤ 3 * p)
    (hgram : ∀ s t : ZMod p, s ≠ 0 → s + 1 ≠ 0 → regRow t → distinctCl s t →
      |(∑ t1, ∑ t2, kern s t1 t2 * conj (kern t t1 t2)).re| ≤ 3 * p / ((p : ℝ) - 1))
    (a b : ZMod p → ℂ) (N : ℝ) (hN : 0 ≤ N)
    (hab : √(∑ t, Complex.normSq (a t)) * √(∑ t, Complex.normSq (b t)) = N) (g : ρ → ℝ) :
    |∑ r, g r * (qGen a b (kern (rowOf r))).re| ≤
      (√(7 * p / 2) + √(6 * p)) * √(∑ r, g r ^ 2) * N := by
  have hs1 : ∀ r, rowOf r + 1 ≠ 0 := fun r h => (hrow r).2 (by linear_combination h)
  have hinj := rows_injective h5 rowOf hcover hcard
  refine weighted_form_bound (excRows rowOf) (card_excRows_le h5 rowOf hcover hcard)
    (fun r => kern (rowOf r)) hcard (fun r => hfrob _ (hrow r).1 (hs1 r)) ?_ (qGen a b) N hN
    (fun L => (norm_qGen a b L).trans (le_of_eq (by rw [hab])))
    (fun cf S => qGen_lin a b _ cf S) g
  intro r hr r' hr' hne
  simp only [excRows, mem_filter, mem_univ, true_and, not_or] at hr hr'
  exact hgram _ _ (hrow r).1 (hs1 r) (regRow_of h5 (hrow r').1 (hrow r').2 hr'.1 hr'.2)
    (distinctCl_of_Tinv_ne (hrow r).1 (hs1 r) (hrow r').1 (hs1 r') (fun h => hne (hinj h)))

set_option maxHeartbeats 1000000 in
/-- **The Hessian at `w_c` has norm at most `131 √p`** on the horizontal space. -/
theorem norm_secondLine_wc_le (hp4 : p % 4 = 3) (h27 : 27 ≤ p) (c : ZMod p) (hc : c ≠ 0)
    (rowOf : ρ → ZMod p) (hrow : ∀ r, rowOf r ≠ 0 ∧ rowOf r ≠ -1)
    (hcover : ∀ s : ZMod p, s ≠ 0 → s ≠ -1 → ∃ r, Relation.ReflTransGen RowStep s (rowOf r))
    (hcard : 6 * Fintype.card ρ ≤ p + 5) (a : EuclideanSpace ℝ (HIdx p)) :
    ‖secondLine rowOf ((wc c : EuclideanSpace ℂ (ZMod p)) : ZMod p → ℂ)
        ((Φp c a : EuclideanSpace ℂ (ZMod p)) : ZMod p → ℂ)‖ ≤ 131 * √(p : ℝ) * ‖a‖ ^ 2 := by
  have h5 : 5 ≤ p := by omega
  have hpR : (27 : ℝ) ≤ p := by exact_mod_cast h27
  set α := alphaOf a with hαdef
  set N := ‖a‖ ^ 2 with hNdef
  have hN0 : 0 ≤ N := sq_nonneg _
  have hNα : ∑ t, Complex.normSq (α t) = N := sum_normSq_alphaOf a
  have hsq : √N * √N = N := Real.mul_self_sqrt hN0
  set y := secondLine rowOf ((wc c : EuclideanSpace ℂ (ZMod p)) : ZMod p → ℂ)
    ((Φp c a : EuclideanSpace ℂ (ZMod p)) : ZMod p → ℂ) with hydef
  set B := (√(7 * (p : ℝ) / 2) + √(6 * p)) with hB
  -- the bound against every weight vector
  have key : ∀ g : ρ → ℝ, |∑ r, g r * y r| ≤ 131 * √(p : ℝ) * √(∑ r, g r ^ 2) * N := by
    intro g
    set G := √(∑ r, g r ^ 2)
    have hG : 0 ≤ G := Real.sqrt_nonneg _
    have habM : √(∑ t, Complex.normSq (α t)) * √(∑ t, Complex.normSq (conj (α t))) = N := by
      rw [sum_normSq_conj, hNα, hsq]
    have habS : √(∑ t, Complex.normSq (α t)) * √(∑ t, Complex.normSq (α t)) = N := by
      rw [hNα, hsq]
    have habS' : √(∑ t, Complex.normSq (conj (α t))) * √(∑ t, Complex.normSq (conj (α t))) = N := by
      rw [sum_normSq_conj, hNα, hsq]
    have bM : ∀ i j : Fin 3, |∑ r, g r * (qM α (MkerN c (rowOf r) i j)).re| ≤ B * G * N :=
      fun i j => row_family_bound hp4 h5 rowOf hrow hcover hcard (fun s => MkerN c s i j)
        (fun s hs0 hs1 => frob_MkerN h5 hc hs0 hs1 i j)
        (fun s t hs0 hs1 ht hd => gram_MkerN hp4 h5 hc hs0 hs1 ht hd i j) α (fun t => conj (α t))
        N hN0 habM g
    have bS : ∀ i j : Fin 3, (i, j) = (0, 1) ∨ (i, j) = (0, 2) ∨ (i, j) = (1, 2) →
        |∑ r, g r * (qS α (SkerN c (rowOf r) i j)).re| ≤ B * G * N := fun i j hij => by
      have hne : i ≠ j := by rcases hij with h | h | h <;> simp only [Prod.mk.injEq] at h <;>
        rw [h.1, h.2] <;> decide
      exact row_family_bound hp4 h5 rowOf hrow hcover hcard (fun s => SkerN c s i j)
        (fun s hs0 hs1 => frob_SkerN h5 hc hs0 hs1 hne)
        (fun s t hs0 hs1 ht hd => gram_SkerN hp4 h5 hc hs0 hs1 ht hd hij) α α N hN0 habS g
    have bS' : ∀ i j : Fin 3, (i, j) = (0, 1) ∨ (i, j) = (0, 2) ∨ (i, j) = (1, 2) →
        |∑ r, g r * (qS' α (Sker'N c (rowOf r) i j)).re| ≤ B * G * N := fun i j hij => by
      have hne : i ≠ j := by rcases hij with h | h | h <;> simp only [Prod.mk.injEq] at h <;>
        rw [h.1, h.2] <;> decide
      exact row_family_bound hp4 h5 rowOf hrow hcover hcard (fun s => Sker'N c s i j)
        (fun s hs0 hs1 => frob_Sker'N h5 hc hs0 hs1 hne)
        (fun s t hs0 hs1 ht hd => gram_Sker'N hp4 h5 hc hs0 hs1 ht hd hij)
        (fun t => conj (α t)) (fun t => conj (α t)) N hN0 habS' g
    have hX : |(∑ t, α t * α (-t)).re| ≤ N := by
      refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
      have e : ∀ t, ‖α t * α (-t)‖ ≤ (Complex.normSq (α t) + Complex.normSq (α (-t))) / 2 :=
        fun t => by
          rw [norm_mul, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
          nlinarith [sq_nonneg (‖α t‖ - ‖α (-t)‖)]
      refine (Finset.sum_le_sum fun t _ => e t).trans (le_of_eq ?_)
      rw [← Finset.sum_div, Finset.sum_add_distrib, hNα]
      have : ∑ t, Complex.normSq (α (-t)) = N := by
        rw [← hNα]
        exact Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ (fun t => rfl)
      rw [this]; ring
    have hgsum : |∑ r, g r| ≤ √(p : ℝ) * G := by
      have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq univ (fun r => |g r|) (fun _ => (1 : ℝ))
      simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul, card_univ, sq_abs] at hcs0
      have hn : (Fintype.card ρ : ℝ) ≤ p := by
        have : (6 : ℝ) * Fintype.card ρ ≤ p + 5 := by exact_mod_cast hcard
        linarith
      have h1 : (∑ r, |g r|) ^ 2 ≤ p * G ^ 2 := by
        rw [Real.sq_sqrt (Finset.sum_nonneg fun r _ => sq_nonneg (g r))]
        refine hcs0.trans ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hn (Finset.sum_nonneg fun r _ => sq_nonneg (g r))
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [← Real.sqrt_sq (Finset.sum_nonneg fun r _ => abs_nonneg (g r)), ← Real.sqrt_sq hG,
        ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt h1
    -- the rows
    set X := (∑ t, α t * α (-t)).re
    set κ0 := 24 / (p : ℝ) * X + 72 / ((p : ℝ) * ((p : ℝ) + 2)) * N
    set SM := fun r i j => (qM α (MkerN c (rowOf r) i j)).re
    set S1 := fun r i j => (qS α (SkerN c (rowOf r) i j)).re
    set S2 := fun r i j => (qS' α (Sker'N c (rowOf r) i j)).re
    have hy : ∀ r, g r * y r = 2 * (g r * S1 r 0 1 + g r * S1 r 0 2 + g r * S1 r 1 2 +
        ∑ i : Fin 3, ∑ j : Fin 3, g r * SM r i j + g r * S2 r 0 1 + g r * S2 r 0 2 +
        g r * S2 r 1 2) - κ0 * g r := fun r => by
      have e1 := secondLine_wc_split h5 c hc rowOf hrow a r
      have e2 : (offCone c (rowOf r) α).re = 2 * (S1 r 0 1 + S1 r 0 2 + S1 r 1 2 +
          ∑ i : Fin 3, ∑ j : Fin 3, SM r i j + S2 r 0 1 + S2 r 0 2 + S2 r 1 2) := by
        unfold offCone
        simp only [SM, S1, S2, Complex.re_ofNat, Complex.mul_re, Complex.add_re, Complex.re_sum,
          Complex.im_ofNat, zero_mul, sub_zero]
        ring
      have e3 : g r * ∑ i : Fin 3, ∑ j : Fin 3, SM r i j = ∑ i : Fin 3, ∑ j : Fin 3, g r * SM r i j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      change g r * y r = _
      rw [show y r = _ from e1, e2]
      rw [← e3]
      simp only [κ0, X]
      ring
    have hswap : ∑ r, ∑ i : Fin 3, ∑ j : Fin 3, g r * SM r i j =
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ r, g r * SM r i j := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    have hexp : ∑ r, g r * y r = 2 * (∑ r, g r * S1 r 0 1 + ∑ r, g r * S1 r 0 2 +
        ∑ r, g r * S1 r 1 2 + ∑ i : Fin 3, ∑ j : Fin 3, ∑ r, g r * SM r i j +
        ∑ r, g r * S2 r 0 1 + ∑ r, g r * S2 r 0 2 + ∑ r, g r * S2 r 1 2) - κ0 * ∑ r, g r := by
      rw [Finset.sum_congr rfl fun r _ => hy r, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, ← hswap]
      simp only [Finset.sum_add_distrib]
    have hMs : |∑ i : Fin 3, ∑ j : Fin 3, ∑ r, g r * SM r i j| ≤ 9 * (B * G * N) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => bM i j).trans (le_of_eq ?_)
      simp; ring
    have hκ0 : |κ0| ≤ N := by
      have hp0 : (0 : ℝ) < p := by linarith
      have hp2 : (0 : ℝ) < (p : ℝ) * ((p : ℝ) + 2) := by positivity
      have h1 : |X| ≤ N := hX
      have hc1 : 24 / (p : ℝ) + 72 / ((p : ℝ) * ((p : ℝ) + 2)) ≤ 1 := by
        rw [div_add_div _ _ hp0.ne' hp2.ne', div_le_one (mul_pos hp0 hp2)]
        nlinarith
      have ha : 0 < 24 / (p : ℝ) := by positivity
      have hb : 0 < 72 / ((p : ℝ) * ((p : ℝ) + 2)) := div_pos (by norm_num) hp2
      calc |κ0| ≤ |24 / (p : ℝ) * X| + |72 / ((p : ℝ) * ((p : ℝ) + 2)) * N| := abs_add_le _ _
        _ ≤ 24 / (p : ℝ) * N + 72 / ((p : ℝ) * ((p : ℝ) + 2)) * N := by
          rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb, abs_of_nonneg hN0]
          gcongr
        _ = (24 / (p : ℝ) + 72 / ((p : ℝ) * ((p : ℝ) + 2))) * N := by ring
        _ ≤ 1 * N := by gcongr
        _ = N := one_mul N
    have hBp : B ≤ (13 / 3 : ℝ) * √(p : ℝ) := by
      have e1 : √(7 * (p : ℝ) / 2) = √(7 / 2) * √(p : ℝ) := by
        rw [← Real.sqrt_mul (by norm_num)]; ring_nf
      have e2 : √(6 * (p : ℝ)) = √6 * √(p : ℝ) := Real.sqrt_mul (by norm_num) _
      have s1 : √(7 / 2 : ℝ) ≤ 1871 / 1000 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have s2 : √(6 : ℝ) ≤ 2450 / 1000 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      rw [hB, e1, e2]
      have := Real.sqrt_nonneg (p : ℝ)
      nlinarith
    rw [hexp]
    have hb1 := bS 0 1 (Or.inl rfl)
    have hb2 := bS 0 2 (Or.inr (Or.inl rfl))
    have hb3 := bS 1 2 (Or.inr (Or.inr rfl))
    have hb4 := bS' 0 1 (Or.inl rfl)
    have hb5 := bS' 0 2 (Or.inr (Or.inl rfl))
    have hb6 := bS' 1 2 (Or.inr (Or.inr rfl))
    have hsq0 := Real.sqrt_nonneg (p : ℝ)
    have hBG : 0 ≤ B * G * N := by positivity
    have htri : |2 * (∑ r, g r * S1 r 0 1 + ∑ r, g r * S1 r 0 2 + ∑ r, g r * S1 r 1 2 +
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ r, g r * SM r i j + ∑ r, g r * S2 r 0 1 +
        ∑ r, g r * S2 r 0 2 + ∑ r, g r * S2 r 1 2)| ≤ 2 * (15 * (B * G * N)) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      gcongr
      refine (abs_add_le _ _).trans ?_
      refine add_le_add_right ((abs_add_le _ _).trans (add_le_add_right ((abs_add_le _ _).trans
        (add_le_add_right ((abs_add_le _ _).trans (add_le_add_right ((abs_add_le _ _).trans
        (add_le_add_right (abs_add_le _ _) _)) _)) _)) _)) _ |>.trans ?_
      linarith
    have hlast : |κ0 * ∑ r, g r| ≤ √(p : ℝ) * (G * N) := by
      rw [abs_mul]
      calc |κ0| * |∑ r, g r| ≤ N * (√(p : ℝ) * G) := mul_le_mul hκ0 hgsum (abs_nonneg _) hN0
        _ = √(p : ℝ) * (G * N) := by ring
    have hGN : 0 ≤ G * N := mul_nonneg hG hN0
    have h30 : 2 * (15 * (B * G * N)) ≤ 130 * √(p : ℝ) * (G * N) := by
      have : 2 * (15 * (B * G * N)) = (30 * B) * (G * N) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by linarith) hGN
    calc |2 * _ - κ0 * ∑ r, g r| ≤ |2 * _| + |κ0 * ∑ r, g r| := abs_sub _ _
      _ ≤ 130 * √(p : ℝ) * (G * N) + √(p : ℝ) * (G * N) := add_le_add (htri.trans h30) hlast
      _ = 131 * √(p : ℝ) * G * N := by ring
  -- apply with `g = y`
  have hy2 := key (fun r => y r)
  have hnorm : ‖y‖ = √(∑ r, y r ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    exact Finset.sum_congr rfl fun r _ => by rw [Real.norm_eq_abs, sq_abs]
  rw [hnorm]
  set Y := √(∑ r, y r ^ 2)
  have hY : 0 ≤ Y := Real.sqrt_nonneg _
  have hYY : Y * Y = ∑ r, y r * y r := by
    rw [Real.mul_self_sqrt (Finset.sum_nonneg fun r _ => sq_nonneg _)]
    exact Finset.sum_congr rfl fun r _ => sq _
  have : Y * Y ≤ 131 * √(p : ℝ) * Y * N := by
    rw [hYY]; exact (le_abs_self _).trans hy2
  rcases eq_or_lt_of_le hY with h | h
  · rw [← h]; positivity
  · nlinarith

end assembly

/-- **The horizontal Hessian of the paper's map at `w_c` has norm at most `131 √p`**, for every
prime `p ≡ 3 (mod 4)`, `p ≥ 27`, and the paper's choice of rows. No Weil bound is used. -/
theorem norm_hess_wc_le {ρ : Type*} [Fintype ρ] (hp4 : p % 4 = 3) (h27 : 27 ≤ p) (c : ZMod p)
    (hc : c ≠ 0) (rowOf : ρ → ZMod p) (hrow : ∀ r, rowOf r ≠ 0 ∧ rowOf r ≠ -1)
    (hcover : ∀ s : ZMod p, s ≠ 0 → s ≠ -1 → ∃ r, Relation.ReflTransGen RowStep s (rowOf r))
    (hcard : 6 * Fintype.card ρ ≤ p + 5) :
    ‖fderiv ℝ (fderiv ℝ (fun x => paperMap rowOf (wc c + Φp c x))) 0‖ ≤ 131 * √(p : ℝ) := by
  have h5 : 5 ≤ p := by omega
  rw [paperMap_eq h5 rowOf]
  refine norm_fderiv2_le_of_lines rowOf (wc c) (Φp c) 0 _ (by positivity) fun a => ?_
  rw [map_zero, add_zero]
  exact norm_secondLine_wc_le hp4 h27 c hc rowOf hrow hcover hcard a

end CliffordOrbit
