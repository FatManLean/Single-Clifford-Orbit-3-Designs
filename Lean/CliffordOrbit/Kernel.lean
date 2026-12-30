import CliffordOrbit.GramIdentity

/-!
# The kernel `K` of page I2

`Every-Prime.pdf`, page I2: with `γ_χ = ∑_{u ≠ 0} χ(u) e(u/6)` and `A_χ = γ_χ³/p`,
`K(t) = (1/m) ∑_{χ ≠ 1} A_χ χ̄(t)`, `m = p − 1`. Then for `t ≠ 0`
`B_v(t) = b_v/m + ∑_{u ≠ 0} M_v(u) K(t u)` (`Bsum_kernel`), and Parseval gives
`∑_{t} K(u t) conj K(w t) = p([u = w] − 1/m)` (`kernel_parseval`).
-/

open Finset ComplexConjugate

namespace CliffordOrbit

open Classical

variable {p : ℕ} [hp : Fact p.Prime]

/-- `A_χ = γ_χ³/p` for `χ ≠ 1` and `0` for the trivial character. -/
noncomputable def acoef (χ : DirichletCharacter ℂ p) : ℂ :=
  if χ = 1 then 0 else gs χ ^ 3 / p

/-- The kernel `K(t) = (1/m) ∑_{χ ≠ 1} A_χ χ̄(t)`. -/
noncomputable def Kk (t : ZMod p) : ℂ :=
  ((p : ℂ) - 1)⁻¹ * ∑ χ : DirichletCharacter ℂ p, acoef χ * χ⁻¹ t

lemma pm1_ne : (p : ℂ) - 1 ≠ 0 := by
  have : (p : ℂ) ≠ 1 := by exact_mod_cast hp.out.one_lt.ne'
  exact sub_ne_zero.mpr this

lemma Kk_zero : Kk (p := p) 0 = 0 := by
  simp [Kk, char_zero_apply]

/-- Orthogonality of two characters as functions: `∑_t χ(t) ψ̄(t) = m [χ = ψ]`. -/
lemma sum_char_mul_inv (χ ψ : DirichletCharacter ℂ p) :
    ∑ t : ZMod p, χ t * ψ⁻¹ t = if χ = ψ then (p : ℂ) - 1 else 0 := by
  have e : ∀ t : ZMod p, χ t * ψ⁻¹ t = (χ * ψ⁻¹) t := fun t => (MulChar.mul_apply χ ψ⁻¹ t).symm
  simp_rw [e]
  split_ifs with h
  · subst h
    rw [mul_inv_cancel, MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient,
      Nat.totient_prime hp.out]
    push_cast [Nat.cast_sub hp.out.one_le]
    ring
  · exact MulChar.sum_eq_zero_of_ne_one (fun h' => h (mul_inv_eq_one.mp h'))

/-- Fourier inversion on `F_p^×`. -/
lemma fourier_inv (f : ZMod p → ℂ) {t : ZMod p} (ht : t ≠ 0) :
    f t = ((p : ℂ) - 1)⁻¹ * ∑ χ : DirichletCharacter ℂ p, (∑ q, χ q * f q) * χ⁻¹ t := by
  have horth : ∀ q : ZMod p, ∑ χ : DirichletCharacter ℂ p, χ⁻¹ t * χ q =
      if t = q then (p : ℂ) - 1 else 0 := by
    intro q
    simp_rw [MulChar.inv_apply']
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ (Ne.isUnit ht) q,
      Nat.totient_prime hp.out]
    push_cast [Nat.cast_sub hp.out.one_le]
    rfl
  have e : ∑ χ : DirichletCharacter ℂ p, (∑ q, χ q * f q) * χ⁻¹ t =
      ∑ q, f q * ∑ χ : DirichletCharacter ℂ p, χ⁻¹ t * χ q := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun χ _ => ?_
    ring
  rw [e]
  simp_rw [horth, mul_ite, mul_zero, Finset.sum_ite_eq, mem_univ, if_true]
  field_simp [pm1_ne]

/-- `∑_s χ(s) K(s) = A_χ`. -/
lemma Khat (χ : DirichletCharacter ℂ p) : ∑ s : ZMod p, χ s * Kk s = acoef χ := by
  unfold Kk
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have e : ∀ ψ : DirichletCharacter ℂ p, ∑ s : ZMod p,
      χ s * (((p : ℂ) - 1)⁻¹ * (acoef ψ * ψ⁻¹ s)) =
      ((p : ℂ) - 1)⁻¹ * acoef ψ * ∑ s : ZMod p, χ s * ψ⁻¹ s := by
    intro ψ
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  simp_rw [e, sum_char_mul_inv, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [mem_univ, if_true]
  field_simp [pm1_ne]

/-- `∑_q χ(q) K(u q) = χ̄(u) A_χ` for `u ≠ 0`. -/
lemma Khat_scaled (χ : DirichletCharacter ℂ p) {u : ZMod p} (hu : u ≠ 0) :
    ∑ q : ZMod p, χ q * Kk (u * q) = χ⁻¹ u * acoef χ := by
  rw [← Khat χ, Finset.mul_sum]
  refine Fintype.sum_bijective (fun q => u * q) (mulLeft_bijective₀ u hu) _ _ fun q => ?_
  show χ q * Kk (u * q) = χ⁻¹ u * (χ (u * q) * Kk (u * q))
  rw [map_mul, show χ⁻¹ u * (χ u * χ q * Kk (u * q)) = (χ u * χ⁻¹ u) * (χ q * Kk (u * q)) by
    ring, char_mul_inv χ hu, one_mul]

lemma acoef_normSq (h6 : (6 : ZMod p) ≠ 0) (χ : DirichletCharacter ℂ p) (hχ : χ ≠ 1) :
    acoef χ * conj (acoef χ) = p := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  simp only [acoef, if_neg hχ, map_div₀, map_pow, Complex.conj_natCast]
  rw [div_mul_div_comm, ← mul_pow, gs_mul_conj h6 χ hχ]
  field_simp

/-- **Parseval for `K`**: `∑_q K(u q) conj K(w q) = p ([u = w] − 1/m)` for `u, w ≠ 0`. -/
theorem kernel_parseval (h6 : (6 : ZMod p) ≠ 0) {u w : ZMod p} (hu : u ≠ 0) (hw : w ≠ 0) :
    ∑ q : ZMod p, Kk (u * q) * conj (Kk (w * q)) =
      p * ((if u = w then 1 else 0) - ((p : ℂ) - 1)⁻¹) := by
  have P := parseval_char (fun q => Kk (u * q)) (fun q => Kk (w * q))
  simp only at P
  simp_rw [Khat_scaled _ hu, Khat_scaled _ hw] at P
  -- left side of Parseval
  have e1 : ∀ χ : DirichletCharacter ℂ p, χ⁻¹ u * acoef χ * conj (χ⁻¹ w * acoef χ) =
      (if χ = 1 then 0 else (p : ℂ)) * (χ⁻¹ u * χ w) := by
    intro χ
    rw [map_mul, conj_char, inv_inv]
    split_ifs with hχ
    · simp [acoef, hχ]
    · rw [show χ⁻¹ u * acoef χ * (χ w * conj (acoef χ)) =
        (acoef χ * conj (acoef χ)) * (χ⁻¹ u * χ w) by ring, acoef_normSq h6 χ hχ]
  simp_rw [e1] at P
  have e2 : ∑ χ : DirichletCharacter ℂ p, (if χ = 1 then 0 else (p : ℂ)) * (χ⁻¹ u * χ w) =
      p * (∑ χ : DirichletCharacter ℂ p, χ⁻¹ u * χ w) - p := by
    classical
    rw [Finset.mul_sum, Fintype.sum_eq_add_sum_compl 1, Fintype.sum_eq_add_sum_compl 1
      (fun χ : DirichletCharacter ℂ p => (p : ℂ) * (χ⁻¹ u * χ w))]
    simp only [if_true, zero_mul, zero_add, inv_one]
    rw [one_char_apply hu, one_char_apply hw]
    have : ∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ p)),
        (if χ = 1 then 0 else (p : ℂ)) * (χ⁻¹ u * χ w) =
        ∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ p)), (p : ℂ) * (χ⁻¹ u * χ w) :=
      Finset.sum_congr rfl fun χ hχ => by rw [if_neg (by simpa using hχ)]
    rw [this]
    ring
  rw [e2] at P
  have horth : ∑ χ : DirichletCharacter ℂ p, χ⁻¹ u * χ w =
      if u = w then (p : ℂ) - 1 else 0 := by
    simp_rw [MulChar.inv_apply']
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ (Ne.isUnit hu) w,
      Nat.totient_prime hp.out]
    push_cast [Nat.cast_sub hp.out.one_le]
    rfl
  rw [horth] at P
  -- right side: the sum over `q ≠ 0` is the full sum, since `K(0) = 0`
  rw [sum_eq_sum_ne (fun q => Kk (u * q) * conj (Kk (w * q)))] at P
  simp only [mul_zero, Kk_zero, zero_mul, sub_zero] at P
  have hm := pm1_ne (p := p)
  have : ∑ q : ZMod p, Kk (u * q) * conj (Kk (w * q)) =
      (p * (if u = w then (p : ℂ) - 1 else 0) - p) / ((p : ℂ) - 1) :=
    eq_div_of_mul_eq hm (by rw [mul_comm]; exact P.symm)
  rw [this]
  split_ifs <;> field_simp
  ring

/-- **`B_v` through the kernel** (page I2): for `t ≠ 0`,
`B_v(t) = b_v/m + ∑_u M_v(u) K(t u)`. -/
theorem Bsum_kernel (h5 : 5 ≤ p) (v : Fin 3 → ZMod p) (hV : ∏ i, v i ≠ 0)
    (hnc : ¬(v 0 = v 1 ∧ v 1 = v 2)) {t : ZMod p} (ht : t ≠ 0) :
    Bsum v t = (2 - p * coinc v) / ((p : ℂ) - 1) + ∑ u, Mcount v u * Kk (t * u) := by
  classical
  have h6 := six_ne (p := p) h5
  have hv' : ¬(v 0 = v 2 ∧ v 1 = v 2) := fun ⟨a, b⟩ => hnc ⟨a.trans b.symm, b⟩
  have hB : ∀ χ : DirichletCharacter ℂ p, ∑ q, χ q * Bsum v q =
      (if χ = 1 then 2 - p * coinc v else 0) + acoef χ * ∑ z, χ⁻¹ z * Mcount v z := by
    intro χ
    by_cases hχ : χ = 1
    · subst hχ
      simp only [if_true, acoef, zero_mul, add_zero]
      rw [one_sum, ← sum_eq_sum_ne, sum_Bsum_ne h6 v hV hv']
    · rw [if_neg hχ, zero_add, Bhat_ne h6 χ hχ v hV, acoef, if_neg hχ]
  have h1 : ∑ χ : DirichletCharacter ℂ p, (if χ = 1 then 2 - p * coinc v else 0) * χ⁻¹ t =
      2 - p * coinc v := by
    simp_rw [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq']
    simp [one_char_apply ht]
  have h2 : ∑ χ : DirichletCharacter ℂ p, (acoef χ * ∑ z, χ⁻¹ z * Mcount v z) * χ⁻¹ t =
      ((p : ℂ) - 1) * ∑ u, Mcount v u * Kk (t * u) := by
    unfold Kk
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun χ _ => ?_
    rw [map_mul]
    field_simp [pm1_ne]
  rw [fourier_inv (Bsum v) ht, Finset.sum_congr rfl fun χ _ => by rw [hB χ],
    Finset.sum_congr rfl fun χ _ => add_mul _ _ _, Finset.sum_add_distrib, h1, h2]
  field_simp [pm1_ne]

end CliffordOrbit
