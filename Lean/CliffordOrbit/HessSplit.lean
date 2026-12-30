import CliffordOrbit.LineCubic

/-!
# The curvature bound, stage 3: the cone `κ = 0` and the Frobenius bounds

Split each kernel of `HessKernel.lean` into its part on the cone `κ = 0` (the three lines
`a = 0, ±6q`) and its part off the cone.
* On the cone the kernels are explicit (`sum_MkerZ`, `SkerZ_neg`, `Sker'Z_neg`): the mixed
  kernels add up to `(9 − 18/p) I`, and each pure kernel is `−2/p` on the antidiagonal. With the
  centering term this leaves `−72/(p(p+2)) ‖a‖²` and two terms of size `24/p`.
* Off the cone every one of the fifteen kernels has Frobenius norm squared at most `3p`
  (`frob_MkerN`, `frob_SkerN`, `frob_Sker'N`), by `frob_level` and `card_line_level_le`.
-/

open Finset ComplexConjugate

namespace CliffordOrbit

open Classical

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### The split -/

/-- The mixed kernel on the cone. -/
noncomputable def MkerZ (c s : ZMod p) (i j : Fin 3) (t t' : ZMod p) : ℂ :=
  (p : ℂ)⁻¹ * ∑ a : ZMod p, ∑ q : ZMod p,
    if kap c s a q = 0 ∧ kap c s a q + t - t' = 0 then psi (t * Xpos s i a q - t' * Ypos s j a q)
    else 0

/-- The mixed kernel off the cone. -/
noncomputable def MkerN (c s : ZMod p) (i j : Fin 3) (t t' : ZMod p) : ℂ :=
  (p : ℂ)⁻¹ * ∑ a : ZMod p, ∑ q : ZMod p,
    if kap c s a q ≠ 0 ∧ kap c s a q + t - t' = 0 then psi (t * Xpos s i a q - t' * Ypos s j a q)
    else 0

/-- The pure kernel on the cone. -/
noncomputable def SkerZ (c s : ZMod p) (i j : Fin 3) (t t' : ZMod p) : ℂ :=
  (p : ℂ)⁻¹ * ∑ a : ZMod p, ∑ q : ZMod p,
    if kap c s a q = 0 ∧ kap c s a q + t + t' = 0 then psi (t * Xpos s i a q + t' * Xpos s j a q)
    else 0

/-- The pure kernel off the cone. -/
noncomputable def SkerN (c s : ZMod p) (i j : Fin 3) (t t' : ZMod p) : ℂ :=
  (p : ℂ)⁻¹ * ∑ a : ZMod p, ∑ q : ZMod p,
    if kap c s a q ≠ 0 ∧ kap c s a q + t + t' = 0 then psi (t * Xpos s i a q + t' * Xpos s j a q)
    else 0

/-- The conjugate pure kernel on the cone. -/
noncomputable def Sker'Z (c s : ZMod p) (i j : Fin 3) (t t' : ZMod p) : ℂ :=
  (p : ℂ)⁻¹ * ∑ a : ZMod p, ∑ q : ZMod p,
    if kap c s a q = 0 ∧ kap c s a q - t - t' = 0 then psi (-(t * Ypos s i a q) - t' * Ypos s j a q)
    else 0

/-- The conjugate pure kernel off the cone. -/
noncomputable def Sker'N (c s : ZMod p) (i j : Fin 3) (t t' : ZMod p) : ℂ :=
  (p : ℂ)⁻¹ * ∑ a : ZMod p, ∑ q : ZMod p,
    if kap c s a q ≠ 0 ∧ kap c s a q - t - t' = 0 then
      psi (-(t * Ypos s i a q) - t' * Ypos s j a q)
    else 0

lemma ite_split (P Q : Prop) [Decidable P] [Decidable Q] (x : ℂ) :
    (if Q then x else 0) = (if P ∧ Q then x else 0) + (if ¬P ∧ Q then x else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

lemma Mker_split (c s : ZMod p) (i j : Fin 3) (t t' : ZMod p) :
    Mker c s i j t t' = MkerZ c s i j t t' + MkerN c s i j t t' := by
  unfold Mker MkerZ MkerN
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q _ => ite_split (kap c s a q = 0) _ _

lemma Sker_split (c s : ZMod p) (i j : Fin 3) (t t' : ZMod p) :
    Sker c s i j t t' = SkerZ c s i j t t' + SkerN c s i j t t' := by
  unfold Sker SkerZ SkerN
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q _ => ite_split (kap c s a q = 0) _ _

lemma Sker'_split (c s : ZMod p) (i j : Fin 3) (t t' : ZMod p) :
    Sker' c s i j t t' = Sker'Z c s i j t t' + Sker'N c s i j t t' := by
  unfold Sker' Sker'Z Sker'N
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q _ => ite_split (kap c s a q = 0) _ _

/-! ### The cone is three lines -/

section cone

variable {c s : ZMod p}

lemma kap_eq_zero_iff (h5 : 5 ≤ p) (hc : c ≠ 0) (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) (a q : ZMod p) :
    kap c s a q = 0 ↔ a = 0 ∨ a = 6 * q ∨ a = -(6 * q) := by
  have h3 := three_ne (p := p) h5
  have e : kap c s a q = (c * 3 * s * (s + 1)) * (a * ((6 * q - a) * (6 * q + a))) := by
    unfold kap; ring
  have hk : c * 3 * s * (s + 1) ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hc h3) hs0) hs1
  rw [e, mul_eq_zero, or_iff_right hk, mul_eq_zero, mul_eq_zero]
  constructor
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl (by linear_combination -h))
    · exact Or.inr (Or.inr (by linear_combination h))
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl (by linear_combination -h))
    · exact Or.inr (Or.inr (by linear_combination h))

/-- **A sum over the cone** is a sum over its three lines, with the vertex counted once. -/
lemma sum_cone (h5 : 5 ≤ p) (hc : c ≠ 0) (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0)
    (f : ZMod p → ZMod p → ℂ) :
    ∑ a : ZMod p, ∑ q : ZMod p, (if kap c s a q = 0 then f a q else 0) =
      ∑ q, f 0 q + ∑ q, f (6 * q) q + ∑ q, f (-(6 * q)) q - 2 * f 0 0 := by
  have h2 := two_ne (p := p) h5
  have h3 := three_ne (p := p) h5
  have h6 : (6 : ZMod p) ≠ 0 := by
    rw [show (6 : ZMod p) = 2 * 3 by norm_num]; exact mul_ne_zero h2 h3
  have h12 : (12 : ZMod p) ≠ 0 := by
    rw [show (12 : ZMod p) = 2 * 6 by norm_num]; exact mul_ne_zero h2 h6
  have hpt : ∀ a q : ZMod p, (if kap c s a q = 0 then f a q else 0) =
      (if a = 0 then f a q else 0) + (if a = 6 * q then f a q else 0) +
        (if a = -(6 * q) then f a q else 0) - 2 * (if a = 0 ∧ q = 0 then f a q else 0) := by
    intro a q
    simp only [kap_eq_zero_iff h5 hc hs0 hs1]
    by_cases ha : a = 0
    · subst ha
      by_cases hq : q = 0
      · subst hq; simp; ring
      · have h1 : (0 : ZMod p) ≠ 6 * q := fun h => mul_ne_zero h6 hq h.symm
        have h1' : (0 : ZMod p) ≠ -(6 * q) := fun h => mul_ne_zero h6 hq (neg_eq_zero.mp h.symm)
        simp [h1, h1', hq]
    · have hboth : ¬(a = 6 * q ∧ a = -(6 * q)) := by
        rintro ⟨h1, h2'⟩
        have : (12 : ZMod p) * q = 0 := by linear_combination h2' - h1
        rcases mul_eq_zero.mp this with h | h
        · exact h12 h
        · exact ha (by rw [h1, h, mul_zero])
      by_cases h1 : a = 6 * q
      · have h1' : ¬a = -(6 * q) := fun h => hboth ⟨h1, h⟩
        rw [if_pos (Or.inr (Or.inl h1) : a = 0 ∨ a = 6 * q ∨ a = -(6 * q)), if_neg ha, if_pos h1,
          if_neg h1', if_neg (fun h : a = 0 ∧ q = 0 => ha h.1)]
        ring
      · by_cases h1' : a = -(6 * q)
        · rw [if_pos (Or.inr (Or.inr h1') : a = 0 ∨ a = 6 * q ∨ a = -(6 * q)), if_neg ha,
            if_neg h1, if_pos h1', if_neg (fun h : a = 0 ∧ q = 0 => ha h.1)]
          ring
        · rw [if_neg (by tauto : ¬(a = 0 ∨ a = 6 * q ∨ a = -(6 * q))), if_neg ha, if_neg h1,
            if_neg h1', if_neg (fun h : a = 0 ∧ q = 0 => ha h.1)]
          ring
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have e1 : ∑ a : ZMod p, ∑ q : ZMod p, (if a = 0 then f a q else 0) = ∑ q, f 0 q := by
    rw [Finset.sum_eq_single 0 (fun b _ hb => by simp [hb]) (by simp)]
    simp
  have e2 : ∀ m : ZMod p, ∑ a : ZMod p, ∑ q : ZMod p, (if a = m * q then f a q else 0) =
      ∑ q, f (m * q) q := fun m => by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => by simp
  have e3 : ∑ a : ZMod p, ∑ q : ZMod p, (if a = 0 ∧ q = 0 then f a q else 0) = f 0 0 := by
    rw [Finset.sum_eq_single 0 (fun b _ hb => by simp [hb]) (by simp)]
    simp
  have e4 : ∑ a : ZMod p, ∑ q : ZMod p, (if a = -(6 * q) then f a q else 0) =
      ∑ q, f (-(6 * q)) q := by
    have := e2 (-6)
    simp only [neg_mul] at this
    exact this
  rw [e1, e2 6, e4, e3]

/-- A line sum of a linear phase. -/
lemma sum_line_psi (m : ZMod p) (F : ZMod p → ZMod p → ZMod p) (K : ZMod p)
    (hF : ∀ q, F (m * q) q = q * K) :
    ∑ q : ZMod p, psi (F (m * q) q) = if K = 0 then (p : ℂ) else 0 := by
  rw [← sum_psi_mul K]
  exact Finset.sum_congr rfl fun q _ => by rw [hF]

end cone

/-! ### The kernels on the cone -/

section values

variable {c s : ZMod p}

/-- The coefficient of `q` in `X_i − Y_j` on the line `a = m q`. -/
noncomputable def Mtab (m s : ZMod p) (i j : Fin 3) : ZMod p :=
  dd s i - dd s j - m * (vdir s i + vdir s j) / 2

/-- The coefficient of `q` in `X_i − X_j` on the line `a = m q`. -/
noncomputable def Ptab (m s : ZMod p) (i j : Fin 3) : ZMod p :=
  dd s i - dd s j - m * (vdir s i - vdir s j) / 2

lemma sum_psi_of_eq (e : ZMod p → ZMod p) (K : ZMod p) (h : ∀ q, e q = q * K) :
    ∑ q : ZMod p, psi (e q) = if K = 0 then (p : ℂ) else 0 := by
  rw [← sum_psi_mul K]
  exact Finset.sum_congr rfl fun q _ => by rw [h]

lemma ite_mul_left {t x : ZMod p} (ht : t ≠ 0) :
    (if t * x = 0 then (p : ℂ) else 0) = if x = 0 then (p : ℂ) else 0 := by
  simp only [mul_eq_zero, ht, false_or]

lemma ite_neg_mul_left {t x : ZMod p} (ht : t ≠ 0) :
    (if -t * x = 0 then (p : ℂ) else 0) = if x = 0 then (p : ℂ) else 0 := by
  simp only [mul_eq_zero, neg_eq_zero, ht, false_or]

lemma sum_Mtab_0 (h5 : 5 ≤ p) (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) :
    ∑ i : Fin 3, ∑ j : Fin 3, (if Mtab 0 s i j = 0 then (p : ℂ) else 0) = 3 * p := by
  have h3 := three_ne (p := p) h5
  have h2 := two_ne (p := p) h5
  have h6 : (6 : ZMod p) ≠ 0 := by
    rw [show (6 : ZMod p) = 2 * 3 by norm_num]; exact mul_ne_zero h2 h3
  simp only [Fin.sum_univ_three]
  rw [show Mtab 0 s 0 0 = 0 by unfold Mtab; simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
  rw [show Mtab 0 s 0 1 = 3 * (s + 1) by unfold Mtab; simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
  rw [show Mtab 0 s 0 2 = 3 * s by unfold Mtab; simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
  rw [show Mtab 0 s 1 0 = -(3 * (s + 1)) by unfold Mtab; simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
  rw [show Mtab 0 s 1 1 = 0 by unfold Mtab; simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
  rw [show Mtab 0 s 1 2 = -3 by unfold Mtab; simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
  rw [show Mtab 0 s 2 0 = -(3 * s) by unfold Mtab; simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
  rw [show Mtab 0 s 2 1 = 3 by unfold Mtab; simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
  rw [show Mtab 0 s 2 2 = 0 by unfold Mtab; simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
  simp only [mul_eq_zero, neg_eq_zero, h3, h6, hs0, hs1, false_or, or_false, if_false, if_true,
    eq_self_iff_true]
  ring

lemma sum_Mtab_6 (h5 : 5 ≤ p) (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) :
    ∑ i : Fin 3, ∑ j : Fin 3, (if Mtab 6 s i j = 0 then (p : ℂ) else 0) = 3 * p := by
  have h3 := three_ne (p := p) h5
  have h2 := two_ne (p := p) h5
  have h6 : (6 : ZMod p) ≠ 0 := by
    rw [show (6 : ZMod p) = 2 * 3 by norm_num]; exact mul_ne_zero h2 h3
  simp only [Fin.sum_univ_three]
  rw [show Mtab 6 s 0 0 = -6 by unfold Mtab; simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
  rw [show Mtab 6 s 0 1 = 0 by unfold Mtab; simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
  rw [show Mtab 6 s 0 2 = 6 * s by unfold Mtab; simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
  rw [show Mtab 6 s 1 0 = -(6 * (s + 1)) by unfold Mtab; simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
  rw [show Mtab 6 s 1 1 = -(6 * s) by unfold Mtab; simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
  rw [show Mtab 6 s 1 2 = 0 by unfold Mtab; simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
  rw [show Mtab 6 s 2 0 = 0 by unfold Mtab; simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
  rw [show Mtab 6 s 2 1 = 6 by unfold Mtab; simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
  rw [show Mtab 6 s 2 2 = 6 * (s + 1) by unfold Mtab; simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
  simp only [mul_eq_zero, neg_eq_zero, h3, h6, hs0, hs1, false_or, or_false, if_false, if_true,
    eq_self_iff_true]
  ring

lemma sum_Mtab_n6 (h5 : 5 ≤ p) (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) :
    ∑ i : Fin 3, ∑ j : Fin 3, (if Mtab (-6) s i j = 0 then (p : ℂ) else 0) = 3 * p := by
  have h3 := three_ne (p := p) h5
  have h2 := two_ne (p := p) h5
  have h6 : (6 : ZMod p) ≠ 0 := by
    rw [show (6 : ZMod p) = 2 * 3 by norm_num]; exact mul_ne_zero h2 h3
  simp only [Fin.sum_univ_three]
  rw [show Mtab (-6) s 0 0 = 6 by unfold Mtab; simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
  rw [show Mtab (-6) s 0 1 = 6 * (s + 1) by unfold Mtab; simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
  rw [show Mtab (-6) s 0 2 = 0 by unfold Mtab; simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
  rw [show Mtab (-6) s 1 0 = 0 by unfold Mtab; simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
  rw [show Mtab (-6) s 1 1 = 6 * s by unfold Mtab; simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
  rw [show Mtab (-6) s 1 2 = -6 by unfold Mtab; simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
  rw [show Mtab (-6) s 2 0 = -(6 * s) by unfold Mtab; simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
  rw [show Mtab (-6) s 2 1 = 0 by unfold Mtab; simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
  rw [show Mtab (-6) s 2 2 = -(6 * (s + 1)) by unfold Mtab; simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
  simp only [mul_eq_zero, neg_eq_zero, h3, h6, hs0, hs1, false_or, or_false, if_false, if_true,
    eq_self_iff_true]
  ring

lemma Ptab_0_01_ne (h5 : 5 ≤ p) (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) :
    Ptab 0 s 0 1 ≠ 0 := by
  have h3 := three_ne (p := p) h5
  have h2 := two_ne (p := p) h5
  have h6 : (6 : ZMod p) ≠ 0 := by
    rw [show (6 : ZMod p) = 2 * 3 by norm_num]; exact mul_ne_zero h2 h3
  rw [show Ptab 0 s 0 1 = 3 * (s + 1) by unfold Ptab; simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
  simp only [ne_eq, mul_eq_zero, neg_eq_zero, h3, h6, hs0, hs1, false_or, or_false,
    not_false_eq_true]

lemma Ptab_0_02_ne (h5 : 5 ≤ p) (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) :
    Ptab 0 s 0 2 ≠ 0 := by
  have h3 := three_ne (p := p) h5
  have h2 := two_ne (p := p) h5
  have h6 : (6 : ZMod p) ≠ 0 := by
    rw [show (6 : ZMod p) = 2 * 3 by norm_num]; exact mul_ne_zero h2 h3
  rw [show Ptab 0 s 0 2 = 3 * s by unfold Ptab; simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
  simp only [ne_eq, mul_eq_zero, neg_eq_zero, h3, h6, hs0, hs1, false_or, or_false,
    not_false_eq_true]

lemma Ptab_0_12_ne (h5 : 5 ≤ p) (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) :
    Ptab 0 s 1 2 ≠ 0 := by
  have h3 := three_ne (p := p) h5
  have h2 := two_ne (p := p) h5
  have h6 : (6 : ZMod p) ≠ 0 := by
    rw [show (6 : ZMod p) = 2 * 3 by norm_num]; exact mul_ne_zero h2 h3
  rw [show Ptab 0 s 1 2 = -3 by unfold Ptab; simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
  simp only [ne_eq, mul_eq_zero, neg_eq_zero, h3, h6, hs0, hs1, false_or, or_false,
    not_false_eq_true]

lemma Ptab_6_01_ne (h5 : 5 ≤ p) (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) :
    Ptab 6 s 0 1 ≠ 0 := by
  have h3 := three_ne (p := p) h5
  have h2 := two_ne (p := p) h5
  have h6 : (6 : ZMod p) ≠ 0 := by
    rw [show (6 : ZMod p) = 2 * 3 by norm_num]; exact mul_ne_zero h2 h3
  rw [show Ptab 6 s 0 1 = 6 * s by unfold Ptab; simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
  simp only [ne_eq, mul_eq_zero, neg_eq_zero, h3, h6, hs0, hs1, false_or, or_false,
    not_false_eq_true]

lemma Ptab_6_02_ne (h5 : 5 ≤ p) (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) :
    Ptab 6 s 0 2 ≠ 0 := by
  have h3 := three_ne (p := p) h5
  have h2 := two_ne (p := p) h5
  have h6 : (6 : ZMod p) ≠ 0 := by
    rw [show (6 : ZMod p) = 2 * 3 by norm_num]; exact mul_ne_zero h2 h3
  rw [show Ptab 6 s 0 2 = -6 by unfold Ptab; simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
  simp only [ne_eq, mul_eq_zero, neg_eq_zero, h3, h6, hs0, hs1, false_or, or_false,
    not_false_eq_true]

lemma Ptab_6_12_ne (h5 : 5 ≤ p) (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) :
    Ptab 6 s 1 2 ≠ 0 := by
  have h3 := three_ne (p := p) h5
  have h2 := two_ne (p := p) h5
  have h6 : (6 : ZMod p) ≠ 0 := by
    rw [show (6 : ZMod p) = 2 * 3 by norm_num]; exact mul_ne_zero h2 h3
  rw [show Ptab 6 s 1 2 = -(6 * (s + 1)) by unfold Ptab; simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
  simp only [ne_eq, mul_eq_zero, neg_eq_zero, h3, h6, hs0, hs1, false_or, or_false,
    not_false_eq_true]

lemma Ptab_n6_01_ne (h5 : 5 ≤ p) (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) :
    Ptab (-6) s 0 1 ≠ 0 := by
  have h3 := three_ne (p := p) h5
  have h2 := two_ne (p := p) h5
  have h6 : (6 : ZMod p) ≠ 0 := by
    rw [show (6 : ZMod p) = 2 * 3 by norm_num]; exact mul_ne_zero h2 h3
  rw [show Ptab (-6) s 0 1 = 6 by unfold Ptab; simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
  simp only [ne_eq, mul_eq_zero, neg_eq_zero, h3, h6, hs0, hs1, false_or, or_false,
    not_false_eq_true]

lemma Ptab_n6_02_ne (h5 : 5 ≤ p) (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) :
    Ptab (-6) s 0 2 ≠ 0 := by
  have h3 := three_ne (p := p) h5
  have h2 := two_ne (p := p) h5
  have h6 : (6 : ZMod p) ≠ 0 := by
    rw [show (6 : ZMod p) = 2 * 3 by norm_num]; exact mul_ne_zero h2 h3
  rw [show Ptab (-6) s 0 2 = 6 * (s + 1) by unfold Ptab; simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
  simp only [ne_eq, mul_eq_zero, neg_eq_zero, h3, h6, hs0, hs1, false_or, or_false,
    not_false_eq_true]

lemma Ptab_n6_12_ne (h5 : 5 ≤ p) (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) :
    Ptab (-6) s 1 2 ≠ 0 := by
  have h3 := three_ne (p := p) h5
  have h2 := two_ne (p := p) h5
  have h6 : (6 : ZMod p) ≠ 0 := by
    rw [show (6 : ZMod p) = 2 * 3 by norm_num]; exact mul_ne_zero h2 h3
  rw [show Ptab (-6) s 1 2 = 6 * s by unfold Ptab; simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp; ring]
  simp only [ne_eq, mul_eq_zero, neg_eq_zero, h3, h6, hs0, hs1, false_or, or_false,
    not_false_eq_true]

/-- **The mixed kernels on the cone add up to `(9 − 18/p) I`.** -/
theorem sum_MkerZ_diag (h5 : 5 ≤ p) (hc : c ≠ 0) (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) {t : ZMod p}
    (ht : t ≠ 0) : ∑ i : Fin 3, ∑ j : Fin 3, MkerZ c s i j t t = 9 - 18 / (p : ℂ) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have e : ∀ i j : Fin 3, MkerZ c s i j t t = (p : ℂ)⁻¹ * ((if Mtab 0 s i j = 0 then (p : ℂ) else 0)
      + (if Mtab 6 s i j = 0 then (p : ℂ) else 0) + (if Mtab (-6) s i j = 0 then (p : ℂ) else 0)
      - 2) := by
    intro i j
    unfold MkerZ
    simp only [add_sub_cancel_right, and_self]
    have hc' := sum_cone h5 hc hs0 hs1 (fun a q => psi (t * Xpos s i a q - t * Ypos s j a q))
    simp only at hc'
    rw [hc']
    have l0 := sum_psi_of_eq (fun q => t * Xpos s i 0 q - t * Ypos s j 0 q) (t * Mtab 0 s i j)
      (fun q => by unfold Xpos Ypos Mtab; ring)
    have l6 := sum_psi_of_eq (fun q => t * Xpos s i (6 * q) q - t * Ypos s j (6 * q) q)
      (t * Mtab 6 s i j) (fun q => by unfold Xpos Ypos Mtab; ring)
    have ln6 := sum_psi_of_eq (fun q => t * Xpos s i (-(6 * q)) q - t * Ypos s j (-(6 * q)) q)
      (t * Mtab (-6) s i j) (fun q => by unfold Xpos Ypos Mtab; ring)
    simp only at l0 l6 ln6
    rw [l0, l6, ln6, ite_mul_left ht, ite_mul_left ht, ite_mul_left ht]
    have h00 : psi (t * Xpos s i 0 0 - t * Ypos s j 0 0) = 1 := by
      simp [Xpos, Ypos, psi_zero]
    rw [h00, mul_one]
  simp_rw [e, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [sum_Mtab_0 h5 hs0 hs1, sum_Mtab_6 h5 hs0 hs1, sum_Mtab_n6 h5 hs0 hs1]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

lemma MkerZ_off {i j : Fin 3} {t t' : ZMod p} (h : t' ≠ t) : MkerZ c s i j t t' = 0 := by
  unfold MkerZ
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun q _ => ?_)
  rw [if_neg]
  rintro ⟨h1, h2⟩
  rw [h1, zero_add] at h2
  exact h (sub_eq_zero.mp h2).symm

lemma SkerZ_off {i j : Fin 3} {t t' : ZMod p} (h : t' ≠ -t) : SkerZ c s i j t t' = 0 := by
  unfold SkerZ
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun q _ => ?_)
  rw [if_neg]
  rintro ⟨h1, h2⟩
  rw [h1, zero_add] at h2
  exact h (eq_neg_of_add_eq_zero_right h2)

lemma Sker'Z_off {i j : Fin 3} {t t' : ZMod p} (h : t' ≠ -t) : Sker'Z c s i j t t' = 0 := by
  unfold Sker'Z
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun q _ => ?_)
  rw [if_neg]
  rintro ⟨h1, h2⟩
  rw [h1, zero_sub] at h2
  exact h (by linear_combination -h2)

/-- **A pure kernel on the cone** is `−2/p` on the antidiagonal. -/
theorem SkerZ_neg (h5 : 5 ≤ p) (hc : c ≠ 0) (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) {i j : Fin 3}
    (h0 : Ptab 0 s i j ≠ 0) (h6 : Ptab 6 s i j ≠ 0) (hn6 : Ptab (-6) s i j ≠ 0) {t : ZMod p}
    (ht : t ≠ 0) : SkerZ c s i j t (-t) = -(2 / (p : ℂ)) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  unfold SkerZ
  simp only [add_neg_cancel_right, and_self]
  have hc' := sum_cone h5 hc hs0 hs1 (fun a q => psi (t * Xpos s i a q + -t * Xpos s j a q))
  simp only at hc'
  rw [hc']
  have l0 := sum_psi_of_eq (fun q => t * Xpos s i 0 q + -t * Xpos s j 0 q) (t * Ptab 0 s i j)
    (fun q => by unfold Xpos Ptab; ring)
  have l6 := sum_psi_of_eq (fun q => t * Xpos s i (6 * q) q + -t * Xpos s j (6 * q) q)
    (t * Ptab 6 s i j) (fun q => by unfold Xpos Ptab; ring)
  have ln6 := sum_psi_of_eq (fun q => t * Xpos s i (-(6 * q)) q + -t * Xpos s j (-(6 * q)) q)
    (t * Ptab (-6) s i j) (fun q => by unfold Xpos Ptab; ring)
  simp only at l0 l6 ln6
  rw [l0, l6, ln6, ite_mul_left ht, ite_mul_left ht, ite_mul_left ht, if_neg h0, if_neg h6,
    if_neg hn6]
  have h00 : psi (t * Xpos s i 0 0 + -t * Xpos s j 0 0) = 1 := by
    simp [Xpos, psi_zero]
  rw [h00]
  field_simp
  ring

/-- **A conjugate pure kernel on the cone** is `−2/p` on the antidiagonal. -/
theorem Sker'Z_neg (h5 : 5 ≤ p) (hc : c ≠ 0) (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) {i j : Fin 3}
    (h0 : Ptab 0 s i j ≠ 0) (h6 : Ptab 6 s i j ≠ 0) (hn6 : Ptab (-6) s i j ≠ 0) {t : ZMod p}
    (ht : t ≠ 0) : Sker'Z c s i j t (-t) = -(2 / (p : ℂ)) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  unfold Sker'Z
  simp only [sub_neg_eq_add, sub_add_cancel, and_self]
  have hc' := sum_cone h5 hc hs0 hs1 (fun a q => psi (-(t * Ypos s i a q) - -t * Ypos s j a q))
  simp only at hc'
  rw [hc']
  have l0 := sum_psi_of_eq (fun q => -(t * Ypos s i 0 q) - -t * Ypos s j 0 q)
    (-t * Ptab 0 s i j) (fun q => by unfold Ypos Ptab; ring)
  have l6 := sum_psi_of_eq (fun q => -(t * Ypos s i (6 * q) q) - -t * Ypos s j (6 * q) q)
    (-t * Ptab (-6) s i j) (fun q => by unfold Ypos Ptab; ring)
  have ln6 := sum_psi_of_eq (fun q => -(t * Ypos s i (-(6 * q)) q) - -t * Ypos s j (-(6 * q)) q)
    (-t * Ptab 6 s i j) (fun q => by unfold Ypos Ptab; ring)
  simp only at l0 l6 ln6
  rw [l0, l6, ln6, ite_neg_mul_left ht, ite_neg_mul_left ht, ite_neg_mul_left ht, if_neg h0,
    if_neg h6, if_neg hn6]
  have h00 : psi (-(t * Ypos s i 0 0) - -t * Ypos s j 0 0) = 1 := by
    simp [Ypos, psi_zero]
  rw [h00]
  field_simp
  ring

end values

/-! ### The Hessian row at `w_c` with the cone removed -/

lemma qM_add (α : ZMod p → ℂ) (K L : ZMod p → ZMod p → ℂ) :
    qM α (fun t t' => K t t' + L t t') = qM α K + qM α L := by
  unfold qM; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ => by rw [← Finset.sum_add_distrib]; simp only [mul_add]

lemma qS_add (α : ZMod p → ℂ) (K L : ZMod p → ZMod p → ℂ) :
    qS α (fun t t' => K t t' + L t t') = qS α K + qS α L := by
  unfold qS; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ => by rw [← Finset.sum_add_distrib]; simp only [mul_add]

lemma qS'_add (α : ZMod p → ℂ) (K L : ZMod p → ZMod p → ℂ) :
    qS' α (fun t t' => K t t' + L t t') = qS' α K + qS' α L := by
  unfold qS'; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ => by rw [← Finset.sum_add_distrib]; simp only [mul_add]

lemma sum_qM (α : ZMod p → ℂ) (K : Fin 3 → Fin 3 → ZMod p → ZMod p → ℂ) :
    ∑ i : Fin 3, ∑ j : Fin 3, qM α (K i j) = qM α (fun t t' => ∑ i, ∑ j, K i j t t') := by
  unfold qM
  simp_rw [Finset.mul_sum]
  set F : Fin 3 → Fin 3 → ZMod p → ZMod p → ℂ := fun i j t t' => α t * conj (α t') * K i j t t'
  change ∑ i, ∑ j, ∑ t, ∑ t', F i j t t' = ∑ t, ∑ t', ∑ i, ∑ j, F i j t t'
  calc ∑ i, ∑ j, ∑ t, ∑ t', F i j t t' = ∑ i, ∑ t, ∑ j, ∑ t', F i j t t' :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ t, ∑ i, ∑ j, ∑ t', F i j t t' := Finset.sum_comm
    _ = ∑ t, ∑ i, ∑ t', ∑ j, F i j t t' :=
        Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ t, ∑ t', ∑ i, ∑ j, F i j t t' := Finset.sum_congr rfl fun t _ => Finset.sum_comm

section rowsplit

variable {c s : ZMod p}

/-- The mixed forms on the cone: `(9 − 18/p) ‖α‖²`. -/
theorem sum_qM_MkerZ (h5 : 5 ≤ p) (hc : c ≠ 0) (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0)
    (α : ZMod p → ℂ) (hα : α 0 = 0) :
    ∑ i : Fin 3, ∑ j : Fin 3, qM α (MkerZ c s i j) = (9 - 18 / (p : ℂ)) * ∑ t, α t * conj (α t) := by
  rw [sum_qM, qM, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single t (fun t' _ ht' => by
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => MkerZ_off ht']
    simp) (by simp)]
  by_cases ht : t = 0
  · rw [ht, hα]; simp
  · rw [sum_MkerZ_diag h5 hc hs0 hs1 ht]; ring

/-- A pure form on the cone: `−(2/p) ∑ α_t α_{−t}`. -/
theorem qS_SkerZ (h5 : 5 ≤ p) (hc : c ≠ 0) (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) {i j : Fin 3}
    (h0 : Ptab 0 s i j ≠ 0) (h6 : Ptab 6 s i j ≠ 0) (hn6 : Ptab (-6) s i j ≠ 0)
    (α : ZMod p → ℂ) (hα : α 0 = 0) :
    qS α (SkerZ c s i j) = -(2 / (p : ℂ)) * ∑ t, α t * α (-t) := by
  rw [qS, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single (-t) (fun t' _ ht' => by rw [SkerZ_off ht', mul_zero]) (by simp)]
  by_cases ht : t = 0
  · rw [ht, hα]; simp
  · rw [SkerZ_neg h5 hc hs0 hs1 h0 h6 hn6 ht]; ring

/-- A conjugate pure form on the cone: `−(2/p) ∑ conj α_t conj α_{−t}`. -/
theorem qS'_Sker'Z (h5 : 5 ≤ p) (hc : c ≠ 0) (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) {i j : Fin 3}
    (h0 : Ptab 0 s i j ≠ 0) (h6 : Ptab 6 s i j ≠ 0) (hn6 : Ptab (-6) s i j ≠ 0)
    (α : ZMod p → ℂ) (hα : α 0 = 0) :
    qS' α (Sker'Z c s i j) = -(2 / (p : ℂ)) * ∑ t, conj (α t) * conj (α (-t)) := by
  rw [qS', Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single (-t) (fun t' _ ht' => by rw [Sker'Z_off ht', mul_zero]) (by simp)]
  by_cases ht : t = 0
  · rw [ht, hα]; simp
  · rw [Sker'Z_neg h5 hc hs0 hs1 h0 h6 hn6 ht]; ring

end rowsplit

lemma sum_normSq_alphaOf (a : EuclideanSpace ℝ (HIdx p)) :
    ∑ t, Complex.normSq (alphaOf a t) = ‖a‖ ^ 2 := by
  have h := sum_eq_sum_ne (fun t => ((Complex.normSq (alphaOf a t) : ℝ) : ℂ))
  simp only [alphaOf_zero, map_zero, Complex.ofReal_zero, sub_zero] at h
  have h' : ∑ t, Complex.normSq (alphaOf a t) =
      ∑ t : {t : ZMod p // t ≠ 0}, Complex.normSq (alphaOf a t.1) := by
    exact_mod_cast h.symm
  rw [h', EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [alphaOf, t.2, ne_eq, not_false_eq_true, dif_pos, Fin.sum_univ_two, Real.norm_eq_abs,
    sq_abs, Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.mul_im]
  ring

/-- The off-cone part of a Hessian row at `w_c`. -/
noncomputable def offCone (c s : ZMod p) (α : ZMod p → ℂ) : ℂ :=
  2 * ((qS α (SkerN c s 0 1) + qS α (SkerN c s 0 2) + qS α (SkerN c s 1 2)) +
    (∑ i : Fin 3, ∑ j : Fin 3, qM α (MkerN c s i j)) +
    (qS' α (Sker'N c s 0 1) + qS' α (Sker'N c s 0 2) + qS' α (Sker'N c s 1 2)))

/-- **A Hessian row at `w_c`, with the cone evaluated.** -/
theorem secondLine_wc_split {ρ : Type*} [Fintype ρ] (h5 : 5 ≤ p) (c : ZMod p) (hc : c ≠ 0)
    (rowOf : ρ → ZMod p) (hrow : ∀ r, rowOf r ≠ 0 ∧ rowOf r ≠ -1)
    (a : EuclideanSpace ℝ (HIdx p)) (r : ρ) :
    secondLine rowOf ((wc c : EuclideanSpace ℂ (ZMod p)) : ZMod p → ℂ)
        ((Φp c a : EuclideanSpace ℂ (ZMod p)) : ZMod p → ℂ) r =
      (offCone c (rowOf r) (alphaOf a)).re -
        24 / (p : ℝ) * (∑ t, alphaOf a t * alphaOf a (-t)).re -
        72 / ((p : ℝ) * ((p : ℝ) + 2)) * ‖a‖ ^ 2 := by
  set s := rowOf r with hs
  have hs0 : s ≠ 0 := (hrow r).1
  have hs1 : s + 1 ≠ 0 := fun h => (hrow r).2 (by linear_combination h)
  have hα := alphaOf_zero a
  set α := alphaOf a
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hp2 : (p : ℝ) + 2 ≠ 0 := by positivity
  rw [secondLine_wc h5 c rowOf (fun r => (hrow r).2) a r]
  have hM : ∀ i j, Mker c s i j = fun t t' => MkerZ c s i j t t' + MkerN c s i j t t' :=
    fun i j => funext₂ fun t t' => Mker_split c s i j t t'
  have hS : ∀ i j, Sker c s i j = fun t t' => SkerZ c s i j t t' + SkerN c s i j t t' :=
    fun i j => funext₂ fun t t' => Sker_split c s i j t t'
  have hS' : ∀ i j, Sker' c s i j = fun t t' => Sker'Z c s i j t t' + Sker'N c s i j t t' :=
    fun i j => funext₂ fun t t' => Sker'_split c s i j t t'
  simp only [← hs, hM, hS, hS', qM_add, qS_add, qS'_add, Finset.sum_add_distrib]
  rw [sum_qM_MkerZ h5 hc hs0 hs1 α hα,
    qS_SkerZ h5 hc hs0 hs1 (Ptab_0_01_ne h5 hs0 hs1) (Ptab_6_01_ne h5 hs0 hs1)
      (Ptab_n6_01_ne h5 hs0 hs1) α hα,
    qS_SkerZ h5 hc hs0 hs1 (Ptab_0_02_ne h5 hs0 hs1) (Ptab_6_02_ne h5 hs0 hs1)
      (Ptab_n6_02_ne h5 hs0 hs1) α hα,
    qS_SkerZ h5 hc hs0 hs1 (Ptab_0_12_ne h5 hs0 hs1) (Ptab_6_12_ne h5 hs0 hs1)
      (Ptab_n6_12_ne h5 hs0 hs1) α hα,
    qS'_Sker'Z h5 hc hs0 hs1 (Ptab_0_01_ne h5 hs0 hs1) (Ptab_6_01_ne h5 hs0 hs1)
      (Ptab_n6_01_ne h5 hs0 hs1) α hα,
    qS'_Sker'Z h5 hc hs0 hs1 (Ptab_0_02_ne h5 hs0 hs1) (Ptab_6_02_ne h5 hs0 hs1)
      (Ptab_n6_02_ne h5 hs0 hs1) α hα,
    qS'_Sker'Z h5 hc hs0 hs1 (Ptab_0_12_ne h5 hs0 hs1) (Ptab_6_12_ne h5 hs0 hs1)
      (Ptab_n6_12_ne h5 hs0 hs1) α hα]
  have hX : ∑ t, conj (α t) * conj (α (-t)) = conj (∑ t, α t * α (-t)) := by
    rw [map_sum]; simp only [map_mul]
  have hN : ∑ t, α t * conj (α t) = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [← sum_normSq_alphaOf a]; push_cast
    exact Finset.sum_congr rfl fun t _ => Complex.mul_conj _
  rw [hX, hN]
  set X := ∑ t, α t * α (-t)
  unfold offCone
  simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.neg_re, Complex.div_re,
    Complex.conj_re, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re,
    Complex.natCast_im, Complex.re_ofNat, Complex.im_ofNat, Complex.div_im, Complex.neg_im,
    Complex.mul_im, Complex.add_im, Complex.sub_im, Complex.conj_im, Complex.normSq_natCast]
  field_simp
  ring

/-! ### Frobenius bounds off the cone -/

lemma dd_sub_ne (h5 : 5 ≤ p) {s : ZMod p} (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) {i j : Fin 3}
    (hij : i ≠ j) : dd s i - dd s j ≠ 0 := by
  have h3 := three_ne (p := p) h5
  match i, j, hij with
  | 0, 0, h => exact absurd rfl h
  | 1, 1, h => exact absurd rfl h
  | 2, 2, h => exact absurd rfl h
  | 0, 1, _ =>
    show (1 + 2 * s) - (-2 - s) ≠ 0
    rw [show (1 + 2 * s) - (-2 - s) = 3 * (s + 1) by ring]; exact mul_ne_zero h3 hs1
  | 0, 2, _ =>
    show (1 + 2 * s) - (1 - s) ≠ 0
    rw [show (1 + 2 * s) - (1 - s) = 3 * s by ring]; exact mul_ne_zero h3 hs0
  | 1, 0, _ =>
    show (-2 - s) - (1 + 2 * s) ≠ 0
    rw [show (-2 - s) - (1 + 2 * s) = -(3 * (s + 1)) by ring]
    exact neg_ne_zero.mpr (mul_ne_zero h3 hs1)
  | 1, 2, _ =>
    show (-2 - s) - (1 - s) ≠ 0
    rw [show (-2 - s) - (1 - s) = -3 by ring]; exact neg_ne_zero.mpr h3
  | 2, 0, _ =>
    show (1 - s) - (1 + 2 * s) ≠ 0
    rw [show (1 - s) - (1 + 2 * s) = -(3 * s) by ring]
    exact neg_ne_zero.mpr (mul_ne_zero h3 hs0)
  | 2, 1, _ =>
    show (1 - s) - (-2 - s) ≠ 0
    rw [show (1 - s) - (-2 - s) = 3 by ring]; exact h3

lemma vdir_ne {s : ZMod p} (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) (i : Fin 3) : vdir s i ≠ 0 := by
  match i with
  | 0 => exact one_ne_zero
  | 1 => exact hs0
  | 2 =>
    show -1 - s ≠ 0
    rw [show -1 - s = -(s + 1) by ring]; exact neg_ne_zero.mpr hs1

section frob

variable {c s : ZMod p}

lemma kap_eq_k (c s a q : ZMod p) :
    kap c s a q = (c * 3 * s * (s + 1)) * a * (36 * q ^ 2 - a ^ 2) := by
  unfold kap; ring

lemma sum_prod_eq (f : ZMod p → ZMod p → ℂ) :
    ∑ a : ZMod p, ∑ q : ZMod p, f a q = ∑ x : ZMod p × ZMod p, f x.1 x.2 :=
  (Fintype.sum_prod_type' f).symm

/-- **Off the cone, a mixed kernel has Frobenius norm squared at most `3p`.** -/
theorem frob_MkerN (h5 : 5 ≤ p) (hc : c ≠ 0) (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) (i j : Fin 3) :
    ∑ t : ZMod p, ∑ t' : ZMod p, Complex.normSq (MkerN c s i j t t') ≤ 3 * p := by
  have h2 := two_ne (p := p) h5
  have h3 := three_ne (p := p) h5
  have hk : c * 3 * s * (s + 1) ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hc h3) hs0) hs1
  have key := frob_level (fun x => kap c s x.1 x.2) (fun x => Xpos s i x.1 x.2)
    (fun x => -Ypos s j x.1 x.2) (-1) (by ring) (fun lam hl μ => by
      refine le_trans (card_le_card fun x hx => ?_)
        (card_line_level_le h5 _ hk lam hl (-(vdir s i + vdir s j) / 2) (dd s i - dd s j) μ ?_)
      · simp only [mem_filter, mem_univ, true_and] at hx ⊢
        obtain ⟨h1, h2'⟩ := hx
        refine ⟨by rw [← h1, kap_eq_k], ?_⟩
        rw [← h2']; unfold Xpos Ypos; ring
      · by_cases hij : i = j
        · subst hij
          left
          rw [show -(vdir s i + vdir s i) / 2 = -vdir s i by field_simp; ring]
          exact neg_ne_zero.mpr (vdir_ne hs0 hs1 i)
        · exact Or.inr (dd_sub_ne h5 hs0 hs1 hij))
  refine le_trans (le_of_eq ?_) key
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
  congr 1
  unfold MkerN
  rw [sum_prod_eq]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  refine if_congr (by rw [neg_one_mul, ← sub_eq_add_neg]) (by ring_nf) rfl

/-- **Off the cone, a pure kernel has Frobenius norm squared at most `3p`.** -/
theorem frob_SkerN (h5 : 5 ≤ p) (hc : c ≠ 0) (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) {i j : Fin 3}
    (hij : i ≠ j) :
    ∑ t : ZMod p, ∑ t' : ZMod p, Complex.normSq (SkerN c s i j t t') ≤ 3 * p := by
  have h3 := three_ne (p := p) h5
  have hk : c * 3 * s * (s + 1) ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hc h3) hs0) hs1
  have key := frob_level (fun x => kap c s x.1 x.2) (fun x => Xpos s i x.1 x.2)
    (fun x => Xpos s j x.1 x.2) 1 (by ring) (fun lam hl μ => by
      refine le_trans (card_le_card fun x hx => ?_)
        (card_line_level_le h5 _ hk lam hl (-(vdir s i - vdir s j) / 2) (dd s i - dd s j) μ
          (Or.inr (dd_sub_ne h5 hs0 hs1 hij)))
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      obtain ⟨h1, h2'⟩ := hx
      refine ⟨by rw [← h1, kap_eq_k], ?_⟩
      rw [← h2']; unfold Xpos; ring)
  refine le_trans (le_of_eq ?_) key
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
  congr 1
  unfold SkerN
  rw [sum_prod_eq]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  refine if_congr (by rw [one_mul]) rfl rfl

/-- **Off the cone, a conjugate pure kernel has Frobenius norm squared at most `3p`.** -/
theorem frob_Sker'N (h5 : 5 ≤ p) (hc : c ≠ 0) (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) {i j : Fin 3}
    (hij : i ≠ j) :
    ∑ t : ZMod p, ∑ t' : ZMod p, Complex.normSq (Sker'N c s i j t t') ≤ 3 * p := by
  have h3 := three_ne (p := p) h5
  have hk : -(c * 3 * s * (s + 1)) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero hc h3) hs0) hs1)
  have key := frob_level (fun x => -kap c s x.1 x.2) (fun x => -Ypos s i x.1 x.2)
    (fun x => -Ypos s j x.1 x.2) 1 (by ring) (fun lam hl μ => by
      refine le_trans (card_le_card fun x hx => ?_)
        (card_line_level_le h5 _ hk lam hl (-(vdir s i - vdir s j) / 2) (-(dd s i - dd s j)) μ
          (Or.inr (neg_ne_zero.mpr (dd_sub_ne h5 hs0 hs1 hij))))
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      obtain ⟨h1, h2'⟩ := hx
      refine ⟨by rw [← h1, kap_eq_k]; ring, ?_⟩
      rw [← h2']; unfold Ypos; ring)
  refine le_trans (le_of_eq ?_) key
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
  congr 1
  unfold Sker'N
  rw [sum_prod_eq]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  refine if_congr ⟨fun ⟨h1, h2⟩ => ⟨neg_ne_zero.mpr h1, by linear_combination -h2⟩,
    fun ⟨h1, h2⟩ => ⟨neg_ne_zero.mp h1, by linear_combination -h2⟩⟩ (by ring_nf) rfl

end frob

end CliffordOrbit
