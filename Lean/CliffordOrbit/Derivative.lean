import CliffordOrbit.Quartic
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The derivative at the quartic state

`PhaseDesigns.pdf`, Part II, Section 1. For `t ≠ 0` put `d_t(j) = w_c(j) e(tj)` and
`B_v(q) = ∑_{u ∈ H, V C(u) = q} e(v · u / 6)`, where `H = {u : u₁ + u₂ + u₃ = 0}`,
`C(u) = u₁u₂u₃` and `V = C(v)`. With `q = 2t⁴/(3c)`, the derivative of `F_v` at `w_c` is
`6 Re B_v(q)/p` along `d_t` and `−6 Im B_v(q)/p` along `i d_t`.

This file proves the line-test part: `lineTestD_wq` computes the first variation of `R_v` at
`w_c` along `α d_t` as `(3/p²)(α B_v(q) + conj(α B_v(q)))`.
-/

open Finset ComplexConjugate

namespace CliffordOrbit

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### Sums over the admissible pairs -/

open Classical in
/-- The admissible pairs `(A, B)` are `(J − av/2, J + av/2)` with `v · J = 0`. -/
lemma sum_pairs_eq (h2 : (2 : ZMod p) ≠ 0) (v : Fin 3 → ZMod p) (hv : v 0 ≠ 0)
    (f : (Fin 3 → ZMod p) → (Fin 3 → ZMod p) → ℂ) :
    (∑ A : Fin 3 → ZMod p, ∑ B : Fin 3 → ZMod p,
      if (∃ t : ZMod p, ∀ j, B j - A j = t * v j) ∧ ∑ j, v j * (A j + B j) = 0 then f A B
      else 0) =
    ∑ a : ZMod p, ∑ J : Fin 3 → ZMod p,
      if ∑ i, v i * J i = 0 then
        f (fun i => J i - v i * a / 2) (fun i => J i + v i * a / 2)
      else 0 := by
  let e : (Fin 3 → ZMod p) × (Fin 3 → ZMod p) ≃ (Fin 3 → ZMod p) × (Fin 3 → ZMod p) :=
    { toFun := fun JK => (fun i => JK.1 i - JK.2 i / 2, fun i => JK.1 i + JK.2 i / 2)
      invFun := fun AB => (fun i => (AB.1 i + AB.2 i) / 2, fun i => AB.2 i - AB.1 i)
      left_inv := fun JK => by
        ext i
        · simp only; field_simp; ring
        · simp only; field_simp; ring
      right_inv := fun AB => by
        ext i
        · simp only; field_simp; ring
        · simp only; field_simp; ring }
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e, Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_comm]
  have hcond : ∀ J K : Fin 3 → ZMod p,
      ((∃ t : ZMod p, ∀ j, (J j + K j / 2) - (J j - K j / 2) = t * v j) ∧
        ∑ j, v j * ((J j - K j / 2) + (J j + K j / 2)) = 0) ↔
      (∃ t : ZMod p, K = t • v) ∧ ∑ i, v i * J i = 0 := by
    intro J K
    have hK : ∀ j, (J j + K j / 2) - (J j - K j / 2) = K j := fun j => by field_simp; ring
    have hS : ∑ j, v j * ((J j - K j / 2) + (J j + K j / 2)) = 2 * ∑ i, v i * J i := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun j _ => ?_
      ring
    simp only [hK, hS, mul_eq_zero, h2, false_or]
    constructor
    · rintro ⟨⟨t, ht⟩, hs⟩
      exact ⟨⟨t, funext fun j => by simp [ht j]⟩, hs⟩
    · rintro ⟨⟨t, rfl⟩, hs⟩
      exact ⟨⟨t, fun j => by simp⟩, hs⟩
  have hinj : Function.Injective (fun a : ZMod p => a • v) := by
    intro a b hab
    have := congrFun hab 0
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact mul_right_cancel₀ hv this
  have himage : (univ.filter fun K : Fin 3 → ZMod p => ∃ t : ZMod p, K = t • v) =
      univ.image (fun a : ZMod p => a • v) := by
    ext K
    simp [eq_comm]
  refine Fintype.sum_congr _ _ fun J => ?_
  simp only [e, Equiv.coe_fn_mk]
  simp_rw [hcond, ite_and]
  rw [← Finset.sum_filter, himage, Finset.sum_image (fun a _ b _ h => hinj h)]
  refine Fintype.sum_congr _ _ fun a => ?_
  refine if_congr Iff.rfl ?_ rfl
  congr 1 <;> funext i <;> simp only [Pi.smul_apply, smul_eq_mul] <;> ring

/-! ### The cubic sums `B_v(q)` -/

/-- `B_v(q) = ∑_{u₁+u₂+u₃ = 0, C(v) C(u) = q} e(v · u / 6)`. -/
noncomputable def Bsum (v : Fin 3 → ZMod p) (q : ZMod p) : ℂ :=
  ∑ u : Fin 3 → ZMod p,
    if ∑ i, u i = 0 ∧ (∏ i, v i) * (∏ i, u i) = q then psi ((∑ i, v i * u i) / 6) else 0

/-- The same sum with the phase scaled by `l`. -/
noncomputable def Ssum (v : Fin 3 → ZMod p) (q l : ZMod p) : ℂ :=
  ∑ u : Fin 3 → ZMod p,
    if ∑ i, u i = 0 ∧ (∏ i, v i) * (∏ i, u i) = q then psi (l * (∑ i, v i * u i) / 6) else 0

lemma bijective_smul (l : ZMod p) (hl : l ≠ 0) :
    Function.Bijective (fun u : Fin 3 → ZMod p => l • u) := by
  refine Function.Injective.bijective_of_finite fun u u' h => ?_
  funext i
  have := congrFun h i
  simp only [Pi.smul_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ hl this

/-- Scaling `u` by `l` moves the phase factor `l` into the level: `S(v, q, l) = B_v(l³ q)`. -/
lemma Ssum_eq (v : Fin 3 → ZMod p) (q l : ZMod p) (hl : l ≠ 0) :
    Ssum v q l = Bsum v (l ^ 3 * q) := by
  unfold Ssum Bsum
  refine Fintype.sum_bijective _ (bijective_smul l hl) _ _ fun u => ?_
  simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three, Fin.prod_univ_three]
  refine if_congr ?_ (by congr 1; ring) rfl
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by linear_combination l * h1, by linear_combination l ^ 3 * h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have : l * (u 0 + u 1 + u 2) = 0 := by linear_combination h1
      exact (mul_eq_zero.mp this).resolve_left hl
    · have : l ^ 3 * ((v 0 * v 1 * v 2) * (u 0 * u 1 * u 2) - q) = 0 := by
        linear_combination h2
      have := (mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 hl)
      linear_combination this

lemma Bsum_perm (v : Fin 3 → ZMod p) (σ : Equiv.Perm (Fin 3)) (q : ZMod p) :
    Bsum (v ∘ σ) q = Bsum v q := by
  unfold Bsum
  refine Fintype.sum_bijective (fun u => u ∘ σ.symm)
    ⟨fun u u' h => by
      funext i
      have := congrFun h (σ i)
      simpa using this,
     fun u => ⟨u ∘ σ, by funext i; simp⟩⟩ _ _ fun u => ?_
  have hs : ∑ i, (u ∘ σ.symm) i = ∑ i, u i := Equiv.sum_comp σ.symm u
  have hpu : ∏ i, (u ∘ σ.symm) i = ∏ i, u i := Equiv.prod_comp σ.symm u
  have hpv : ∏ i, (v ∘ σ) i = ∏ i, v i := Equiv.prod_comp σ v
  have hd : ∑ i, (v ∘ σ) i * u i = ∑ i, v i * (u ∘ σ.symm) i := by
    rw [← Equiv.sum_comp σ (fun i => v i * (u ∘ σ.symm) i)]
    simp
  rw [hs, hpu, hpv, hd]

lemma conj_Bsum (v : Fin 3 → ZMod p) (q : ZMod p) : conj (Bsum v q) = Bsum v (-q) := by
  unfold Bsum
  rw [map_sum]
  refine Fintype.sum_bijective (fun u => -u)
    ⟨fun u u' h => neg_injective h, fun u => ⟨-u, neg_neg u⟩⟩ _ _ fun u => ?_
  simp only [Pi.neg_apply, Fin.sum_univ_three, Fin.prod_univ_three]
  rw [apply_ite conj, map_zero, conj_psi]
  refine if_congr ?_ (by congr 1; ring) rfl
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination -h1, by linear_combination -h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination -h1, by linear_combination -h2⟩

/-- The plane `H` is `{(a − 6q, a + 6q, −2a)}`, one point for each `(a, q)`. -/
lemma sum_aq_eq (h2 : (2 : ZMod p) ≠ 0) (h3 : (3 : ZMod p) ≠ 0) (f : (Fin 3 → ZMod p) → ℂ) :
    ∑ a : ZMod p, ∑ q : ZMod p, f ![a - 6 * q, a + 6 * q, -2 * a] =
      ∑ u : Fin 3 → ZMod p, if ∑ i, u i = 0 then f u else 0 := by
  classical
  have h12 : (12 : ZMod p) ≠ 0 := by
    have : (12 : ZMod p) = 2 * 2 * 3 := by norm_num
    rw [this]; exact mul_ne_zero (mul_ne_zero h2 h2) h3
  set φ : ZMod p × ZMod p → (Fin 3 → ZMod p) := fun x => ![x.1 - 6 * x.2, x.1 + 6 * x.2, -2 * x.1]
    with hφ
  have hinj : Function.Injective φ := by
    rintro ⟨a, q⟩ ⟨a', q'⟩ he
    have e2 : -2 * a = -2 * a' := congrFun he 2
    have e0 : a - 6 * q = a' - 6 * q' := congrFun he 0
    have e1 : a + 6 * q = a' + 6 * q' := congrFun he 1
    have ha : a = a' := by
      have : 2 * (a - a') = 0 := by linear_combination -e2
      have := (mul_eq_zero.mp this).resolve_left h2
      linear_combination this
    subst ha
    have : 12 * (q - q') = 0 := by
      linear_combination e1 - e0
    have := (mul_eq_zero.mp this).resolve_left h12
    rw [show q = q' by linear_combination this]
  have himage : univ.filter (fun u : Fin 3 → ZMod p => ∑ i, u i = 0) = univ.image φ := by
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_image, Prod.exists]
    constructor
    · intro hu
      simp only [Fin.sum_univ_three] at hu
      obtain ⟨a, ha⟩ : ∃ a : ZMod p, -2 * a = u 2 := ⟨-(u 2) / 2, by field_simp⟩
      obtain ⟨q, hq⟩ : ∃ q : ZMod p, 12 * q = u 1 - u 0 := ⟨(u 1 - u 0) / 12, by field_simp⟩
      refine ⟨a, q, ?_⟩
      funext i
      fin_cases i
      · simp [hφ]
        apply mul_left_cancel₀ h2
        linear_combination -hu - ha - hq
      · simp [hφ]
        apply mul_left_cancel₀ h2
        linear_combination -hu - ha + hq
      · simp [hφ]
        linear_combination ha
    · rintro ⟨a, q, rfl⟩
      simp [hφ, Fin.sum_univ_three]
      ring
  rw [← Finset.sum_filter, himage, Finset.sum_image (fun x _ y _ hxy => hinj hxy),
    Fintype.sum_prod_type]

/-! ### The first variation of a line test -/

/-- The six marked slots of one admissible pair: `d/dε` of `∏ (z + εy)_{A_i} conj ∏ (z + εy)_{B_i}`
at `ε = 0`. -/
noncomputable def varTerm (z y : ZMod p → ℂ) (A B : Fin 3 → ZMod p) : ℂ :=
  (y (A 0) * z (A 1) * z (A 2) + z (A 0) * y (A 1) * z (A 2) + z (A 0) * z (A 1) * y (A 2)) *
      conj (z (B 0) * z (B 1) * z (B 2)) +
    z (A 0) * z (A 1) * z (A 2) *
      conj (y (B 0) * z (B 1) * z (B 2) + z (B 0) * y (B 1) * z (B 2) +
        z (B 0) * z (B 1) * y (B 2))

open Classical in
/-- The first variation of the line test `R_s` at `z` along `y`. -/
noncomputable def lineTestD (s : ZMod p) (z y : ZMod p → ℂ) : ℂ :=
  ∑ A : Fin 3 → ZMod p, ∑ B : Fin 3 → ZMod p,
    if (∃ t : ZMod p, ∀ j, B j - A j = t * vdir s j) ∧ ∑ j, vdir s j * (A j + B j) = 0 then
      varTerm z y A B
    else 0

/-- `d_t(j) = w_c(j) e(tj)`. -/
noncomputable def dt (c t : ZMod p) (j : ZMod p) : ℂ := wq c j * psi (t * j)

lemma varTerm_wq (c t : ZMod p) (α : ℂ) (A B : Fin 3 → ZMod p) :
    varTerm (wq c) (fun j => α * dt c t j) A B =
      (∏ i, (wq c (A i) * conj (wq c (B i)))) *
        (α * (psi (t * A 0) + psi (t * A 1) + psi (t * A 2)) +
          conj α * (psi (-(t * B 0)) + psi (-(t * B 1)) + psi (-(t * B 2)))) := by
  unfold varTerm dt
  simp only [map_mul, map_add, conj_psi, Fin.prod_univ_three]
  ring

lemma prod_wq_param (h2 : (2 : ZMod p) ≠ 0) (c s h q a : ZMod p) :
    ∏ i, (wq c (h + q * dd s i - vdir s i * a / 2) * conj (wq c (h + q * dd s i + vdir s i * a / 2)))
      = psi (h * (c * (3 * s * (s + 1) * a * (36 * q ^ 2 - a ^ 2)))) / (p : ℂ) ^ 3 := by
  simp only [wq_mul_conj, Fin.prod_univ_three]
  rw [div_mul_div_comm, div_mul_div_comm, ← psi_add, ← psi_add]
  congr 1
  · congr 1
    simp only [dd, vdir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    field_simp
    ring
  · ring

lemma sum_h_psi (κ' t X : ZMod p) :
    ∑ h : ZMod p, psi (h * κ') * psi (t * (h + X)) =
      if κ' + t = 0 then (p : ℂ) * psi (t * X) else 0 := by
  have e : ∀ h : ZMod p, psi (h * κ') * psi (t * (h + X)) = psi (h * (κ' + t)) * psi (t * X) :=
    fun h => by rw [← psi_add, ← psi_add]; congr 1; ring
  simp_rw [e]
  rw [← Finset.sum_mul, sum_psi_mul]
  split_ifs <;> simp

/-- The permutation for a marked `A` slot. -/
def permA (k : Fin 3) : Equiv.Perm (Fin 3) := ![Equiv.swap 0 2, Equiv.swap 1 2, Equiv.swap 0 1] k

/-- The permutation for a marked `B` slot. -/
def permB (k : Fin 3) : Equiv.Perm (Fin 3) :=
  ![⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩, ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩,
    1] k

lemma slotA (h2 : (2 : ZMod p) ≠ 0) (h3 : (3 : ZMod p) ≠ 0) (c : ZMod p) (hc : c ≠ 0)
    (s t : ZMod p) (ht : t ≠ 0) (k : Fin 3) :
    ∑ a : ZMod p, ∑ q : ZMod p,
      (if c * (3 * s * (s + 1) * a * (36 * q ^ 2 - a ^ 2)) + t = 0 then
        psi (t * (q * dd s k - vdir s k * a / 2)) else 0) =
      Bsum (vdir s) (2 * t ^ 4 / (3 * c)) := by
  have h6 : (6 : ZMod p) ≠ 0 := by
    have : (6 : ZMod p) = 2 * 3 := by norm_num
    rw [this]; exact mul_ne_zero h2 h3
  set w := vdir s ∘ permA k with hw
  have hV : ∏ i, w i = s * (-1 - s) := by
    simp only [hw, Function.comp_apply]
    rw [Equiv.prod_comp (permA k) (vdir s)]
    simp [Fin.prod_univ_three, vdir]
  set F : (Fin 3 → ZMod p) → ℂ := fun u => if (∏ i, w i) * (∏ i, u i) = 2 * t / (3 * c) then
    psi (t * (∑ i, w i * u i) / 6) else 0 with hF
  have key : ∀ a q : ZMod p,
      (if c * (3 * s * (s + 1) * a * (36 * q ^ 2 - a ^ 2)) + t = 0 then
        psi (t * (q * dd s k - vdir s k * a / 2)) else 0) = F ![a - 6 * q, a + 6 * q, -2 * a] := by
    intro a q
    rw [hF]
    refine if_congr ?_ ?_ rfl
    · rw [hV, Fin.prod_univ_three, eq_div_iff (mul_ne_zero h3 hc)]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      constructor
      · intro h
        linear_combination (-2) * h
      · intro h
        have : 2 * (c * (3 * s * (s + 1) * a * (36 * q ^ 2 - a ^ 2)) + t) = 0 := by
          linear_combination -h
        exact (mul_eq_zero.mp this).resolve_left h2
    · congr 1
      rw [hw]
      fin_cases k <;>
        simp [permA, dd, vdir, Fin.sum_univ_three, Equiv.swap_apply_def] <;> field_simp <;> ring
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun q _ => key a q, sum_aq_eq h2 h3 F]
  have : (∑ u : Fin 3 → ZMod p, if ∑ i, u i = 0 then F u else 0) =
      Ssum w (2 * t / (3 * c)) t := by
    unfold Ssum
    refine Fintype.sum_congr _ _ fun u => ?_
    rw [hF, ite_and]
  rw [this, Ssum_eq _ _ _ ht, hw, Bsum_perm]
  congr 1
  field_simp

lemma slotB (h2 : (2 : ZMod p) ≠ 0) (h3 : (3 : ZMod p) ≠ 0) (c : ZMod p) (hc : c ≠ 0)
    (s t : ZMod p) (ht : t ≠ 0) (k : Fin 3) :
    ∑ a : ZMod p, ∑ q : ZMod p,
      (if c * (3 * s * (s + 1) * a * (36 * q ^ 2 - a ^ 2)) - t = 0 then
        psi (-(t * (q * dd s k + vdir s k * a / 2))) else 0) =
      conj (Bsum (vdir s) (2 * t ^ 4 / (3 * c))) := by
  have h6 : (6 : ZMod p) ≠ 0 := by
    have : (6 : ZMod p) = 2 * 3 := by norm_num
    rw [this]; exact mul_ne_zero h2 h3
  set w := vdir s ∘ permB k with hw
  have hV : ∏ i, w i = s * (-1 - s) := by
    simp only [hw, Function.comp_apply]
    rw [Equiv.prod_comp (permB k) (vdir s)]
    simp [Fin.prod_univ_three, vdir]
  set F : (Fin 3 → ZMod p) → ℂ := fun u => if (∏ i, w i) * (∏ i, u i) = -2 * t / (3 * c) then
    psi (t * (∑ i, w i * u i) / 6) else 0 with hF
  have key : ∀ a q : ZMod p,
      (if c * (3 * s * (s + 1) * a * (36 * q ^ 2 - a ^ 2)) - t = 0 then
        psi (-(t * (q * dd s k + vdir s k * a / 2))) else 0) =
      F ![a - 6 * q, a + 6 * q, -2 * a] := by
    intro a q
    rw [hF]
    refine if_congr ?_ ?_ rfl
    · rw [hV, Fin.prod_univ_three, eq_div_iff (mul_ne_zero h3 hc)]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      constructor
      · intro h
        linear_combination (-2) * h
      · intro h
        have : 2 * (c * (3 * s * (s + 1) * a * (36 * q ^ 2 - a ^ 2)) - t) = 0 := by
          linear_combination -h
        exact (mul_eq_zero.mp this).resolve_left h2
    · congr 1
      rw [hw]
      fin_cases k <;>
        simp [permB, dd, vdir, Fin.sum_univ_three] <;> field_simp <;> ring
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun q _ => key a q, sum_aq_eq h2 h3 F]
  have : (∑ u : Fin 3 → ZMod p, if ∑ i, u i = 0 then F u else 0) =
      Ssum w (-2 * t / (3 * c)) t := by
    unfold Ssum
    refine Fintype.sum_congr _ _ fun u => ?_
    rw [hF, ite_and]
  rw [this, Ssum_eq _ _ _ ht, hw, Bsum_perm, conj_Bsum]
  congr 1
  field_simp

/-- **The first variation at the quartic state.** Along `α d_t`, `t ≠ 0`, the line test
`R_s` changes at rate `(3/p²)(α B + conj(α B))` with `B = B_v(2t⁴/(3c))`. -/
theorem lineTestD_wq (h5 : 5 ≤ p) (c : ZMod p) (hc : c ≠ 0) (s : ZMod p) (hs1 : s ≠ -1)
    (t : ZMod p) (ht : t ≠ 0) (α : ℂ) :
    lineTestD s (wq c) (fun j => α * dt c t j) =
      3 / (p : ℂ) ^ 2 * (α * Bsum (vdir s) (2 * t ^ 4 / (3 * c)) +
        conj (α * Bsum (vdir s) (2 * t ^ 4 / (3 * c)))) := by
  have h2 := two_ne (p := p) h5
  have h3 := three_ne (p := p) h5
  have hs1' : s + 1 ≠ 0 := fun h => hs1 (by linear_combination h)
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  set κ : ZMod p → ZMod p → ZMod p := fun a q => c * (3 * s * (s + 1) * a * (36 * q ^ 2 - a ^ 2))
    with hκ
  set X : Fin 3 → ZMod p → ZMod p → ZMod p := fun k a q => q * dd s k - vdir s k * a / 2 with hX
  set Y : Fin 3 → ZMod p → ZMod p → ZMod p := fun k a q => q * dd s k + vdir s k * a / 2 with hY
  unfold lineTestD
  rw [sum_pairs_eq h2 (vdir s) (by simp [vdir]) (varTerm (wq c) (fun j => α * dt c t j))]
  -- the sum over `J ∈ v^⊥`, in the coordinates `(h, q)`
  have hJ : ∀ a : ZMod p, (∑ J : Fin 3 → ZMod p, if ∑ i, vdir s i * J i = 0 then
      varTerm (wq c) (fun j => α * dt c t j) (fun i => J i - vdir s i * a / 2)
        (fun i => J i + vdir s i * a / 2) else 0) =
      ∑ q : ZMod p, ∑ h : ZMod p, psi (h * κ a q) / (p : ℂ) ^ 3 *
        (α * (psi (t * (h + X 0 a q)) + psi (t * (h + X 1 a q)) + psi (t * (h + X 2 a q))) +
          conj α * (psi (-(t * (h + Y 0 a q))) + psi (-(t * (h + Y 1 a q))) +
            psi (-(t * (h + Y 2 a q))))) := by
    intro a
    rw [sum_perp h3 s hs1', Finset.sum_comm]
    refine sum_congr rfl fun q _ => sum_congr rfl fun h _ => ?_
    rw [varTerm_wq]
    simp only []
    rw [prod_wq_param h2]
    simp only [hX, hY, hκ, add_sub_assoc, add_assoc]
  -- the sum over `h`
  have e1 : ∀ (κ' Z : ZMod p), ∑ h : ZMod p, psi (h * κ') / (p : ℂ) ^ 3 * psi (t * (h + Z)) =
      (p : ℂ) / (p : ℂ) ^ 3 * (if κ' + t = 0 then psi (t * Z) else 0) := by
    intro κ' Z
    have : ∀ h : ZMod p, psi (h * κ') / (p : ℂ) ^ 3 * psi (t * (h + Z)) =
        (psi (h * κ') * psi (t * (h + Z))) / (p : ℂ) ^ 3 := fun h => by ring
    simp_rw [this]
    rw [← Finset.sum_div, sum_h_psi]
    split_ifs <;> ring
  have e2 : ∀ (κ' Z : ZMod p), ∑ h : ZMod p, psi (h * κ') / (p : ℂ) ^ 3 * psi (-(t * (h + Z))) =
      (p : ℂ) / (p : ℂ) ^ 3 * (if κ' - t = 0 then psi (-(t * Z)) else 0) := by
    intro κ' Z
    have : ∀ h : ZMod p, psi (h * κ') / (p : ℂ) ^ 3 * psi (-(t * (h + Z))) =
        (psi (h * κ') * psi (-t * (h + Z))) / (p : ℂ) ^ 3 := fun h => by rw [neg_mul]; ring
    simp_rw [this]
    rw [← Finset.sum_div, sum_h_psi, ← sub_eq_add_neg, neg_mul]
    split_ifs <;> ring
  have hh : ∀ a q : ZMod p, (∑ h : ZMod p, psi (h * κ a q) / (p : ℂ) ^ 3 *
        (α * (psi (t * (h + X 0 a q)) + psi (t * (h + X 1 a q)) + psi (t * (h + X 2 a q))) +
          conj α * (psi (-(t * (h + Y 0 a q))) + psi (-(t * (h + Y 1 a q))) +
            psi (-(t * (h + Y 2 a q)))))) =
      (p : ℂ) / (p : ℂ) ^ 3 *
        (α * ((if κ a q + t = 0 then psi (t * X 0 a q) else 0) +
            (if κ a q + t = 0 then psi (t * X 1 a q) else 0) +
            (if κ a q + t = 0 then psi (t * X 2 a q) else 0)) +
          conj α * ((if κ a q - t = 0 then psi (-(t * Y 0 a q)) else 0) +
            (if κ a q - t = 0 then psi (-(t * Y 1 a q)) else 0) +
            (if κ a q - t = 0 then psi (-(t * Y 2 a q)) else 0))) := by
    intro a q
    have split : ∀ h : ZMod p, psi (h * κ a q) / (p : ℂ) ^ 3 *
        (α * (psi (t * (h + X 0 a q)) + psi (t * (h + X 1 a q)) + psi (t * (h + X 2 a q))) +
          conj α * (psi (-(t * (h + Y 0 a q))) + psi (-(t * (h + Y 1 a q))) +
            psi (-(t * (h + Y 2 a q))))) =
        α * (psi (h * κ a q) / (p : ℂ) ^ 3 * psi (t * (h + X 0 a q))) +
        α * (psi (h * κ a q) / (p : ℂ) ^ 3 * psi (t * (h + X 1 a q))) +
        α * (psi (h * κ a q) / (p : ℂ) ^ 3 * psi (t * (h + X 2 a q))) +
        conj α * (psi (h * κ a q) / (p : ℂ) ^ 3 * psi (-(t * (h + Y 0 a q)))) +
        conj α * (psi (h * κ a q) / (p : ℂ) ^ 3 * psi (-(t * (h + Y 1 a q)))) +
        conj α * (psi (h * κ a q) / (p : ℂ) ^ 3 * psi (-(t * (h + Y 2 a q)))) := fun h => by
      ring
    simp_rw [split]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, e1, e2]
    ring
  simp_rw [hJ, hh]
  -- the six slot sums
  have hA : ∀ k : Fin 3, (∑ a : ZMod p, ∑ q : ZMod p,
      if κ a q + t = 0 then psi (t * X k a q) else 0) = Bsum (vdir s) (2 * t ^ 4 / (3 * c)) := by
    intro k
    simp only [hκ, hX]
    exact slotA h2 h3 c hc s t ht k
  have hB : ∀ k : Fin 3, (∑ a : ZMod p, ∑ q : ZMod p,
      if κ a q - t = 0 then psi (-(t * Y k a q)) else 0) =
      conj (Bsum (vdir s) (2 * t ^ 4 / (3 * c))) := by
    intro k
    simp only [hκ, hY]
    exact slotB h2 h3 c hc s t ht k
  have hsum : (∑ a : ZMod p, ∑ q : ZMod p, (p : ℂ) / (p : ℂ) ^ 3 *
        (α * ((if κ a q + t = 0 then psi (t * X 0 a q) else 0) +
            (if κ a q + t = 0 then psi (t * X 1 a q) else 0) +
            (if κ a q + t = 0 then psi (t * X 2 a q) else 0)) +
          conj α * ((if κ a q - t = 0 then psi (-(t * Y 0 a q)) else 0) +
            (if κ a q - t = 0 then psi (-(t * Y 1 a q)) else 0) +
            (if κ a q - t = 0 then psi (-(t * Y 2 a q)) else 0)))) =
      (p : ℂ) / (p : ℂ) ^ 3 *
        (α * ((∑ a : ZMod p, ∑ q : ZMod p, if κ a q + t = 0 then psi (t * X 0 a q) else 0) +
            (∑ a : ZMod p, ∑ q : ZMod p, if κ a q + t = 0 then psi (t * X 1 a q) else 0) +
            (∑ a : ZMod p, ∑ q : ZMod p, if κ a q + t = 0 then psi (t * X 2 a q) else 0)) +
          conj α * ((∑ a : ZMod p, ∑ q : ZMod p, if κ a q - t = 0 then psi (-(t * Y 0 a q)) else 0) +
            (∑ a : ZMod p, ∑ q : ZMod p, if κ a q - t = 0 then psi (-(t * Y 1 a q)) else 0) +
            (∑ a : ZMod p, ∑ q : ZMod p,
              if κ a q - t = 0 then psi (-(t * Y 2 a q)) else 0))) := by
    simp only [Finset.mul_sum, Finset.sum_add_distrib, mul_add]
  rw [hsum, hA, hA, hA, hB, hB, hB, map_mul]
  field_simp
  ring

/-! ### From the first variation to the derivative -/

lemma hasDerivAt_line (z w : ℂ) :
    HasDerivAt (fun ε : ℝ => z + (ε : ℂ) * w) w 0 := by
  have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const w).const_add z
  simpa using this

lemma hasDerivAt_conj {f : ℝ → ℂ} {f' : ℂ} (hf : HasDerivAt f f' 0) :
    HasDerivAt (fun ε => conj (f ε)) (conj f') 0 := by
  have := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt (x := f 0)).comp_hasDerivAt 0 hf
  simpa using this

/-- The line test is differentiable along lines, with derivative the first variation. -/
lemma hasDerivAt_lineTest (s : ZMod p) (z y : ZMod p → ℂ) :
    HasDerivAt (fun ε : ℝ => lineTest s (fun j => z j + (ε : ℂ) * y j)) (lineTestD s z y) 0 := by
  classical
  unfold lineTest lineTestD
  refine HasDerivAt.fun_sum fun A _ => HasDerivAt.fun_sum fun B _ => ?_
  split_ifs
  · simp only [Fin.prod_univ_three]
    have hA := ((hasDerivAt_line (z (A 0)) (y (A 0))).mul
      (hasDerivAt_line (z (A 1)) (y (A 1)))).mul (hasDerivAt_line (z (A 2)) (y (A 2)))
    have hB := hasDerivAt_conj (((hasDerivAt_line (z (B 0)) (y (B 0))).mul
      (hasDerivAt_line (z (B 1)) (y (B 1)))).mul (hasDerivAt_line (z (B 2)) (y (B 2))))
    convert hA.mul hB using 1
    simp only [varTerm, Pi.mul_apply, Complex.ofReal_zero, zero_mul, add_zero, map_add, map_mul]
    ring
  · exact hasDerivAt_const _ _

lemma sum_psi_ne (t : ZMod p) (ht : t ≠ 0) : ∑ j : ZMod p, psi (t * j) = 0 := by
  have := sum_psi_mul (p := p) t
  rw [if_neg ht] at this
  rw [← this]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_comm]

/-- Along `α d_t`, `t ≠ 0`, the mass stays `1 + ε² |α|²`. -/
lemma massSq_line (c t : ZMod p) (ht : t ≠ 0) (α : ℂ) (ε : ℝ) :
    massSq (p := p) (fun j => wq c j + (ε : ℂ) * (α * dt c t j)) =
      1 + ε ^ 2 * Complex.normSq α := by
  unfold massSq dt
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have e : ∀ j : ZMod p, Complex.normSq (wq c j + (ε : ℂ) * (α * (wq c j * psi (t * j)))) =
      (1 + 2 * ε * (α * psi (t * j)).re + ε ^ 2 * Complex.normSq α) / p := by
    intro j
    have h1 : wq c j + (ε : ℂ) * (α * (wq c j * psi (t * j))) =
        wq c j * (1 + (ε : ℂ) * (α * psi (t * j))) := by ring
    have hn : Complex.normSq (1 + (ε : ℂ) * (α * psi (t * j))) =
        1 + 2 * ε * (α * psi (t * j)).re + ε ^ 2 * Complex.normSq (α * psi (t * j)) := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.one_im,
        Complex.mul_im, zero_add]
      ring
    rw [h1, Complex.normSq_mul, normSq_wq, hn, Complex.normSq_mul, normSq_psi, mul_one]
    ring
  simp_rw [e]
  rw [← Finset.sum_div]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul, ← Finset.mul_sum]
  have hre : ∑ j : ZMod p, (α * psi (t * j)).re = 0 := by
    rw [← Complex.re_sum, ← Finset.mul_sum, sum_psi_ne t ht, mul_zero, Complex.zero_re]
  rw [hre]
  field_simp
  ring

/-- The direction `α d_t` as a vector of `ℂ^p`. -/
noncomputable def dvec (c t : ZMod p) (α : ℂ) : EuclideanSpace ℂ (ZMod p) :=
  (EuclideanSpace.equiv (ZMod p) ℂ).symm fun j => α * dt c t j

lemma coe_line (c t : ZMod p) (α : ℂ) (ε : ℝ) :
    ((wc c + ε • dvec c t α : EuclideanSpace ℂ (ZMod p)) : ZMod p → ℂ) =
      fun j => wq c j + (ε : ℂ) * (α * dt c t j) := by
  funext j
  simp [wc, dvec, Complex.real_smul]

section rows

variable {ρ : Type*} [Fintype ρ]

omit hp in
lemma re_three_div (X : ℂ) : (3 / (p : ℂ) ^ 2 * (X + conj X)).re = 6 / (p : ℝ) ^ 2 * X.re := by
  have e : (3 / (p : ℂ) ^ 2) = ((3 / (p : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e, Complex.re_ofReal_mul, Complex.add_re, Complex.conj_re]
  ring

/-- **The derivative of the paper's map at `w_c` along `α d_t`** (`PhaseDesigns`, Part II,
Section 1): row `r` changes at rate `(6/p) Re(α B_v(2t⁴/(3c)))`. -/
theorem hasDerivAt_redResidual_wc (h5 : 5 ≤ p) (c : ZMod p) (hc : c ≠ 0) (rowOf : ρ → ZMod p)
    (hrow : ∀ r, rowOf r ≠ -1) (t : ZMod p) (ht : t ≠ 0) (α : ℂ) :
    HasDerivAt (fun ε : ℝ => redResidual (p := p) rowOf (wc c + ε • dvec c t α))
      ((EuclideanSpace.equiv ρ ℝ).symm fun r =>
        6 / (p : ℝ) * (α * Bsum (vdir (rowOf r)) (2 * t ^ 4 / (3 * c))).re) 0 := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  unfold redResidual
  refine (EuclideanSpace.equiv ρ ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 ?_
  refine hasDerivAt_pi.mpr fun r => ?_
  simp only [coe_line]
  have hL := (Complex.reCLM.hasFDerivAt (x := lineTest (rowOf r)
    (fun j => wq c j + ((0 : ℝ) : ℂ) * (α * dt c t j)))).comp_hasDerivAt 0
    (hasDerivAt_lineTest (rowOf r) (wq c) (fun j => α * dt c t j))
  have hM : HasDerivAt (fun ε : ℝ => massSq (p := p)
      (fun j => wq c j + (ε : ℂ) * (α * dt c t j)) ^ 3) 0 0 := by
    simp only [massSq_line c t ht α]
    have := (((hasDerivAt_pow 2 (0 : ℝ)).mul_const (Complex.normSq α)).const_add 1).pow 3
    convert this using 1
    simp
  have := (hL.sub (hM.const_mul (3 / ((p : ℝ) + 2)))).const_mul (p : ℝ)
  convert this using 1
  simp only [Complex.reCLM_apply, mul_zero, sub_zero]
  rw [lineTestD_wq h5 c hc (rowOf r) (hrow r) t ht α, re_three_div]
  field_simp

/-- The same, for the Fréchet derivative. -/
theorem fderiv_redResidual_wc (h5 : 5 ≤ p) (c : ZMod p) (hc : c ≠ 0) (rowOf : ρ → ZMod p)
    (hrow : ∀ r, rowOf r ≠ -1) (t : ZMod p) (ht : t ≠ 0) (α : ℂ) :
    fderiv ℝ (redResidual (p := p) rowOf) (wc c) (dvec c t α) =
      (EuclideanSpace.equiv ρ ℝ).symm fun r =>
        6 / (p : ℝ) * (α * Bsum (vdir (rowOf r)) (2 * t ^ 4 / (3 * c))).re := by
  have hF : HasFDerivAt (redResidual (p := p) rowOf)
      (fderiv ℝ (redResidual (p := p) rowOf) (wc c)) (wc c + (0 : ℝ) • dvec c t α) := by
    rw [zero_smul, add_zero]
    exact ((contDiff_redResidual (n := 1) rowOf).differentiable le_rfl _).hasFDerivAt
  have hl : HasDerivAt (fun ε : ℝ => wc c + ε • dvec c t α) (dvec c t α) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const (dvec c t α)).const_add (wc c)
    simpa using this
  have h1 : HasDerivAt (fun ε : ℝ => redResidual (p := p) rowOf (wc c + ε • dvec c t α))
      (fderiv ℝ (redResidual (p := p) rowOf) (wc c) (dvec c t α)) 0 := by
    have := hF.comp_hasDerivAt (0 : ℝ) hl
    exact this
  exact h1.unique (hasDerivAt_redResidual_wc h5 c hc rowOf hrow t ht α)

end rows

end CliffordOrbit
