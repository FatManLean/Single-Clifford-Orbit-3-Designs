import CliffordOrbit.Derivative

/-!
# Cubic counts and the trivial Fourier mode

`PhaseDesigns.pdf`, Part II, Section 2. For a direction `v` put `V = v₁v₂v₃` and
`M_v(z) = #{t : ∏ᵢ (vᵢ + t) = z V}`, that is `P_v(t) = z` for `P_v(t) = ∏ (1 + t/vᵢ)`.
Let `a_v` count the coincidences `v_j = v_k` (`1` on the repeated row, `0` otherwise).

* `Bsum_zero`: `B_v(0) = p a_v − 2` (three lines through the origin);
* `sum_Bsum`: `∑_q B_v(q) = 0`, so `∑_{q ≠ 0} B_v(q) = 2 − p a_v = b_v` (`sum_Bsum_ne`);
* `sum_Mcount`: `∑_z M_v(z) = p`, and `Mcount_zero`: `M_v(0) = 3 − a_v`.
-/

open Finset ComplexConjugate

namespace CliffordOrbit

variable {p : ℕ} [hp : Fact p.Prime]

/-- The plane `u₁ + u₂ + u₃ = 0` is `{(x, y, −x − y)}`. -/
lemma sum_plane (f : (Fin 3 → ZMod p) → ℂ) :
    ∑ u : Fin 3 → ZMod p, (if ∑ i, u i = 0 then f u else 0) =
      ∑ x : ZMod p, ∑ y : ZMod p, f ![x, y, -x - y] := by
  classical
  set φ : ZMod p × ZMod p → (Fin 3 → ZMod p) := fun xy => ![xy.1, xy.2, -xy.1 - xy.2] with hφ
  have hinj : Function.Injective φ := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ he
    have e0 : x = x' := congrFun he 0
    have e1 : y = y' := congrFun he 1
    rw [e0, e1]
  have himage : univ.filter (fun u : Fin 3 → ZMod p => ∑ i, u i = 0) = univ.image φ := by
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_image, Prod.exists]
    constructor
    · intro hu
      simp only [Fin.sum_univ_three] at hu
      refine ⟨u 0, u 1, ?_⟩
      funext i
      fin_cases i
      · simp [hφ]
      · simp [hφ]
      · simp [hφ]
        linear_combination -hu
    · rintro ⟨x, y, rfl⟩
      simp [hφ, Fin.sum_univ_three]
  rw [← Finset.sum_filter, himage, Finset.sum_image (fun x _ y _ hxy => hinj hxy),
    Fintype.sum_prod_type]

lemma sum_psi_lin (h6 : (6 : ZMod p) ≠ 0) (α : ZMod p) :
    ∑ x : ZMod p, psi (α * x / 6) = if α = 0 then (p : ℂ) else 0 := by
  have e : ∀ x : ZMod p, α * x / 6 = x * (α / 6) := fun x => by ring
  simp_rw [e, sum_psi_mul]
  refine if_congr ?_ rfl rfl
  simp [div_eq_zero_iff, h6]

/-- The number of coincidences among the entries of `v`. -/
noncomputable def coinc (v : Fin 3 → ZMod p) : ℂ :=
  (if v 1 = v 2 then 1 else 0) + (if v 0 = v 2 then 1 else 0) + (if v 0 = v 1 then 1 else 0)

lemma sum_eq_sum_ne (f : ZMod p → ℂ) :
    ∑ q : {q : ZMod p // q ≠ 0}, f q.1 = ∑ q : ZMod p, f q - f 0 := by
  classical
  rw [Fintype.sum_eq_add_sum_compl 0 f, add_sub_cancel_left]
  rw [← Finset.sum_subtype ({0}ᶜ : Finset (ZMod p)) (p := fun q => q ≠ 0) (by simp) f]

/-- `B_v(0) = p a_v − 2`: the cone `C(u) = 0` in the plane is three lines through `0`. -/
theorem Bsum_zero (h6 : (6 : ZMod p) ≠ 0) (v : Fin 3 → ZMod p) (hV : ∏ i, v i ≠ 0) :
    Bsum v 0 = p * coinc v - 2 := by
  unfold Bsum
  have e1 : ∀ u : Fin 3 → ZMod p,
      (if ∑ i, u i = 0 ∧ (∏ i, v i) * (∏ i, u i) = 0 then psi ((∑ i, v i * u i) / 6) else 0) =
      if ∑ i, u i = 0 then (if ∏ i, u i = 0 then psi ((∑ i, v i * u i) / 6) else 0) else 0 := by
    intro u
    rw [ite_and]
    congr 1
    simp [hV]
  simp_rw [e1]
  rw [sum_plane]
  simp only [Fin.prod_univ_three, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  set F : ZMod p → ZMod p → ℂ := fun x y => psi ((v 0 * x + v 1 * y + v 2 * (-x - y)) / 6) with hF
  have hsplit : ∀ x y : ZMod p, (if x * y * (-x - y) = 0 then F x y else 0) =
      (if x = 0 then F x y else 0) + (if y = 0 then F x y else 0) +
        (if x + y = 0 then F x y else 0) - 2 * (if x = 0 ∧ y = 0 then F x y else 0) := by
    intro x y
    by_cases hx : x = 0
    · by_cases hy : y = 0
      · subst hx; subst hy; simp; ring
      · simp [hx, hy]
    · by_cases hy : y = 0
      · simp [hx, hy]
      · by_cases hxy : x + y = 0
        · have : -x - y = 0 := by linear_combination -hxy
          simp [hx, hy, hxy, this]
        · have : -x - y ≠ 0 := fun h => hxy (by linear_combination -h)
          simp [hx, hy, hxy, this]
  have hF' : ∀ x y : ZMod p, (if x * y * (-x - y) = 0 then
      psi ((v 0 * x + v 1 * y + v 2 * (-x - y)) / 6) else 0) =
      if x * y * (-x - y) = 0 then F x y else 0 := fun x y => rfl
  simp_rw [hF', hsplit]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have l1 : ∑ x : ZMod p, ∑ y : ZMod p, (if x = 0 then F x y else 0) =
      if v 1 = v 2 then (p : ℂ) else 0 := by
    rw [Finset.sum_eq_single 0 (fun b _ hb => by simp [hb]) (by simp)]
    simp only [if_true, hF]
    have : ∀ y : ZMod p, (v 0 * 0 + v 1 * y + v 2 * (-0 - y)) / 6 = (v 1 - v 2) * y / 6 :=
      fun y => by ring
    simp_rw [this, sum_psi_lin h6, sub_eq_zero]
  have l2 : ∑ x : ZMod p, ∑ y : ZMod p, (if y = 0 then F x y else 0) =
      if v 0 = v 2 then (p : ℂ) else 0 := by
    simp only [Finset.sum_ite_eq', mem_univ, if_true, hF]
    have : ∀ x : ZMod p, (v 0 * x + v 1 * 0 + v 2 * (-x - 0)) / 6 = (v 0 - v 2) * x / 6 :=
      fun x => by ring
    simp_rw [this, sum_psi_lin h6, sub_eq_zero]
  have l3 : ∑ x : ZMod p, ∑ y : ZMod p, (if x + y = 0 then F x y else 0) =
      if v 0 = v 1 then (p : ℂ) else 0 := by
    have : ∀ x y : ZMod p, (if x + y = 0 then F x y else 0) = if y = -x then F x y else 0 :=
      fun x y => by congr 1; exact propext ⟨fun h => by linear_combination h, fun h => by
        rw [h]; ring⟩
    simp_rw [this, Finset.sum_ite_eq', mem_univ, if_true, hF]
    have : ∀ x : ZMod p, (v 0 * x + v 1 * -x + v 2 * (-x - -x)) / 6 = (v 0 - v 1) * x / 6 :=
      fun x => by ring
    simp_rw [this, sum_psi_lin h6, sub_eq_zero]
  have l4 : ∑ x : ZMod p, ∑ y : ZMod p, (if x = 0 ∧ y = 0 then F x y else 0) = 1 := by
    simp_rw [ite_and]
    rw [Finset.sum_eq_single 0 (fun b _ hb => by simp [hb]) (by simp)]
    simp [hF, psi_zero]
  rw [l1, l2, l3, l4, coinc]
  split_ifs <;> ring

/-- `∑_q B_v(q) = 0` when `v` is not constant. -/
theorem sum_Bsum (h6 : (6 : ZMod p) ≠ 0) (v : Fin 3 → ZMod p) (hv : ¬(v 0 = v 2 ∧ v 1 = v 2)) :
    ∑ q : ZMod p, Bsum v q = 0 := by
  unfold Bsum
  rw [Finset.sum_comm]
  have e : ∀ u : Fin 3 → ZMod p, (∑ q : ZMod p, if ∑ i, u i = 0 ∧ (∏ i, v i) * (∏ i, u i) = q then
      psi ((∑ i, v i * u i) / 6) else 0) =
      if ∑ i, u i = 0 then psi ((∑ i, v i * u i) / 6) else 0 := by
    intro u
    simp_rw [ite_and]
    split_ifs with h
    · rw [Finset.sum_ite_eq]; simp
    · simp
  simp_rw [e]
  rw [sum_plane]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  have : ∀ x y : ZMod p, psi ((v 0 * x + v 1 * y + v 2 * (-x - y)) / 6) =
      psi ((v 0 - v 2) * x / 6) * psi ((v 1 - v 2) * y / 6) := fun x y => by
    rw [← psi_add]; congr 1; ring
  simp_rw [this, ← Finset.mul_sum, ← Finset.sum_mul, sum_psi_lin h6, sub_eq_zero]
  split_ifs with h1 h2
  · exact absurd ⟨h1, h2⟩ hv
  · simp
  · simp
  · simp

/-- `∑_{q ≠ 0} B_v(q) = b_v = 2 − p a_v`. -/
theorem sum_Bsum_ne (h6 : (6 : ZMod p) ≠ 0) (v : Fin 3 → ZMod p) (hV : ∏ i, v i ≠ 0)
    (hv : ¬(v 0 = v 2 ∧ v 1 = v 2)) :
    ∑ q : {q : ZMod p // q ≠ 0}, Bsum v q.1 = 2 - p * coinc v := by
  rw [sum_eq_sum_ne, sum_Bsum h6 v hv, Bsum_zero h6 v hV]
  ring

/-- `M_v(z) = #{t : ∏ᵢ (vᵢ + t) = z V}`. -/
noncomputable def Mcount (v : Fin 3 → ZMod p) (z : ZMod p) : ℂ :=
  ∑ t : ZMod p, if ∏ i, (v i + t) = z * ∏ i, v i then 1 else 0

theorem sum_Mcount (v : Fin 3 → ZMod p) (hV : ∏ i, v i ≠ 0) :
    ∑ z : ZMod p, Mcount v z = p := by
  unfold Mcount
  rw [Finset.sum_comm]
  have e : ∀ t : ZMod p, (∑ z : ZMod p, if ∏ i, (v i + t) = z * ∏ i, v i then (1 : ℂ) else 0) = 1 := by
    intro t
    have : ∀ z : ZMod p, (∏ i, (v i + t) = z * ∏ i, v i) ↔ z = (∏ i, (v i + t)) / ∏ i, v i :=
      fun z => by rw [eq_div_iff hV, eq_comm]
    simp_rw [this, Finset.sum_ite_eq', mem_univ, if_true]
  simp [e]

theorem Mcount_zero (v : Fin 3 → ZMod p) (hv : ¬(v 0 = v 1 ∧ v 1 = v 2)) :
    Mcount v 0 = 3 - coinc v := by
  classical
  unfold Mcount coinc
  have e : ∀ t : ZMod p, (∏ i, (v i + t) = 0 * ∏ i, v i) ↔
      t ∈ ({-v 0, -v 1, -v 2} : Finset (ZMod p)) := by
    intro t
    simp only [zero_mul, Fin.prod_univ_three, mul_eq_zero, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ((h | h) | h)
      · left; linear_combination h
      · right; left; linear_combination h
      · right; right; linear_combination h
    · rintro (h | h | h)
      · left; left; rw [h]; ring
      · left; right; rw [h]; ring
      · right; rw [h]; ring
  simp_rw [e]
  rw [Finset.sum_boole]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  by_cases h01 : v 0 = v 1 <;> by_cases h02 : v 0 = v 2 <;> by_cases h12 : v 1 = v 2
  all_goals simp_all [Finset.mem_insert, Finset.mem_singleton]
  all_goals norm_num

end CliffordOrbit
