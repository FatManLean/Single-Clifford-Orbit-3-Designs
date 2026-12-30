import CliffordOrbit.Rows
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The paper's map `F`

`Every-Prime.pdf`, page I2, defines for a direction `v = (1, s, −1 − s)`
`f_x(a, b) = ∑_j x_{j − a/2} conj(x_{j + a/2}) e(bj)` and
`F_v(x) = ∑_{u ∈ F_p²} ∏_{i=1}^3 f_x(v_i u) − 3p/(p+2) ‖x‖⁶`, with `e(t) = exp(2πit/p)`.
`paperRow_eq` shows `F_v(x) = p R_v(x) − 3p/(p+2) ‖x‖⁶`, where `R_v` is the line test. So the
paper's map, one row per class, is `redResidual` (`paperMap_eq`). It is smooth
(`contDiff_paperMap`), so its first and second derivatives exist everywhere.
-/

open Finset ComplexConjugate

namespace CliffordOrbit

variable {p : ℕ} [hp : Fact p.Prime]

/-- `f_x(a, b) = ∑_j x_{j − a/2} conj(x_{j + a/2}) e(bj)` (page I2). -/
noncomputable def fx (x : ZMod p → ℂ) (a b : ZMod p) : ℂ :=
  ∑ j, x (j - a / 2) * conj (x (j + a / 2)) * psi (b * j)

/-- The paper's row `F_v(x) = ∑_{u ∈ F_p²} ∏_i f_x(v_i u) − 3p/(p+2) ‖x‖⁶` (page I2). -/
noncomputable def paperRow (v : Fin 3 → ZMod p) (x : ZMod p → ℂ) : ℂ :=
  ∑ u : ZMod p × ZMod p, ∏ i, fx x (v i * u.1) (v i * u.2) -
    3 * p / (p + 2) * (massSq x : ℂ) ^ 3

lemma psi_prod_three (b : ZMod p) (v J : Fin 3 → ZMod p) :
    ∏ i, psi (v i * b * J i) = psi (b * ∑ i, v i * J i) := by
  simp only [Fin.prod_univ_three, Fin.sum_univ_three, ← psi_add]
  congr 1
  ring

/-- Summing the product of the three `f_x` over `u` leaves the condition `v · J = 0`. -/
lemma sum_prod_fx (v : Fin 3 → ZMod p) (x : ZMod p → ℂ) :
    ∑ u : ZMod p × ZMod p, ∏ i, fx x (v i * u.1) (v i * u.2) =
      (p : ℂ) * ∑ a : ZMod p, ∑ J : Fin 3 → ZMod p,
        if ∑ i, v i * J i = 0 then
          ∏ i, (x (J i - v i * a / 2) * conj (x (J i + v i * a / 2)))
        else 0 := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [fx]
  simp_rw [Finset.prod_univ_sum]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun J => ?_
  have hsplit : ∀ b : ZMod p, ∏ i, x (J i - v i * a / 2) * conj (x (J i + v i * a / 2)) *
      psi (v i * b * J i) =
      (∏ i, (x (J i - v i * a / 2) * conj (x (J i + v i * a / 2)))) *
        psi (b * ∑ i, v i * J i) := fun b => by
    rw [Finset.prod_mul_distrib, psi_prod_three]
  simp_rw [hsplit]
  rw [← Finset.mul_sum, sum_psi_mul]
  split_ifs <;> ring

lemma lineTestV_eq_sum_aJ (h2 : (2 : ZMod p) ≠ 0) (v : Fin 3 → ZMod p) (hv : v 0 ≠ 0)
    (x : ZMod p → ℂ) :
    lineTestV v x = ∑ a : ZMod p, ∑ J : Fin 3 → ZMod p,
        if ∑ i, v i * J i = 0 then
          ∏ i, (x (J i - v i * a / 2) * conj (x (J i + v i * a / 2)))
        else 0 := by
  classical
  -- change variables `A = J − K/2`, `B = J + K/2`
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
  unfold lineTestV
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e, Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_comm]
  -- the condition in the new variables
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
  -- sum over the multiples `K = a v`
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
  rw [Finset.prod_mul_distrib, map_prod]
  congr 1 <;> refine Finset.prod_congr rfl fun i _ => ?_ <;> simp only [Pi.smul_apply,
    smul_eq_mul] <;> ring_nf

/-- **The paper's row is the line test, rescaled:** `F_v(x) = p R_v(x) − 3p/(p+2) ‖x‖⁶`
whenever `v₀ ≠ 0` (page I2). -/
theorem paperRow_eq (h2 : (2 : ZMod p) ≠ 0) (v : Fin 3 → ZMod p) (hv : v 0 ≠ 0)
    (x : ZMod p → ℂ) :
    paperRow v x = p * lineTestV v x - 3 * p / (p + 2) * (massSq x : ℂ) ^ 3 := by
  rw [paperRow, sum_prod_fx, lineTestV_eq_sum_aJ h2 v hv]

section map

variable {ρ : Type*} [Fintype ρ]

/-- The paper's map: one real row `F_v(x)` for each row label, `v = (1, s, −1 − s)`. -/
noncomputable def paperMap (rowOf : ρ → ZMod p) (x : EuclideanSpace ℂ (ZMod p)) :
    EuclideanSpace ℝ ρ :=
  (EuclideanSpace.equiv ρ ℝ).symm fun r => (paperRow (vdir (rowOf r)) x).re

lemma two_ne_zero_of_five (h5 : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd (by norm_num) this
  omega

omit [Fintype ρ] in
/-- The paper's map is `redResidual`: `F_v = p (Re R_v − 3/(p+2) ‖x‖⁶)`. -/
theorem paperMap_eq (h5 : 5 ≤ p) (rowOf : ρ → ZMod p) :
    paperMap rowOf = redResidual (p := p) rowOf := by
  funext x
  apply (EuclideanSpace.equiv ρ ℝ).injective
  simp only [paperMap, redResidual, ContinuousLinearEquiv.apply_symm_apply]
  funext r
  rw [paperRow_eq (two_ne_zero_of_five h5) _ (by simp [vdir]), ← lineTest_eq_V]
  have hre : ((p : ℂ) * lineTest (rowOf r) x).re = p * (lineTest (rowOf r) x).re := by
    simp
  have hm : (3 * (p : ℂ) / (p + 2) * (massSq (p := p) x : ℂ) ^ 3).re =
      3 * p / (p + 2) * massSq (p := p) x ^ 3 := by
    rw [show (3 * (p : ℂ) / (p + 2) * (massSq (p := p) x : ℂ) ^ 3) =
      ((3 * p / (p + 2) * massSq (p := p) x ^ 3 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_re _
  rw [Complex.sub_re, hre, hm]
  ring

/-! ### Smoothness -/

lemma contDiff_coord {n : WithTop ℕ∞} (i : ZMod p) :
    ContDiff ℝ n (fun z : EuclideanSpace ℂ (ZMod p) => z i) :=
  ((EuclideanSpace.proj i : EuclideanSpace ℂ (ZMod p) →L[ℂ] ℂ).restrictScalars ℝ).contDiff

lemma contDiff_conj' {n : WithTop ℕ∞} {f : EuclideanSpace ℂ (ZMod p) → ℂ}
    (hf : ContDiff ℝ n f) : ContDiff ℝ n (fun z => conj (f z)) := by
  have := Complex.conjCLE.contDiff.comp hf
  convert this using 1

lemma contDiff_lineTest {n : WithTop ℕ∞} (s : ZMod p) :
    ContDiff ℝ n (fun z : EuclideanSpace ℂ (ZMod p) => lineTest s z) := by
  classical
  unfold lineTest
  refine ContDiff.sum fun A _ => ContDiff.sum fun B _ => ?_
  split_ifs
  · simp only [Fin.prod_univ_three]
    exact (((contDiff_coord _).mul (contDiff_coord _)).mul (contDiff_coord _)).mul
      (contDiff_conj' (((contDiff_coord _).mul (contDiff_coord _)).mul (contDiff_coord _)))
  · exact contDiff_const

lemma contDiff_massSq {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun z : EuclideanSpace ℂ (ZMod p) => massSq (p := p) z) := by
  unfold massSq
  refine ContDiff.sum fun i _ => ?_
  have h : (fun z : EuclideanSpace ℂ (ZMod p) => Complex.normSq (z i)) =
      fun z => Complex.reCLM (z i) * Complex.reCLM (z i) +
        Complex.imCLM (z i) * Complex.imCLM (z i) := by
    funext z
    rw [Complex.normSq_apply]
    simp only [Complex.reCLM_apply, Complex.imCLM_apply]
  rw [h]
  have hre := Complex.reCLM.contDiff.comp (contDiff_coord (n := n) (p := p) i)
  have him := Complex.imCLM.contDiff.comp (contDiff_coord (n := n) (p := p) i)
  exact (hre.mul hre).add (him.mul him)

lemma contDiff_redResidual {n : WithTop ℕ∞} (rowOf : ρ → ZMod p) :
    ContDiff ℝ n (redResidual (p := p) rowOf) := by
  unfold redResidual
  refine (EuclideanSpace.equiv ρ ℝ).symm.contDiff.comp ?_
  refine contDiff_pi.mpr fun r => ?_
  have h3 : ContDiff ℝ n (fun z : EuclideanSpace ℂ (ZMod p) => massSq (p := p) z ^ 3) := by
    have e : (fun z : EuclideanSpace ℂ (ZMod p) => massSq (p := p) z ^ 3) =
        fun z => massSq (p := p) z * massSq (p := p) z * massSq (p := p) z := by
      funext z
      ring
    rw [e]
    exact (contDiff_massSq.mul contDiff_massSq).mul contDiff_massSq
  exact contDiff_const.mul ((Complex.reCLM.contDiff.comp (contDiff_lineTest (rowOf r))).sub
    (contDiff_const.mul h3))

end map

end CliffordOrbit
