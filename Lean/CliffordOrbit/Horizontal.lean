import CliffordOrbit.Derivative

/-!
# The paper's horizontal basis and the matrix `J`

`PhaseDesigns.pdf`, Part II, Section 1: the vectors `d_t`, `i d_t` (`t ≠ 0`) are a real
orthonormal basis of the horizontal space `w_c^{⊥_ℂ}`. In this basis the derivative of the paper's
map at `w_c` is the explicit matrix `J` with entries `6 Re B_v(q)/p` and `−6 Im B_v(q)/p`,
`q = 2t⁴/(3c)`.

* `norm_Φp`: the coordinate map `Φ` of this basis is an isometry;
* `fderiv_paperMap_Φp`: the derivative of `x ↦ F(w_c + Φ x)` at `0` is `J` (`Jp`);
* `exists_fiducial_paper`: the conditional theorem in these coordinates. The derivative
  hypothesis is gone, and `Δ` is the actual change of the derivative between `w_c` and `y`.
-/

open Finset ComplexConjugate Matrix

namespace CliffordOrbit

variable {p : ℕ} [hp : Fact p.Prime]

theorem euc_sum_apply {ι κ 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] (f : ι → EuclideanSpace 𝕜 κ)
    (j : κ) : (∑ i, f i) j = ∑ i, f i j := by
  change EuclideanSpace.proj j (∑ i, f i) = _
  rw [map_sum]
  rfl

/-- Labels of the basis: `(t, 0)` for `d_t` and `(t, 1)` for `i d_t`, `t ≠ 0`. -/
abbrev HIdx (p : ℕ) := {t : ZMod p // t ≠ 0} × Fin 2

/-- `1` and `i`. -/
noncomputable def amp : Fin 2 → ℂ := ![1, Complex.I]

/-- The coordinate map of the paper's horizontal basis. -/
noncomputable def Φp (c : ZMod p) : EuclideanSpace ℝ (HIdx p) →L[ℝ] EuclideanSpace ℂ (ZMod p) :=
  ∑ i : HIdx p, (EuclideanSpace.proj i : EuclideanSpace ℝ (HIdx p) →L[ℝ] ℝ).smulRight
    (dvec c i.1.1 (amp i.2))

lemma Φp_single (c : ZMod p) (i : HIdx p) :
    Φp c (EuclideanSpace.single i 1) = dvec c i.1.1 (amp i.2) := by
  classical
  simp only [Φp, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply]
  rw [Finset.sum_eq_single i]
  · change (EuclideanSpace.single i (1 : ℝ)) i • _ = _
    simp
  · intro j _ hj
    change (EuclideanSpace.single i (1 : ℝ)) j • _ = _
    simp [EuclideanSpace.single_apply, hj]
  · simp

lemma Φp_apply (c : ZMod p) (x : EuclideanSpace ℝ (HIdx p)) (j : ZMod p) :
    (Φp c x : ZMod p → ℂ) j =
      wq c j * ∑ t : {t : ZMod p // t ≠ 0},
        ((x (t, 0) : ℂ) + (x (t, 1) : ℂ) * Complex.I) * psi (t.1 * j) := by
  simp only [Φp, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply]
  rw [euc_sum_apply, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Fin.sum_univ_two, PiLp.smul_apply, Complex.real_smul]
  change (x (t, 0) : ℂ) * (amp 0 * dt c t.1 j) + (x (t, 1) : ℂ) * (amp 1 * dt c t.1 j) = _
  simp only [amp, dt, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Parseval for the additive characters `t ≠ 0`. -/
lemma parseval (β : {t : ZMod p // t ≠ 0} → ℂ) :
    ∑ j : ZMod p, Complex.normSq (∑ t, β t * psi (t.1 * j)) = p * ∑ t, Complex.normSq (β t) := by
  apply Complex.ofReal_injective
  push_cast
  have e : ∀ j : ZMod p, ((Complex.normSq (∑ t, β t * psi (t.1 * j)) : ℝ) : ℂ) =
      ∑ t, ∑ t', β t * conj (β t') * (psi (t.1 * j) * psi (-(t'.1 * j))) := by
    intro j
    rw [← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
    rw [map_mul, conj_psi]
    ring
  simp_rw [e]
  rw [Finset.sum_comm]
  have e2 : ∀ t t' : {t : ZMod p // t ≠ 0}, ∑ j : ZMod p, β t * conj (β t') *
      (psi (t.1 * j) * psi (-(t'.1 * j))) = if t = t' then (p : ℂ) * (β t * conj (β t)) else 0 := by
    intro t t'
    rw [← Finset.mul_sum]
    have : ∀ j : ZMod p, psi (t.1 * j) * psi (-(t'.1 * j)) = psi (j * (t.1 - t'.1)) := fun j => by
      rw [← psi_add]; congr 1; ring
    simp_rw [this]
    rw [sum_psi_mul]
    by_cases htt : t = t'
    · subst htt; simp; ring
    · have : t.1 - t'.1 ≠ 0 := fun h => htt (Subtype.ext (sub_eq_zero.mp h))
      simp [this, htt]
  simp_rw [Finset.sum_comm (γ := ZMod p), e2]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Complex.mul_conj]

/-- The paper's basis is orthonormal: `Φ` is an isometry. -/
theorem norm_Φp (c : ZMod p) (x : EuclideanSpace ℝ (HIdx p)) : ‖Φp c x‖ = ‖x‖ := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have h1 : ‖Φp c x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp_rw [Complex.sq_norm, Φp_apply, Complex.normSq_mul, normSq_wq]
    rw [← Finset.mul_sum, parseval, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    field_simp
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Complex.normSq_apply]
    simp
    ring
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h1

lemma norm_Φp_le (c : ZMod p) : ‖Φp c‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [norm_Φp, one_mul]

/-! ### The matrix `J` -/

section rows

variable {ρ ν : Type*} [Fintype ρ] [Fintype ν] [DecidableEq ν]

/-- The paper's derivative matrix at `w_c`: `6 Re B_v(q)/p` on `d_t`, `−6 Im B_v(q)/p` on
`i d_t`, `q = 2t⁴/(3c)`. -/
noncomputable def Jp (c : ZMod p) (rowOf : ρ → ZMod p) : Matrix ρ (HIdx p) ℝ :=
  fun r i => 6 / (p : ℝ) * (amp i.2 * Bsum (vdir (rowOf r)) (2 * i.1.1 ^ 4 / (3 * c))).re

omit [Fintype ρ] in
lemma clm_ext_single {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L₁ L₂ : EuclideanSpace ℝ ν →L[ℝ] F)
    (h : ∀ i, L₁ (EuclideanSpace.single i 1) = L₂ (EuclideanSpace.single i 1)) : L₁ = L₂ := by
  classical
  apply ContinuousLinearMap.coe_injective
  refine (EuclideanSpace.basisFun ν ℝ).toBasis.ext fun i => ?_
  simpa using h i

lemma toE_single (M : Matrix ρ ν ℝ) (i : ν) :
    Corollary.toE M (EuclideanSpace.single i 1) =
      (EuclideanSpace.equiv ρ ℝ).symm fun r => M r i := by
  apply (EuclideanSpace.equiv ρ ℝ).injective
  rw [Corollary.toE_apply, ContinuousLinearEquiv.apply_symm_apply]
  funext r
  simp [Matrix.mulVec, dotProduct, EuclideanSpace.single_apply]

/-- The matrix of a linear map between Euclidean spaces. -/
noncomputable def Mof (A : EuclideanSpace ℝ ν →L[ℝ] EuclideanSpace ℝ ρ) :
    Matrix ρ ν ℝ :=
  fun r i => A (EuclideanSpace.single i 1) r

lemma toE_Mof (A : EuclideanSpace ℝ ν →L[ℝ] EuclideanSpace ℝ ρ) :
    Corollary.toE (Mof A) = A := by
  refine clm_ext_single _ _ fun i => ?_
  rw [toE_single]
  apply (EuclideanSpace.equiv ρ ℝ).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

/-- **The derivative at `w_c` in the paper's basis is `J`.** -/
theorem fderiv_paperMap_Φp (h5 : 5 ≤ p) (c : ZMod p) (hc : c ≠ 0) (rowOf : ρ → ZMod p)
    (hrow : ∀ r, rowOf r ≠ -1) :
    fderiv ℝ (fun x => paperMap rowOf (wc c + Φp c x)) 0 = Corollary.toE (Jp c rowOf) := by
  classical
  rw [paperMap_eq h5 rowOf]
  have hF : HasFDerivAt (redResidual (p := p) rowOf)
      (fderiv ℝ (redResidual (p := p) rowOf) (wc c)) (wc c + Φp c 0) := by
    rw [map_zero, add_zero]
    exact ((contDiff_redResidual (n := 1) rowOf).differentiable le_rfl _).hasFDerivAt
  have hg : HasFDerivAt (fun x => wc c + Φp c x) (Φp c) 0 := (Φp c).hasFDerivAt.const_add (wc c)
  have hcomp := (hF.comp (0 : EuclideanSpace ℝ (HIdx p)) hg).fderiv
  rw [show (fun x => redResidual (p := p) rowOf (wc c + Φp c x)) =
    redResidual (p := p) rowOf ∘ (fun x => wc c + Φp c x) from rfl, hcomp]
  refine clm_ext_single _ _ fun i => ?_
  rw [ContinuousLinearMap.coe_comp', Function.comp_apply, Φp_single,
    fderiv_redResidual_wc h5 c hc rowOf hrow i.1.1 i.1.2 (amp i.2), toE_single]
  rfl

end rows

/-! ### The conditional theorem in the paper's coordinates -/

open Matrix in
/-- **The conditional theorem for `p ≡ 7, 19 (mod 24)`, in the paper's coordinates.**
Here `w = w_c`, `Φ` is the paper's basis `d_t, i d_t` of the horizontal space, `J` is the explicit
matrix `Jp` (proved to be the derivative at `w_c`), `y = w_c + Φ h` and `Δ` is the change of the
derivative from `w_c` to `y`. Of the hypotheses of `exists_fiducial_of_transfer_tests`, `‖w‖ = 1`,
`√p ‖F(w)‖ ≤ 1.637`, `‖Φ‖ ≤ 1` and the identification of `J` are now proved. -/
theorem exists_fiducial_paper {ι κ μ γ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] [Fintype γ] [DecidableEq γ]
    (hp4900 : 4900 ≤ p) (c : ZMod p) (hc : c ≠ 0) (rowOf : ι ⊕ μ → ZMod p)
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
    (hG : Jp c rowOf * (Jp c rowOf)ᵀ = (36 : ℝ) • fromBlocks (L + U₀ * C₀ * U₀ᵀ) Bm Bmᵀ D)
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
      ∀ s : ZMod p, s ≠ 0 → s ≠ -1 → lineTest s z = 3 / ((p : ℂ) + 2) := by
  set A := fderiv ℝ (fun x => paperMap rowOf (wc c + Φp c h + Φp c x)) 0 with hAdef
  refine exists_fiducial_of_transfer_tests_wc hp4900 c hc rowOf hrow hcard hcover (Φp c)
    (norm_Φp_le c) h hdisp (Jp c rowOf) (Mof A - Jp c rowOf) ?_ hHess hlin hN L U₀ C₀ Bm D Q a b
    hG hab hb hC₀ hL hD hS hH hHK hR
  rw [add_sub_cancel, toE_Mof]

end CliffordOrbit
