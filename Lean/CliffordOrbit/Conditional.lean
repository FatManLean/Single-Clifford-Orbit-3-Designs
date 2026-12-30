import CliffordOrbit.Paper
import CliffordOrbit.Corollary
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The conditional theorem for `p ≡ 7, 19 (mod 24)`

`Every-Prime.pdf`, pages I7 and K6. Everything here is about the paper's own map `F`
(`paperMap`, page I2), restricted to the horizontal space through the state `y = w + h`.
The paper takes `w = w_c`, `h = h_{4/5}` (page I3), `J = DF(w)|_W`, `A = DF(y)|_W` and
`Δ = A − J`, with `W = w^{⊥_ℂ}` given by an orthonormal basis `Φ`; the theorems below hold for any
`w`, `Φ`, `h`, `J`, `Δ` meeting the hypotheses.

* `exists_fiducial_of_I7` is page I7: if `A` has a right inverse of norm at most `1/2`
  (`σ(A) ≥ 2`), and the inputs below hold, a unit vector has every line test equal to `3/(p+2)`.
  The inputs are stated as hypotheses:
  - `hdisp`, `hlin`: Part I, Theorem 1 at `λ = 4/5` (`√p ‖h‖ < 1/3`, scaled linear error `≤ .52`);
  - `hN`: the nonlinear remainder `N_{4/5} ≤ .38`;
  - `hFw`: `√p ‖F(w)‖ ≤ 1.637`;
  - `hHess`: the horizontal Hessian bound `95 √p` on the ball of radius `.021/√p`
    (`PhaseDesigns`, Part III, Section 8).
* `exists_fiducial_of_K6` is the corollary on page K6: `J Jᵀ = 36 G`, `G ≻ .16 I` and
  `R = ∑_{u,v} (∑_j Δ_{uj} Δ_{vj})² ≤ 16/625` give the right inverse.
* `exists_fiducial_of_transfer_tests` takes `G ≻ .16 I` from Part K, Theorem 3
  (`Transfer.transfer_test`), with `G = [[L + U₀C₀U₀ᵀ, B], [Bᵀ, D]]`.

The equality `J Jᵀ = 36 G` (pages I2 and K2–K4, proved in the paper for `p ≡ 7, 19 (mod 24)`) is
a hypothesis. The residue class itself is not: it matters only through these inputs.
-/

open Metric Matrix
open CliffordOrbit.Corollary

namespace CliffordOrbit

variable {p : ℕ} [hp : Fact p.Prime]

lemma I7_arith {β τ : ℝ} (hβ : β ≤ 1 / 2) (hτ0 : 0 ≤ τ) :
    1 / 2 * (10025 / 10000 * τ) ≤ τ - 95 * (21 / 1000) / 2 * β * τ := by
  nlinarith [mul_le_mul_of_nonneg_right hβ hτ0]

/-- **Page I7.** Exact fiducial from the paper's inputs at one state, given a right inverse of
`A = J + Δ` of norm at most `1/2`. -/
theorem exists_fiducial_of_I7 {ρ ν : Type*} [Fintype ρ] [Fintype ν]
    (hp4900 : 4900 ≤ p) (rowOf : ρ → ZMod p)
    (hcover : ∀ s : ZMod p, s ≠ 0 → s ≠ -1 → ∃ r, Relation.ReflTransGen RowStep s (rowOf r))
    (w : EuclideanSpace ℂ (ZMod p)) (hw : ‖w‖ = 1)
    (Φ : EuclideanSpace ℝ ν →L[ℝ] EuclideanSpace ℂ (ZMod p)) (hΦ : ‖Φ‖ ≤ 1)
    (h : EuclideanSpace ℝ ν) (hdisp : √(p : ℝ) * ‖h‖ < 1 / 3)
    (J Δ : Matrix ρ ν ℝ)
    (hA : fderiv ℝ (fun c => paperMap rowOf (w + Φ h + Φ c)) 0 = toE (J + Δ))
    (hHess : ∀ c ∈ closedBall (0 : EuclideanSpace ℝ ν) (21 / 1000 / √(p : ℝ)),
      ‖fderiv ℝ (fderiv ℝ (fun c => paperMap rowOf (w + Φ h + Φ c))) c‖ ≤ 95 * √(p : ℝ))
    (hFw : √(p : ℝ) * ‖paperMap rowOf w‖ ≤ 1637 / 1000)
    (hlin : √(p : ℝ) * ‖paperMap rowOf w + toE J h‖ ≤ 52 / 100 * ‖paperMap rowOf w‖)
    (hN : √(p : ℝ) * ‖paperMap rowOf (w + Φ h) - paperMap rowOf w - toE J h‖ ≤
      38 / 100 * ‖paperMap rowOf w‖)
    (B : EuclideanSpace ℝ ρ →L[ℝ] EuclideanSpace ℝ ν) (hAB : ∀ g, toE (J + Δ) (B g) = g)
    (hB : ‖B‖ ≤ 1 / 2) :
    ∃ z : ZMod p → ℂ, ∑ i, Complex.normSq (z i) = 1 ∧
      ∀ s : ZMod p, s ≠ 0 → s ≠ -1 → lineTest s z = 3 / ((p : ℂ) + 2) := by
  have hPM := paperMap_eq (p := p) (by omega) rowOf
  rw [hPM] at hA hHess hFw hlin hN
  set q := √(p : ℝ) with hqdef
  have hq70 : 70 ≤ q := by
    rw [hqdef, Real.le_sqrt (by norm_num) (by positivity)]
    have : (4900 : ℝ) ≤ p := by exact_mod_cast hp4900
    linarith
  have hq0 : 0 < q := by linarith
  set τ := 21 / 1000 / q with hτdef
  have hτq : τ * q = 21 / 1000 := by rw [hτdef]; field_simp
  have hτ0 : 0 ≤ τ := by positivity
  set y := w + Φ h with hy
  set F := fun c => redResidual (p := p) rowOf (y + Φ c) with hFdef
  -- smoothness and the Lipschitz bound on the derivative
  have hsmooth : ContDiff ℝ 2 F :=
    (contDiff_redResidual rowOf).comp (contDiff_const.add Φ.contDiff)
  have hd : ∀ c, DifferentiableAt ℝ (fderiv ℝ F) c := fun c =>
    ((hsmooth.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) c
  have hL : ∀ c ∈ closedBall (0 : EuclideanSpace ℝ ν) τ,
      ‖fderiv ℝ F c - toE (J + Δ)‖ ≤ 95 * q * ‖c‖ := by
    intro c hc
    rw [← hA]
    have := Convex.norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ F) (fun x _ => hd x) hHess
      (convex_closedBall 0 τ) (mem_closedBall_self hτ0) hc
    simpa using this
  -- the size of the residual at `y`
  set Fw := redResidual (p := p) rowOf w
  set Fy := redResidual (p := p) rowOf y
  have hFy : q * ‖Fy‖ ≤ 9 / 10 * ‖Fw‖ := by
    have e : Fy = (Fw + toE J h) + (Fy - Fw - toE J h) := by abel
    have := norm_add_le (Fw + toE J h) (Fy - Fw - toE J h)
    rw [← e] at this
    nlinarith
  have hFy2 : q * (q * ‖Fy‖) ≤ 9 / 10 * (1637 / 1000) := by
    have := mul_le_mul_of_nonneg_left hFy hq0.le
    nlinarith [norm_nonneg Fw]
  have hqFy : q * ‖Fy‖ ≤ 210525 / 10 ^ 7 := by
    have h1 : 70 * (q * ‖Fy‖) ≤ q * (q * ‖Fy‖) :=
      mul_le_mul_of_nonneg_right hq70 (by positivity)
    linarith
  have hFyτ : ‖Fy‖ ≤ 10025 / 10000 * τ := by
    have : q * ‖Fy‖ ≤ q * (10025 / 10000 * τ) := by nlinarith
    exact le_of_mul_le_mul_left this hq0
  -- `t < ‖y‖`
  have hty : τ < ‖y‖ := by
    have h1 : ‖w‖ - ‖Φ h‖ ≤ ‖y‖ := by
      have := norm_sub_norm_le w (-Φ h)
      simpa [sub_neg_eq_add, hy] using this
    have h2 : ‖Φ h‖ ≤ ‖h‖ :=
      (Φ.le_opNorm h).trans (mul_le_of_le_one_left (norm_nonneg h) hΦ)
    have h3 : 70 * ‖h‖ ≤ q * ‖h‖ := mul_le_mul_of_nonneg_right hq70 (norm_nonneg h)
    have h4 : 70 * τ ≤ q * τ := mul_le_mul_of_nonneg_right hq70 hτ0
    linarith
  have hBn := norm_nonneg B
  refine exists_fiducial_of_horizontal_certificate rowOf hcover y Φ hΦ (toE (J + Δ)) B τ
    (95 * q) hAB hL (by positivity) hτ0 hty ?_ ?_
  · -- `‖B‖ M t < 1`
    have : ‖B‖ * (95 * q) * τ = 95 * (21 / 1000) * ‖B‖ := by rw [← hτq]; ring
    rw [this]
    linarith
  · -- `‖B F(y)‖ ≤ t − ‖B‖ M t²/2`
    have e : ‖B‖ * (95 * q) * τ ^ 2 / 2 = 95 * (21 / 1000) / 2 * ‖B‖ * τ := by
      rw [← hτq]; ring
    calc ‖B Fy‖ ≤ ‖B‖ * ‖Fy‖ := B.le_opNorm Fy
      _ ≤ 1 / 2 * (10025 / 10000 * τ) :=
          mul_le_mul hB hFyτ (norm_nonneg _) (by norm_num)
      _ ≤ τ - ‖B‖ * (95 * q) * τ ^ 2 / 2 := by
          rw [e]; exact I7_arith hB hτ0

/-- **Page K6.** The inputs of page I7, with `σ(A) ≥ 2` replaced by `J Jᵀ = 36 G`, `G ≻ .16 I`
and `R ≤ 16/625`. -/
theorem exists_fiducial_of_K6 {ρ ν : Type*} [Fintype ρ] [Fintype ν] [DecidableEq ρ]
    (hp4900 : 4900 ≤ p) (rowOf : ρ → ZMod p)
    (hcover : ∀ s : ZMod p, s ≠ 0 → s ≠ -1 → ∃ r, Relation.ReflTransGen RowStep s (rowOf r))
    (w : EuclideanSpace ℂ (ZMod p)) (hw : ‖w‖ = 1)
    (Φ : EuclideanSpace ℝ ν →L[ℝ] EuclideanSpace ℂ (ZMod p)) (hΦ : ‖Φ‖ ≤ 1)
    (h : EuclideanSpace ℝ ν) (hdisp : √(p : ℝ) * ‖h‖ < 1 / 3)
    (J Δ : Matrix ρ ν ℝ)
    (hA : fderiv ℝ (fun c => paperMap rowOf (w + Φ h + Φ c)) 0 = toE (J + Δ))
    (hHess : ∀ c ∈ closedBall (0 : EuclideanSpace ℝ ν) (21 / 1000 / √(p : ℝ)),
      ‖fderiv ℝ (fderiv ℝ (fun c => paperMap rowOf (w + Φ h + Φ c))) c‖ ≤ 95 * √(p : ℝ))
    (hFw : √(p : ℝ) * ‖paperMap rowOf w‖ ≤ 1637 / 1000)
    (hlin : √(p : ℝ) * ‖paperMap rowOf w + toE J h‖ ≤ 52 / 100 * ‖paperMap rowOf w‖)
    (hN : √(p : ℝ) * ‖paperMap rowOf (w + Φ h) - paperMap rowOf w - toE J h‖ ≤
      38 / 100 * ‖paperMap rowOf w‖)
    (G : Matrix ρ ρ ℝ) (hG : J * Jᵀ = (36 : ℝ) • G) (hGb : (G - (4 / 25 : ℝ) • 1).PosDef)
    (hR : ∑ u, ∑ v, (∑ j, Δ u j * Δ v j) ^ 2 ≤ 16 / 625) :
    ∃ z : ZMod p → ℂ, ∑ i, Complex.normSq (z i) = 1 ∧
      ∀ s : ZMod p, s ≠ 0 → s ≠ -1 → lineTest s z = 3 / ((p : ℂ) + 2) := by
  obtain ⟨B, hAB, hB⟩ := right_inverse_K6 J Δ G hG hGb hR
  exact exists_fiducial_of_I7 hp4900 rowOf hcover w hw Φ hΦ h hdisp J Δ hA hHess hFw hlin hN
    B hAB hB

/-- **Pages K5–K6 and I7 together.** Rows are the ordinary rows `ι` followed by the repeated and
isotropic rows `μ`. If `J Jᵀ = 36 G` for `G = [[L + U₀C₀U₀ᵀ, B], [Bᵀ, D]]`, and the tests of
Part K, Theorem 3 pass with `b = .16`, then the inputs of page I7 and `R ≤ 16/625` give an exact
fiducial. -/
theorem exists_fiducial_of_transfer_tests {ι κ μ γ ν : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] [Fintype γ] [DecidableEq γ]
    [Fintype ν]
    (hp4900 : 4900 ≤ p) (rowOf : ι ⊕ μ → ZMod p)
    (hcover : ∀ s : ZMod p, s ≠ 0 → s ≠ -1 → ∃ r, Relation.ReflTransGen RowStep s (rowOf r))
    (w : EuclideanSpace ℂ (ZMod p)) (hw : ‖w‖ = 1)
    (Φ : EuclideanSpace ℝ ν →L[ℝ] EuclideanSpace ℂ (ZMod p)) (hΦ : ‖Φ‖ ≤ 1)
    (h : EuclideanSpace ℝ ν) (hdisp : √(p : ℝ) * ‖h‖ < 1 / 3)
    (J Δ : Matrix (ι ⊕ μ) ν ℝ)
    (hA : fderiv ℝ (fun c => paperMap rowOf (w + Φ h + Φ c)) 0 = toE (J + Δ))
    (hHess : ∀ c ∈ closedBall (0 : EuclideanSpace ℝ ν) (21 / 1000 / √(p : ℝ)),
      ‖fderiv ℝ (fderiv ℝ (fun c => paperMap rowOf (w + Φ h + Φ c))) c‖ ≤ 95 * √(p : ℝ))
    (hFw : √(p : ℝ) * ‖paperMap rowOf w‖ ≤ 1637 / 1000)
    (hlin : √(p : ℝ) * ‖paperMap rowOf w + toE J h‖ ≤ 52 / 100 * ‖paperMap rowOf w‖)
    (hN : √(p : ℝ) * ‖paperMap rowOf (w + Φ h) - paperMap rowOf w - toE J h‖ ≤
      38 / 100 * ‖paperMap rowOf w‖)
    (L : Matrix ι ι ℝ) (U₀ : Matrix ι κ ℝ) (C₀ : Matrix κ κ ℝ) (Bm : Matrix ι μ ℝ)
    (D : Matrix μ μ ℝ) (Q : Matrix ι γ ℝ) (a c : ℝ)
    (hG : J * Jᵀ = (36 : ℝ) • fromBlocks (L + U₀ * C₀ * U₀ᵀ) Bm Bmᵀ D)
    (hab : 4 / 25 < a) (hc : c ≠ 0) (hC₀ : C₀ᵀ = C₀)
    (hL : (L - a • 1).PosSemidef) (hD : (D - (4 / 25 : ℝ) • 1).PosDef)
    (hS : (Transfer.Smat L Q a (4 / 25)).PosDef)
    (hH : (Transfer.Hmat L Q (fromCols U₀ (c • Bm)) a (4 / 25)).PosDef)
    (hHK : ((Transfer.Hmat L Q (fromCols U₀ (c • Bm)) a (4 / 25))⁻¹ +
      fromBlocks C₀ 0 0 (-(c ^ 2)⁻¹ • (D - (4 / 25 : ℝ) • 1)⁻¹)).PosDef)
    (hR : ∑ u, ∑ v, (∑ j, Δ u j * Δ v j) ^ 2 ≤ 16 / 625) :
    ∃ z : ZMod p → ℂ, ∑ i, Complex.normSq (z i) = 1 ∧
      ∀ s : ZMod p, s ≠ 0 → s ≠ -1 → lineTest s z = 3 / ((p : ℂ) + 2) :=
  exists_fiducial_of_K6 hp4900 rowOf hcover w hw Φ hΦ h hdisp J Δ hA hHess hFw hlin hN _ hG
    (Transfer.transfer_test L U₀ C₀ Bm D Q a (4 / 25) c hab hc hC₀ hL hD hS hH hHK) hR

end CliffordOrbit
