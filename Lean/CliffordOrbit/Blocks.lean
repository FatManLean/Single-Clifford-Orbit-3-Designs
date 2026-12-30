import CliffordOrbit.GramIdentity

/-!
# The conditional theorem with the tests stated on the count matrix

The block form `G = [[L + U₀C₀U₀ᵀ, B], [Bᵀ, D]]` of Part K is not an extra hypothesis: for any
`U₀`, `C₀` one may take `B`, `D` to be the blocks of the explicit count matrix
`G = p⁻¹ D Dᵀ + b bᵀ/(p²(p − 1))` and `L` its ordinary block minus `U₀C₀U₀ᵀ`. Then
`exists_fiducial_blocks` states the transfer tests directly on the blocks of `G`. Part K's formula
`L = I + EK` (pages K2–K4) identifies this `L` with an explicit kernel; it is needed to *prove* the
tests, not to state them.
-/

open Matrix

namespace CliffordOrbit

variable {p : ℕ} [hp : Fact p.Prime]

lemma Gcount_symm {ρ : Type*} (rowOf : ρ → ZMod p) : (Gcount rowOf)ᵀ = Gcount rowOf := by
  ext u w
  simp only [transpose_apply, Gcount]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun z _ => mul_comm _ _
  · ring

lemma blocks_of_symm {ι μ : Type*} (G : Matrix (ι ⊕ μ) (ι ⊕ μ) ℝ) (hG : Gᵀ = G)
    (U : Matrix ι ι ℝ) :
    G = fromBlocks (G.toBlocks₁₁ - U + U) G.toBlocks₁₂ G.toBlocks₁₂ᵀ G.toBlocks₂₂ := by
  have h21 : G.toBlocks₂₁ = G.toBlocks₁₂ᵀ := by
    ext i j
    simp only [toBlocks₂₁, toBlocks₁₂, transpose_apply, of_apply]
    conv_lhs => rw [← hG]
    rfl
  rw [sub_add_cancel, ← h21, fromBlocks_toBlocks]

/-- **The conditional theorem for `p ≡ 7, 19 (mod 24)` with Part K's tests stated on the
blocks of the explicit count matrix.** `U₀`, `C₀`, `Q`, `a`, `b` are free; the paper takes
`U₀ = [e, d, a, b]`, `C₀` from page K3, `Q = [W₀, L W₀, …]`, `a = .22` or `.18`, `b = p²`. -/
theorem exists_fiducial_blocks {ι κ μ γ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] [Fintype γ] [DecidableEq γ]
    (hp4900 : 4900 ≤ p) (hp4 : p % 4 = 3) (c : ZMod p) (hc : c ≠ 0) (rowOf : ι ⊕ μ → ZMod p)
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
    (U₀ : Matrix ι κ ℝ) (C₀ : Matrix κ κ ℝ) (Q : Matrix ι γ ℝ) (a b : ℝ)
    (hab : 4 / 25 < a) (hb : b ≠ 0) (hC₀ : C₀ᵀ = C₀)
    (hL : ((Gcount rowOf).toBlocks₁₁ - U₀ * C₀ * U₀ᵀ - a • 1).PosSemidef)
    (hD : ((Gcount rowOf).toBlocks₂₂ - (4 / 25 : ℝ) • 1).PosDef)
    (hS : (Transfer.Smat ((Gcount rowOf).toBlocks₁₁ - U₀ * C₀ * U₀ᵀ) Q a (4 / 25)).PosDef)
    (hH : (Transfer.Hmat ((Gcount rowOf).toBlocks₁₁ - U₀ * C₀ * U₀ᵀ) Q
      (fromCols U₀ (b • (Gcount rowOf).toBlocks₁₂)) a (4 / 25)).PosDef)
    (hHK : ((Transfer.Hmat ((Gcount rowOf).toBlocks₁₁ - U₀ * C₀ * U₀ᵀ) Q
      (fromCols U₀ (b • (Gcount rowOf).toBlocks₁₂)) a (4 / 25))⁻¹ +
      fromBlocks C₀ 0 0 (-(b ^ 2)⁻¹ • ((Gcount rowOf).toBlocks₂₂ - (4 / 25 : ℝ) • 1)⁻¹)).PosDef)
    (hR : let Δ := Mof (fderiv ℝ (fun x => paperMap rowOf (wc c + Φp c h + Φp c x)) 0) -
        Jp c rowOf
      ∑ u, ∑ v, (∑ j, Δ u j * Δ v j) ^ 2 ≤ 16 / 625) :
    ∃ z : ZMod p → ℂ, ∑ i, Complex.normSq (z i) = 1 ∧
      ∀ s : ZMod p, s ≠ 0 → s ≠ -1 → lineTest s z = 3 / ((p : ℂ) + 2) :=
  exists_fiducial_counts hp4900 hp4 c hc rowOf hrow hcard hcover h hdisp hHess hlin hN
    ((Gcount rowOf).toBlocks₁₁ - U₀ * C₀ * U₀ᵀ) U₀ C₀ (Gcount rowOf).toBlocks₁₂
    (Gcount rowOf).toBlocks₂₂ Q a b (blocks_of_symm _ (Gcount_symm rowOf) _) hab hb hC₀ hL hD
    hS hH hHK hR

end CliffordOrbit
