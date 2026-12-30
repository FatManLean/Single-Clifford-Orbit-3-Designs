import CliffordOrbit.Blocks

/-!
# Page I7 with free constants

`exists_fiducial_of_I7` fixes the paper's numbers (`σ(A) ≥ 2`, linear error `.52`, remainder
`.38`, curvature `95` on radius `.021/√p`). The transfer note proposes other combinations, for
example curvature `69.4` on radius `.0287/√p` with linear error `1.08` (its page T13), or
`σ(A) ≥ 1.98` with remainder `.425` (its page T17). `exists_fiducial_of_I7_gen` takes all the
constants as parameters, with the two inequalities of page I7 as hypotheses:

* `H t < σ` (the step is a contraction),
* `(ℓ + ν) · 1.637 ≤ q₀ (σ t − H t²/2)` (the ball is mapped into itself), for `q₀ ≤ √p`,

together with `t + 1/3 < q₀`. `exists_fiducial_blocks_gen` combines it with the K6 corollary and
the transfer test on the blocks of the count matrix.
-/

open Metric Matrix
open CliffordOrbit.Corollary

namespace CliffordOrbit

variable {p : ℕ} [hp : Fact p.Prime]

lemma I7_small_arith {σ H t q q0 X Y Bn : ℝ} (hσ : 0 < σ) (hq0 : 0 < q0) (hq : q0 ≤ q)
    (hX : 0 ≤ X) (hBn : 0 ≤ Bn) (hBσ : Bn ≤ 1 / σ) (ht : 0 ≤ t)
    (hY : q * (q * X) ≤ Y) (hsmall : Y ≤ q0 * (σ * t - H * t ^ 2 / 2)) :
    Bn * X ≤ t / q - Bn * (H * q) * (t / q) ^ 2 / 2 := by
  have hqpos : 0 < q := lt_of_lt_of_le hq0 hq
  have hYn : 0 ≤ Y := le_trans (by positivity) hY
  have hK : 0 ≤ σ * t - H * t ^ 2 / 2 := by
    by_contra hneg
    push_neg at hneg
    have : q0 * (σ * t - H * t ^ 2 / 2) < 0 := mul_neg_of_pos_of_neg hq0 hneg
    linarith
  -- `X ≤ (σ t − H t²/2)/q`, through `q² X ≤ q₀ K ≤ q K`
  have hX2 : q * X ≤ σ * t - H * t ^ 2 / 2 := by
    have h1 : q * (q * X) ≤ q * (σ * t - H * t ^ 2 / 2) :=
      le_trans hY (le_trans hsmall (mul_le_mul_of_nonneg_right hq hK))
    exact le_of_mul_le_mul_left h1 hqpos
  have e : t / q - Bn * (H * q) * (t / q) ^ 2 / 2 = (t - Bn * H * t ^ 2 / 2) / q := by
    field_simp
  rw [e, le_div_iff₀ hqpos]
  -- `Bn X q ≤ Bn (σ t − H t²/2) ≤ t − Bn H t²/2`
  have h2 : Bn * X * q ≤ Bn * (σ * t - H * t ^ 2 / 2) := by
    rw [mul_assoc, mul_comm X q]
    exact mul_le_mul_of_nonneg_left hX2 hBn
  have h3 : Bn * σ ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hBσ hσ.le
    rwa [one_div, inv_mul_cancel₀ hσ.ne'] at this
  nlinarith

lemma tri_scale {q A X Y W ℓ ν : ℝ} (hq : 0 ≤ q) (h1 : A ≤ X + Y) (hX : q * X ≤ ℓ * W)
    (hY : q * Y ≤ ν * W) : q * A ≤ (ℓ + ν) * W :=
  calc q * A ≤ q * (X + Y) := mul_le_mul_of_nonneg_left h1 hq
    _ = q * X + q * Y := by ring
    _ ≤ ℓ * W + ν * W := add_le_add hX hY
    _ = (ℓ + ν) * W := by ring

lemma sq_scale {q A W ℓν c : ℝ} (hq : 0 ≤ q) (hℓν : 0 ≤ ℓν) (h1 : q * A ≤ ℓν * W)
    (hW : q * W ≤ c) : q * (q * A) ≤ ℓν * c :=
  calc q * (q * A) ≤ q * (ℓν * W) := mul_le_mul_of_nonneg_left h1 hq
    _ = ℓν * (q * W) := by ring
    _ ≤ ℓν * c := mul_le_mul_of_nonneg_left hW hℓν

lemma radius_lt {q t τ hn yn wn Φn : ℝ} (hq : 0 < q) (hτ : τ = t / q) (htq : t + 1 / 3 < q)
    (hd : q * hn < 1 / 3) (hw : wn = 1) (h1 : wn - Φn ≤ yn) (h2 : Φn ≤ hn) : τ < yn := by
  have h3 : hn < 1 / 3 / q := by rw [lt_div_iff₀ hq]; linarith
  have h4 : (t + 1 / 3) / q < 1 := by rw [div_lt_one hq]; exact htq
  have h5 : τ + hn < (t + 1 / 3) / q := by rw [hτ, add_div]; linarith
  linarith

/-- **Page I7 with free constants.** -/
theorem exists_fiducial_of_I7_gen {ρ ν : Type*} [Fintype ρ] [Fintype ν]
    (σ ℓ ν' H t q0 : ℝ) (hσ : 0 < σ) (hℓ : 0 ≤ ℓ) (hν : 0 ≤ ν') (ht : 0 ≤ t)
    (hHt : H * t < σ) (hq0 : 0 < q0) (hq0p : q0 ≤ √(p : ℝ)) (htq : t + 1 / 3 < q0)
    (hsmall : (ℓ + ν') * (1637 / 1000) ≤ q0 * (σ * t - H * t ^ 2 / 2))
    (rowOf : ρ → ZMod p) (h5 : 5 ≤ p)
    (hcover : ∀ s : ZMod p, s ≠ 0 → s ≠ -1 → ∃ r, Relation.ReflTransGen RowStep s (rowOf r))
    (w : EuclideanSpace ℂ (ZMod p)) (hw : ‖w‖ = 1)
    (Φ : EuclideanSpace ℝ ν →L[ℝ] EuclideanSpace ℂ (ZMod p)) (hΦ : ‖Φ‖ ≤ 1)
    (h : EuclideanSpace ℝ ν) (hdisp : √(p : ℝ) * ‖h‖ < 1 / 3)
    (J Δ : Matrix ρ ν ℝ)
    (hA : fderiv ℝ (fun c => paperMap rowOf (w + Φ h + Φ c)) 0 = toE (J + Δ))
    (hHess : ∀ c ∈ closedBall (0 : EuclideanSpace ℝ ν) (t / √(p : ℝ)),
      ‖fderiv ℝ (fderiv ℝ (fun c => paperMap rowOf (w + Φ h + Φ c))) c‖ ≤ H * √(p : ℝ))
    (hFw : √(p : ℝ) * ‖paperMap rowOf w‖ ≤ 1637 / 1000)
    (hlin : √(p : ℝ) * ‖paperMap rowOf w + toE J h‖ ≤ ℓ * ‖paperMap rowOf w‖)
    (hN : √(p : ℝ) * ‖paperMap rowOf (w + Φ h) - paperMap rowOf w - toE J h‖ ≤
      ν' * ‖paperMap rowOf w‖)
    (B : EuclideanSpace ℝ ρ →L[ℝ] EuclideanSpace ℝ ν) (hAB : ∀ g, toE (J + Δ) (B g) = g)
    (hB : ‖B‖ ≤ 1 / σ) :
    ∃ z : ZMod p → ℂ, ∑ i, Complex.normSq (z i) = 1 ∧
      ∀ s : ZMod p, s ≠ 0 → s ≠ -1 → lineTest s z = 3 / ((p : ℂ) + 2) := by
  have hPM := paperMap_eq (p := p) h5 rowOf
  rw [hPM] at hA hHess hFw hlin hN
  set q := √(p : ℝ) with hqdef
  have hq0' : 0 < q := lt_of_lt_of_le hq0 hq0p
  set τ := t / q with hτdef
  have hτ0 : 0 ≤ τ := by positivity
  set y := w + Φ h with hy
  set F := fun c => redResidual (p := p) rowOf (y + Φ c) with hFdef
  have hH0 : 0 ≤ H := by
    have h0 := hHess 0 (mem_closedBall_self hτ0)
    have h1 : (0 : ℝ) ≤ H * q := le_trans (norm_nonneg (fderiv ℝ (fderiv ℝ F) 0)) h0
    exact le_of_mul_le_mul_right (by rw [zero_mul]; exact h1) hq0'
  have hsmooth : ContDiff ℝ 2 F :=
    (contDiff_redResidual rowOf).comp (contDiff_const.add Φ.contDiff)
  have hd : ∀ c, DifferentiableAt ℝ (fderiv ℝ F) c := fun c =>
    ((hsmooth.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) c
  have hL : ∀ c ∈ closedBall (0 : EuclideanSpace ℝ ν) τ,
      ‖fderiv ℝ F c - toE (J + Δ)‖ ≤ H * q * ‖c‖ := by
    intro c hc
    rw [← hA]
    have := Convex.norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ F) (fun x _ => hd x) hHess
      (convex_closedBall 0 τ) (mem_closedBall_self hτ0) hc
    simpa using this
  set Fw := redResidual (p := p) rowOf w
  set Fy := redResidual (p := p) rowOf y
  have hFy : q * ‖Fy‖ ≤ (ℓ + ν') * ‖Fw‖ := by
    have e : Fy = (Fw + toE J h) + (Fy - Fw - toE J h) := by abel
    have h1 := norm_add_le (Fw + toE J h) (Fy - Fw - toE J h)
    rw [← e] at h1
    exact tri_scale hq0'.le h1 hlin hN
  have hFy2 : q * (q * ‖Fy‖) ≤ (ℓ + ν') * (1637 / 1000) :=
    sq_scale hq0'.le (add_nonneg hℓ hν) hFy hFw
  have hty : τ < ‖y‖ := by
    have h1 : ‖w‖ - ‖Φ h‖ ≤ ‖y‖ := by
      have := norm_sub_norm_le w (-Φ h)
      simpa [sub_neg_eq_add, hy] using this
    have h2 : ‖Φ h‖ ≤ ‖h‖ :=
      (Φ.le_opNorm h).trans (mul_le_of_le_one_left (norm_nonneg h) hΦ)
    exact radius_lt hq0' hτdef (lt_of_lt_of_le htq hq0p) hdisp hw h1 h2
  have hBn := norm_nonneg B
  refine exists_fiducial_of_horizontal_certificate rowOf hcover y Φ hΦ (toE (J + Δ)) B τ
    (H * q) hAB hL (by positivity) hτ0 hty ?_ ?_
  · -- `‖B‖ M t < 1`
    have : ‖B‖ * (H * q) * τ = ‖B‖ * (H * t) := by rw [hτdef]; field_simp
    rw [this]
    calc ‖B‖ * (H * t) ≤ 1 / σ * (H * t) :=
          mul_le_mul_of_nonneg_right hB (mul_nonneg hH0 ht)
      _ < 1 / σ * σ := mul_lt_mul_of_pos_left hHt (by positivity)
      _ = 1 := by field_simp
  · -- `‖B F(y)‖ ≤ t − ‖B‖ M t²/2`
    calc ‖B (redResidual (p := p) rowOf y)‖ ≤ ‖B‖ * ‖Fy‖ := B.le_opNorm _
      _ ≤ τ - ‖B‖ * (H * q) * τ ^ 2 / 2 :=
          I7_small_arith hσ hq0 hq0p (norm_nonneg _) hBn hB ht hFy2 hsmall

open Matrix in
/-- **The conditional theorem with free constants, at the quartic state in the paper's
coordinates.** The transfer test with threshold `b'`, `s² ≤ 36 b'`, `R ≤ r⁴` and `r < s` give
`σ(A) ≥ s − r`; page I7 then needs only the two inequalities on the constants. -/
theorem exists_fiducial_blocks_gen {ι κ μ γ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] [Fintype γ] [DecidableEq γ]
    (b' s r ℓ ν' H t q0 : ℝ) (hs2 : s ^ 2 ≤ 36 * b') (hr : 0 ≤ r) (hrs : r < s)
    (hℓ : 0 ≤ ℓ) (hν : 0 ≤ ν') (ht : 0 ≤ t) (hHt : H * t < s - r) (hq0 : 0 < q0)
    (hq0p : q0 ≤ √(p : ℝ)) (htq : t + 1 / 3 < q0)
    (hsmall : (ℓ + ν') * (1637 / 1000) ≤ q0 * ((s - r) * t - H * t ^ 2 / 2))
    (hp4900 : 4900 ≤ p) (hp4 : p % 4 = 3) (c : ZMod p) (hc : c ≠ 0) (rowOf : ι ⊕ μ → ZMod p)
    (hrow : ∀ r, rowOf r ≠ 0 ∧ rowOf r ≠ -1) (hcard : 6 * Fintype.card (ι ⊕ μ) ≤ p + 5)
    (hcover : ∀ s : ZMod p, s ≠ 0 → s ≠ -1 → ∃ r, Relation.ReflTransGen RowStep s (rowOf r))
    (h : EuclideanSpace ℝ (HIdx p)) (hdisp : √(p : ℝ) * ‖h‖ < 1 / 3)
    (hHess : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (HIdx p)) (t / √(p : ℝ)),
      ‖fderiv ℝ (fderiv ℝ (fun x => paperMap rowOf (wc c + Φp c h + Φp c x))) x‖ ≤
        H * √(p : ℝ))
    (hlin : √(p : ℝ) * ‖paperMap rowOf (wc c) + toE (Jp c rowOf) h‖ ≤
      ℓ * ‖paperMap rowOf (wc c)‖)
    (hN : √(p : ℝ) * ‖paperMap rowOf (wc c + Φp c h) - paperMap rowOf (wc c) -
      toE (Jp c rowOf) h‖ ≤ ν' * ‖paperMap rowOf (wc c)‖)
    (U₀ : Matrix ι κ ℝ) (C₀ : Matrix κ κ ℝ) (Q : Matrix ι γ ℝ) (a b : ℝ)
    (hab : b' < a) (hb : b ≠ 0) (hC₀ : C₀ᵀ = C₀)
    (hL : ((Gcount rowOf).toBlocks₁₁ - U₀ * C₀ * U₀ᵀ - a • 1).PosSemidef)
    (hD : ((Gcount rowOf).toBlocks₂₂ - b' • 1).PosDef)
    (hS : (Transfer.Smat ((Gcount rowOf).toBlocks₁₁ - U₀ * C₀ * U₀ᵀ) Q a b').PosDef)
    (hH : (Transfer.Hmat ((Gcount rowOf).toBlocks₁₁ - U₀ * C₀ * U₀ᵀ) Q
      (fromCols U₀ (b • (Gcount rowOf).toBlocks₁₂)) a b').PosDef)
    (hHK : ((Transfer.Hmat ((Gcount rowOf).toBlocks₁₁ - U₀ * C₀ * U₀ᵀ) Q
      (fromCols U₀ (b • (Gcount rowOf).toBlocks₁₂)) a b')⁻¹ +
      fromBlocks C₀ 0 0 (-(b ^ 2)⁻¹ • ((Gcount rowOf).toBlocks₂₂ - b' • 1)⁻¹)).PosDef)
    (hR : let Δ := Mof (fderiv ℝ (fun x => paperMap rowOf (wc c + Φp c h + Φp c x)) 0) -
        Jp c rowOf
      ∑ u, ∑ v, (∑ j, Δ u j * Δ v j) ^ 2 ≤ r ^ 4) :
    ∃ z : ZMod p → ℂ, ∑ i, Complex.normSq (z i) = 1 ∧
      ∀ s : ZMod p, s ≠ 0 → s ≠ -1 → lineTest s z = 3 / ((p : ℂ) + 2) := by
  set A := fderiv ℝ (fun x => paperMap rowOf (wc c + Φp c h + Φp c x)) 0 with hAdef
  set G := Gcount rowOf with hGdef
  -- the transfer test
  have hGb := Transfer.transfer_test (G.toBlocks₁₁ - U₀ * C₀ * U₀ᵀ) U₀ C₀ G.toBlocks₁₂
    G.toBlocks₂₂ Q a b' b hab hb hC₀ hL hD hS hH hHK
  rw [← blocks_of_symm G (Gcount_symm rowOf) _] at hGb
  -- `J Jᵀ = 36 G`
  have hJ : Jp c rowOf * (Jp c rowOf)ᵀ = (36 : ℝ) • G := by
    rw [Jp_mul_transpose (by omega) hp4 c hc, Gbar_eq_Gcount (by omega) rowOf hrow]
  obtain ⟨B, hAB, hB⟩ := right_inverse_of_gram (Jp c rowOf) (Mof A - Jp c rowOf) G b' s r hJ
    hGb hs2 hr hR hrs
  have hσ : 0 < s - r := by linarith
  refine exists_fiducial_of_I7_gen (s - r) ℓ ν' H t q0 hσ hℓ hν ht hHt hq0 hq0p htq hsmall rowOf
    (by omega) hcover (wc c) (norm_wc c) (Φp c) (norm_Φp_le c) h hdisp (Jp c rowOf)
    (Mof A - Jp c rowOf) ?_ hHess (sqrt_mul_norm_paperMap_wc (by omega) c hc rowOf hrow hcard)
    hlin hN B hAB (by rw [one_div]; exact hB)
  rw [add_sub_cancel, toE_Mof]

/-- The paper's constants (pages I7, K6) satisfy the hypotheses on the constants:
`b' = .16`, `s = 2.4`, `r = .4`, `ℓ = .52`, `ν = .38`, `H = 95`, `t = .021`, `q₀ = 70`. -/
lemma constants_paper :
    (12 / 5 : ℝ) ^ 2 ≤ 36 * (4 / 25) ∧ (95 : ℝ) * (21 / 1000) < 12 / 5 - 2 / 5 ∧
      ((52 : ℝ) / 100 + 38 / 100) * (1637 / 1000) ≤
        70 * ((12 / 5 - 2 / 5) * (21 / 1000) - 95 * (21 / 1000) ^ 2 / 2) ∧
      (21 : ℝ) / 1000 + 1 / 3 < 70 := by
  norm_num

/-- The constants of the transfer note's page T13: `H = 69.4`, `t = .0287`, `ℓ = 1.08`,
`ν = .38`, `q₀ = 85` (that is `p ≥ 7225`), with `s = 2.4`, `r = .4`. -/
lemma constants_T13 :
    (694 / 10 : ℝ) * (287 / 10000) < 12 / 5 - 2 / 5 ∧
      ((108 : ℝ) / 100 + 38 / 100) * (1637 / 1000) ≤
        85 * ((12 / 5 - 2 / 5) * (287 / 10000) - 694 / 10 * (287 / 10000) ^ 2 / 2) ∧
      (287 : ℝ) / 10000 + 1 / 3 < 85 := by
  norm_num

end CliffordOrbit
