import CliffordOrbit.Gram
import CliffordOrbit.Counts

/-!
# The cone identity

Transfer note, page T8, identity (3): for `p ≡ 3 (mod 4)`, `Re ∑_{λ ≠ 0} e(D λ⁴) = p [D = 0] − 1`
(`re_sum_fourth`). Averaging over scalings turns an exponential sum over a cone with a quartic
phase into a point count: `(p − 1) Re ∑_{x ∈ V} e(φ(x)) = p #{x ∈ V : φ(x) = 0} − #V`
(`cone_sum`). This is how the Gram entries of the curvature bound become counts, with no curve
estimates.
-/

open Finset ComplexConjugate

namespace CliffordOrbit

variable {p : ℕ} [hp : Fact p.Prime]

/-- **Identity (3)**: `Re ∑_{λ ≠ 0} e(D λ⁴) = p [D = 0] − 1` for `p ≡ 3 (mod 4)`. -/
theorem re_sum_fourth (hp4 : p % 4 = 3) (D : ZMod p) :
    (∑ l : {l : ZMod p // l ≠ 0}, psi (D * l.1 ^ 4)).re = (if D = 0 then (p : ℝ) else 0) - 1 := by
  have h := sum_fourth_power hp4 1 one_ne_zero (fun q => (psi (D * q)).re) (fun q => by
    show (psi (D * -q)).re = (psi (D * q)).re
    rw [show D * -q = -(D * q) by ring, ← conj_psi, Complex.conj_re])
  simp only [one_mul] at h
  rw [Complex.re_sum, h, ← Complex.re_sum, sum_eq_sum_ne (fun q => psi (D * q))]
  simp only [mul_zero, psi_zero]
  have : ∑ q : ZMod p, psi (D * q) = if D = 0 then (p : ℂ) else 0 := by
    rw [← sum_psi_mul D]
    exact Finset.sum_congr rfl fun q _ => by rw [mul_comm]
  rw [this]
  split_ifs <;> simp

/-- **The cone identity.** For a set `V` closed under nonzero scalings and a phase homogeneous of
degree four, `(p − 1) Re ∑_{x ∈ V} e(φ(x)) = p #{x ∈ V : φ(x) = 0} − #V`. -/
theorem cone_sum (hp4 : p % 4 = 3) {m : ℕ} (V : Finset (Fin m → ZMod p))
    (hV : ∀ l : ZMod p, l ≠ 0 → ∀ x ∈ V, l • x ∈ V) (φ : (Fin m → ZMod p) → ZMod p)
    (hφ : ∀ (l : ZMod p) x, φ (l • x) = l ^ 4 * φ x) :
    ((p : ℝ) - 1) * (∑ x ∈ V, psi (φ x)).re =
      p * (V.filter fun x => φ x = 0).card - V.card := by
  classical
  -- scaling by `l ≠ 0` permutes `V`
  have hperm : ∀ l : {l : ZMod p // l ≠ 0},
      ∑ x ∈ V, psi (φ x) = ∑ x ∈ V, psi (l.1 ^ 4 * φ x) := by
    intro l
    have hinj : ∀ x ∈ V, ∀ y ∈ V, l.1 • x = l.1 • y → x = y := fun x _ y _ hxy => by
      have := congrArg (fun z => l.1⁻¹ • z) hxy
      simpa [smul_smul, inv_mul_cancel₀ l.2] using this
    have himg : V.image (fun x => l.1 • x) = V := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        exact hV l.1 l.2 x hx
      · rw [Finset.card_image_of_injOn (fun x hx y hy hxy => hinj x hx y hy hxy)]
    conv_lhs => rw [← himg]
    rw [Finset.sum_image (fun x hx y hy hxy => hinj x hx y hy hxy)]
    exact Finset.sum_congr rfl fun x _ => by rw [hφ]
  have hcard : (Finset.univ : Finset {l : ZMod p // l ≠ 0}).card = p - 1 := by
    rw [Finset.card_univ, Fintype.card_subtype_compl, ZMod.card, Fintype.card_unique]
  have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp.out.one_le, Nat.cast_one]
  have key : ((p : ℝ) - 1) * (∑ x ∈ V, psi (φ x)).re =
      ∑ x ∈ V, (∑ l : {l : ZMod p // l ≠ 0}, psi (φ x * l.1 ^ 4)).re := by
    calc ((p : ℝ) - 1) * (∑ x ∈ V, psi (φ x)).re
        = ∑ l : {l : ZMod p // l ≠ 0}, (∑ x ∈ V, psi (φ x)).re := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul, hp1]
      _ = ∑ l : {l : ZMod p // l ≠ 0}, (∑ x ∈ V, psi (l.1 ^ 4 * φ x)).re :=
          Finset.sum_congr rfl fun l _ => by rw [hperm l]
      _ = ∑ x ∈ V, (∑ l : {l : ZMod p // l ≠ 0}, psi (φ x * l.1 ^ 4)).re := by
          simp_rw [Complex.re_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun l _ => by rw [mul_comm]
  rw [key]
  simp_rw [re_sum_fourth hp4]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_comm]

/-! ### Frobenius bounds from Gram row sums -/

section frob

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Gram row sums bound a weighted sum.** If every row of the Gram matrix
`Γ_{vv'} = Re ∑_k K_{vk} conj K_{v'k}` has absolute sum at most `C`, then
`∑_k |∑_v g_v K_{vk}|² ≤ C ∑_v g_v²`. -/
theorem frob_le_gram (K : ι → κ → ℂ) (g : ι → ℝ) (C : ℝ)
    (hC : ∀ v, ∑ v', |(∑ k, K v k * conj (K v' k)).re| ≤ C) :
    ∑ k, Complex.normSq (∑ v, (g v : ℂ) * K v k) ≤ C * ∑ v, g v ^ 2 := by
  set Γ : ι → ι → ℝ := fun v v' => (∑ k, K v k * conj (K v' k)).re with hΓ
  have hsymm : ∀ v v', |Γ v v'| = |Γ v' v| := fun v v' => by
    simp only [hΓ]
    rw [← Complex.conj_re, map_sum]
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, Complex.conj_conj, mul_comm]
  have e : ∑ k, Complex.normSq (∑ v, (g v : ℂ) * K v k) = ∑ v, ∑ v', g v * g v' * Γ v v' := by
    have h1 : ∀ k, Complex.normSq (∑ v, (g v : ℂ) * K v k) =
        ∑ v, ∑ v', g v * g v' * (K v k * conj (K v' k)).re := by
      intro k
      rw [show Complex.normSq (∑ v, (g v : ℂ) * K v k) =
        ((∑ v, (g v : ℂ) * K v k) * conj (∑ v, (g v : ℂ) * K v k)).re by
          rw [Complex.mul_conj, Complex.ofReal_re]]
      rw [map_sum, Finset.sum_mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun v' _ => ?_
      rw [map_mul, Complex.conj_ofReal, show (g v : ℂ) * K v k * ((g v' : ℂ) * conj (K v' k)) =
        ((g v * g v' : ℝ) : ℂ) * (K v k * conj (K v' k)) by push_cast; ring,
        Complex.re_ofReal_mul]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v' _ => ?_
    simp only [hΓ, Complex.re_sum, Finset.mul_sum]
  rw [e]
  have hterm : ∀ v v', g v * g v' * Γ v v' ≤ (g v ^ 2 / 2) * |Γ v v'| + (g v' ^ 2 / 2) * |Γ v v'| :=
    fun v v' => by
      have h1 : g v * g v' * Γ v v' ≤ |g v * g v'| * |Γ v v'| := by
        rw [← abs_mul]; exact le_abs_self _
      have h2 : |g v * g v'| ≤ g v ^ 2 / 2 + g v' ^ 2 / 2 := by
        rw [abs_mul]
        nlinarith [sq_nonneg (|g v| - |g v'|), sq_abs (g v), sq_abs (g v')]
      nlinarith [abs_nonneg (Γ v v'), mul_le_mul_of_nonneg_right h2 (abs_nonneg (Γ v v'))]
  calc ∑ v, ∑ v', g v * g v' * Γ v v'
      ≤ ∑ v, ∑ v', ((g v ^ 2 / 2) * |Γ v v'| + (g v' ^ 2 / 2) * |Γ v v'|) :=
        Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun v' _ => hterm v v'
    _ = ∑ v, (g v ^ 2 / 2) * ∑ v', |Γ v v'| + ∑ v', (g v' ^ 2 / 2) * ∑ v, |Γ v' v| := by
        simp only [Finset.sum_add_distrib]
        congr 1
        · simp only [Finset.mul_sum]
        · rw [Finset.sum_comm]
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun v' _ => Finset.sum_congr rfl fun v _ => by rw [hsymm]
    _ ≤ ∑ v, (g v ^ 2 / 2) * C + ∑ v', (g v' ^ 2 / 2) * C := by
        gcongr with v _ v' _
        · exact hC v
        · exact hC v'
    _ = C * ∑ v, g v ^ 2 := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring

/-- **Cauchy–Schwarz for a kernel.** `|∑ K(t,t') α_t β_t'| ≤ ‖K‖_F ‖α‖ ‖β‖`, squared. -/
theorem kernel_cs (K : κ → κ → ℂ) (α β : κ → ℂ) :
    Complex.normSq (∑ t, ∑ t', K t t' * α t * β t') ≤
      (∑ t, ∑ t', Complex.normSq (K t t')) * ((∑ t, Complex.normSq (α t)) *
        ∑ t', Complex.normSq (β t')) := by
  classical
  have h1 : ‖∑ t, ∑ t', K t t' * α t * β t'‖ ≤ ∑ t, ∑ t', ‖K t t'‖ * (‖α t‖ * ‖β t'‖) :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => (norm_sum_le _ _).trans
      (le_of_eq (Finset.sum_congr rfl fun t' _ => by rw [norm_mul, norm_mul, mul_assoc])))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (κ × κ))
    (fun i => ‖K i.1 i.2‖) (fun i => ‖α i.1‖ * ‖β i.2‖)
  rw [← Finset.univ_product_univ, Finset.sum_product, Finset.sum_product, Finset.sum_product] at h2
  have h3 : ∑ t, ∑ t', (‖α t‖ * ‖β t'‖) ^ 2 = (∑ t, ‖α t‖ ^ 2) * ∑ t', ‖β t'‖ ^ 2 := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => by ring
  rw [h3] at h2
  simp only [← Complex.sq_norm]
  calc ‖∑ t, ∑ t', K t t' * α t * β t'‖ ^ 2
      ≤ (∑ t, ∑ t', ‖K t t'‖ * (‖α t‖ * ‖β t'‖)) ^ 2 := by gcongr
    _ ≤ _ := h2

end frob

end CliffordOrbit
