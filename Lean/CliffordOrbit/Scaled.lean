-- SPDX-License-Identifier: Apache-2.0
import CliffordOrbit.AllPrimes
namespace CliffordOrbit.Fast
variable {p n : ℕ} [hp : Fact p.Prime]

/-- Input hFw with the row count separated from the analytic calculation. -/
theorem scaled_seed (h : 4900 ≤ p) (hn : 6*n ≤ p+5)
    (rows : Fin n → ZMod p) (valid : ∀ i, rows i ≠ 0 ∧ rows i ≠ -1)
    (c : ZMod p) (hc : c ≠ 0) :
    Real.sqrt (p:ℝ) * ‖paperMap rows (seed c)‖ ≤ 1637/1000 := by
  have hp' : (4900:ℝ) ≤ p := by exact_mod_cast h
  have hn' : 6*(n:ℝ) ≤ p+5 := by exact_mod_cast hn
  have hpos : (0:ℝ) < p := by linarith
  let d : ℝ := 4*((p:ℝ)-1)/(p*(p+2))
  have hd : 0 ≤ d := by
    unfold d
    have : 0 ≤ (p:ℝ) - 1 := by linarith
    positivity
  have hd' : d ≤ 4/p := by
    unfold d
    field_simp
    linarith
  have eq : ‖paperMap rows (seed c)‖ ^ 2 = (n:ℝ)*d^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have f : ∀ i, paperMap rows (seed c) i = d := fun i =>
      residual_seed (by omega) (rows i) c (valid i).1 (valid i).2 hc
    simp only [f, Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have key : (Real.sqrt (p:ℝ)*‖paperMap rows (seed c)‖)^2 ≤ (1637/1000:ℝ)^2 := by
    rw [mul_pow,Real.sq_sqrt hpos.le,eq]
    calc
      _ ≤ (p:ℝ) * (n * (4/(p:ℝ))^2) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hd hd' 2) (Nat.cast_nonneg _)) hpos.le
      _ ≤ _ := by field_simp; linarith
  nlinarith
end CliffordOrbit.Fast
