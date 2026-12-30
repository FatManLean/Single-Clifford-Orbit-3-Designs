import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Sqrt

/-!
# One Clifford orbit passes every line test, for every prime `p ≡ 2 (mod 3)`

This file checks the line-test part of Theorem 1 of `PhaseDesigns.pdf` (Part I) for the
primes `p ≡ 2 (mod 3)`, with `p` a variable: there is a single unit vector `z` with
`R_s(z) = 3/(p+2)` for every `s ∉ {0, -1}`.

`lineTest s z` below is `R_s(z)`, equation (1) of Part I, written out as a finite sum.
The step from "every line test equals `3/(p+2)`" to "the Clifford orbit of `z` is an exact
projective 3-design" is the criterion of Zhu et al. that the paper cites as [1,3]; it is
not formalized here.

The vector is `z(x) = ψ(x³)(1 + u·[x = 0]) / √(p + 2u + u²)`, the real fiducial of the paper
("A real fiducial for the one-coset primes"), with `u` a real root of
`(p+2)(2p² + 12pu + 9pu² + 20u³ + 15u⁴ + 6u⁵ + u⁶) = 3(p + 2u + u²)³`.

Outline:
* `lineTest_eq`: the admissible pairs `(A, B)` are parametrized by `(h, b, a)`,
  `A = h + b w − a v`, `B = h + b w + a v`.
* `term_yfun`: the cubic phases of a pair combine to `ψ(c · (−6V) · a(a−3b)(a+3b))`.
* `sum_c_lineTest`, `sum_c_split`: averaging over the cubic coefficient `c`; since cubing is a
  bijection of `𝔽_p` when `p ≡ 2 (mod 3)`, every `c ≠ 0` gives the same line test.
* `S_value`: the resulting weighted count, by expanding the six zero indicators.
-/

open Finset ComplexConjugate

set_option linter.unusedSectionVars false

namespace CliffordOrbit

variable {p : ℕ} [hp : Fact p.Prime]

instance instNeZeroOfFact : NeZero p := ⟨hp.out.ne_zero⟩

/-- The direction `v_s = (1, s, -1 - s)` of a line test. -/
def vdir (s : ZMod p) : Fin 3 → ZMod p := ![1, s, -1 - s]

open Classical in
/-- The line test `R_s(z)` of `PhaseDesigns.pdf`, Part I, equation (1): the sum over pairs
`A, B ∈ 𝔽_p³` with `B − A` a multiple of `v_s` and `v_s · (A + B) = 0` of
`z_{A₁} z_{A₂} z_{A₃} conj(z_{B₁} z_{B₂} z_{B₃})`. -/
noncomputable def lineTest (s : ZMod p) (z : ZMod p → ℂ) : ℂ :=
  ∑ A : Fin 3 → ZMod p, ∑ B : Fin 3 → ZMod p,
    if (∃ t : ZMod p, ∀ j, B j - A j = t * vdir s j) ∧ ∑ j, vdir s j * (A j + B j) = 0 then
      (∏ j, z (A j)) * conj (∏ j, z (B j))
    else 0

/-! ### Small facts in `ZMod p` -/

lemma natCast_ne_zero_of_lt {n : ℕ} (hn0 : 0 < n) (hn : n < p) : (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have := Nat.le_of_dvd hn0 h
  omega

lemma two_ne (h5 : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  have := natCast_ne_zero_of_lt (p := p) (n := 2) (by norm_num) (by omega)
  exact_mod_cast this

lemma three_ne (h5 : 5 ≤ p) : (3 : ZMod p) ≠ 0 := by
  have := natCast_ne_zero_of_lt (p := p) (n := 3) (by norm_num) (by omega)
  exact_mod_cast this

lemma six_ne (h5 : 5 ≤ p) : (6 : ZMod p) ≠ 0 := by
  rw [show (6 : ZMod p) = 2 * 3 by norm_num]
  exact mul_ne_zero (two_ne h5) (three_ne h5)

/-- For `p ≡ 2 (mod 3)` there is no element of order three, so `s² + s + 1 ≠ 0`. -/
lemma quad_ne_zero (h5 : 5 ≤ p) (h2 : p % 3 = 2) (s : ZMod p) : s ^ 2 + s + 1 ≠ 0 := by
  intro hs
  have hs3 : s ^ 3 = 1 := by linear_combination (s - 1) * hs
  have hs0 : s ≠ 0 := by
    rintro rfl
    norm_num at hs
  have hferm := ZMod.pow_card_sub_one_eq_one hs0
  obtain ⟨m, hm⟩ : ∃ m, p - 1 = 3 * m + 1 := ⟨p / 3, by omega⟩
  rw [hm, pow_succ, pow_mul, hs3, one_pow, one_mul] at hferm
  apply three_ne h5
  linear_combination hs - (s + 2) * hferm

/-- For `p ≡ 2 (mod 3)`, cubing is injective on `𝔽_p`. -/
lemma cube_injective (h5 : 5 ≤ p) (h2 : p % 3 = 2) :
    Function.Injective (fun x : ZMod p => x ^ 3) := by
  intro x y hxy
  simp only at hxy
  by_cases hy : y = 0
  · subst hy
    simpa using hxy
  · have ht : (x / y) ^ 3 = 1 := by rw [div_pow, hxy, div_self (pow_ne_zero 3 hy)]
    have ht0 : x / y ≠ 0 := by
      intro h
      rw [h] at ht
      norm_num at ht
    have hferm := ZMod.pow_card_sub_one_eq_one ht0
    obtain ⟨m, hm⟩ : ∃ m, p - 1 = 3 * m + 1 := ⟨p / 3, by omega⟩
    rw [hm, pow_succ, pow_mul, ht, one_pow, one_mul] at hferm
    exact (div_eq_one_iff_eq hy).mp hferm

lemma ne_of_eq_ne' {x y : ZMod p} (h : x = y) (hy : y ≠ 0) : x ≠ 0 := h ▸ hy

/-! ### The additive character -/

/-- `ζ = exp(2πi/p)`. -/
noncomputable def zeta (p : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)

lemma zeta_prim : IsPrimitiveRoot (zeta p) p := by
  unfold zeta
  exact Complex.isPrimitiveRoot_exp p hp.out.ne_zero

lemma zeta_pow : zeta p ^ p = 1 := zeta_prim.pow_eq_one

lemma zeta_ne_one : zeta p ≠ 1 := zeta_prim.ne_one hp.out.one_lt

/-- The additive character `ψ(x) = ζ^x` of `𝔽_p`. -/
noncomputable def psi (x : ZMod p) : ℂ := zeta p ^ x.val

lemma zeta_pow_mod (k : ℕ) : zeta p ^ (k % p) = zeta p ^ k := by
  conv_rhs => rw [← Nat.mod_add_div k p, pow_add, pow_mul, zeta_pow, one_pow, mul_one]

lemma psi_add (x y : ZMod p) : psi (x + y) = psi x * psi y := by
  unfold psi
  rw [ZMod.val_add, zeta_pow_mod, pow_add]

lemma psi_zero : psi (0 : ZMod p) = 1 := by
  simp [psi]

lemma psi_one : psi (1 : ZMod p) = zeta p := by
  unfold psi
  rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp.out.one_lt, pow_one]

lemma psi_mul_neg (x : ZMod p) : psi x * psi (-x) = 1 := by
  rw [← psi_add, add_neg_cancel, psi_zero]

lemma normSq_zeta : Complex.normSq (zeta p) = 1 := by
  have h : Complex.normSq (zeta p) ^ p = 1 := by rw [← map_pow, zeta_pow, map_one]
  exact (pow_eq_one_iff_of_nonneg (Complex.normSq_nonneg _) hp.out.ne_zero).mp h

lemma normSq_psi (x : ZMod p) : Complex.normSq (psi x) = 1 := by
  unfold psi
  rw [map_pow, normSq_zeta, one_pow]

lemma conj_psi (x : ZMod p) : conj (psi x) = psi (-x) := by
  have h1 : psi x * conj (psi x) = 1 := by
    rw [Complex.mul_conj, normSq_psi, Complex.ofReal_one]
  have h2 := psi_mul_neg x
  have hne : psi x ≠ 0 := left_ne_zero_of_mul_eq_one h2
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

/-- Orthogonality: `∑_c ψ(c d) = p·[d = 0]`. -/
lemma sum_psi_mul (d : ZMod p) :
    ∑ c : ZMod p, psi (c * d) = if d = 0 then (p : ℂ) else 0 := by
  split_ifs with hd
  · subst hd
    simp [psi_zero, ZMod.card]
  · have hS : ∑ c : ZMod p, psi (c * d) = ∑ c : ZMod p, psi c :=
      Fintype.sum_equiv (Equiv.mulRight₀ d hd) _ _ (fun c => rfl)
    have hshift : ∑ c : ZMod p, psi (c + 1) = ∑ c : ZMod p, psi c :=
      Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun c => rfl)
    simp only [psi_add, psi_one, ← Finset.sum_mul] at hshift
    have h0 : (∑ c : ZMod p, psi c) * (zeta p - 1) = 0 := by
      rw [mul_sub, mul_one, hshift, sub_self]
    rw [hS]
    exact (mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr zeta_ne_one)

/-! ### Coordinates on the admissible pairs -/

section geometry

variable (s : ZMod p)

/-- `w = (v₂ − v₃, v₃ − v₁, v₁ − v₂)` for `v = v_s`. -/
def wdir : Fin 3 → ZMod p := ![2 * s + 1, -s - 2, 1 - s]

/-- `A = h·(1,1,1) + b w − a v`. -/
def Aof (h b a : ZMod p) : Fin 3 → ZMod p := fun j => h + b * wdir s j - a * vdir s j

/-- `B = h·(1,1,1) + b w + a v`. -/
def Bof (h b a : ZMod p) : Fin 3 → ZMod p := fun j => h + b * wdir s j + a * vdir s j

lemma cond_iff (h2 : (2 : ZMod p) ≠ 0) (hQ : s ^ 2 + s + 1 ≠ 0) (h b a : ZMod p)
    (B : Fin 3 → ZMod p) :
    ((∃ t : ZMod p, ∀ j, B j - Aof s h b a j = t * vdir s j) ∧
        ∑ j, vdir s j * (Aof s h b a j + B j) = 0) ↔ B = Bof s h b a := by
  constructor
  · rintro ⟨⟨t, ht⟩, hsum⟩
    have e0 := ht 0
    have e1 := ht 1
    have e2 := ht 2
    simp only [Fin.sum_univ_three] at hsum
    simp only [Aof, vdir, wdir, Matrix.cons_val] at e0 e1 e2 hsum
    have htt : (t - 2 * a) * (2 * (s ^ 2 + s + 1)) = 0 := by
      linear_combination hsum - e0 - s * e1 - (-1 - s) * e2
    have ht2 : t = 2 * a := by
      have := (mul_eq_zero.mp htt).resolve_right (mul_ne_zero h2 hQ)
      linear_combination this
    funext j
    fin_cases j
    · simp only [Bof, vdir, wdir, Matrix.cons_val, Fin.zero_eta, Fin.isValue]
      linear_combination e0 + ht2
    · simp only [Bof, vdir, wdir, Matrix.cons_val, Fin.mk_one, Fin.isValue]
      linear_combination e1 + s * ht2
    · simp only [Bof, vdir, wdir, Matrix.cons_val, Fin.reduceFinMk, Fin.isValue]
      linear_combination e2 + (-1 - s) * ht2
  · rintro rfl
    refine ⟨⟨2 * a, fun j => ?_⟩, ?_⟩
    · simp only [Aof, Bof]
      ring
    · simp only [Fin.sum_univ_three, Aof, Bof, vdir, wdir, Matrix.cons_val]
      ring

/-- The coordinates `(h, b, a) ↦ A` are injective, hence a bijection of `𝔽_p³`. -/
lemma Aof_injective (h2 : (2 : ZMod p) ≠ 0) (h3 : (3 : ZMod p) ≠ 0) (h6 : (6 : ZMod p) ≠ 0)
    (hQ : s ^ 2 + s + 1 ≠ 0) :
    Function.Injective (fun x : ZMod p × ZMod p × ZMod p => Aof s x.1 x.2.1 x.2.2) := by
  rintro ⟨h, b, a⟩ ⟨h', b', a'⟩ hE
  have e0 := congrFun hE 0
  have e1 := congrFun hE 1
  have e2 := congrFun hE 2
  simp only [Aof, vdir, wdir, Matrix.cons_val] at e0 e1 e2
  have dh : 3 * (h - h') = 0 := by linear_combination e0 + e1 + e2
  have db : 6 * (s ^ 2 + s + 1) * (b - b') = 0 := by
    linear_combination (2 * s + 1) * e0 + (-s - 2) * e1 + (1 - s) * e2
  have da : 2 * (s ^ 2 + s + 1) * (a - a') = 0 := by
    linear_combination -(e0 + s * e1 + (-1 - s) * e2)
  have eh := sub_eq_zero.mp ((mul_eq_zero.mp dh).resolve_left h3)
  have eb := sub_eq_zero.mp ((mul_eq_zero.mp db).resolve_left (mul_ne_zero h6 hQ))
  have ea := sub_eq_zero.mp ((mul_eq_zero.mp da).resolve_left (mul_ne_zero h2 hQ))
  rw [eh, eb, ea]

lemma lineTest_eq (h2 : (2 : ZMod p) ≠ 0) (h3 : (3 : ZMod p) ≠ 0) (h6 : (6 : ZMod p) ≠ 0)
    (hQ : s ^ 2 + s + 1 ≠ 0) (z : ZMod p → ℂ) :
    lineTest s z = ∑ h : ZMod p, ∑ b : ZMod p, ∑ a : ZMod p,
      (∏ j, z (Aof s h b a j)) * conj (∏ j, z (Bof s h b a j)) := by
  have hbij : Function.Bijective (fun x : ZMod p × ZMod p × ZMod p => Aof s x.1 x.2.1 x.2.2) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨Aof_injective s h2 h3 h6 hQ, by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      ring⟩
  unfold lineTest
  rw [← Fintype.sum_bijective _ hbij _ _ (fun x => rfl)]
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun h _ => sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_eq_single (Bof s h b a)]
  · rw [if_pos ((cond_iff s h2 hQ h b a _).mpr rfl)]
  · intro B hB
    rw [if_neg (fun hc => hB ((cond_iff s h2 hQ h b a B).mp hc))]

lemma sum3_mul (r : ZMod p) (hr : r ≠ 0) (F : ZMod p → ZMod p → ZMod p → ℂ) :
    ∑ h, ∑ b, ∑ a, F (r * h) (r * b) (r * a) = ∑ h, ∑ b, ∑ a, F h b a := by
  have e : ∀ f : ZMod p → ℂ, ∑ x, f (r * x) = ∑ x, f x := fun f =>
    Fintype.sum_equiv (Equiv.mulLeft₀ r hr) _ _ (fun x => rfl)
  calc ∑ h, ∑ b, ∑ a, F (r * h) (r * b) (r * a)
      = ∑ h, ∑ b, ∑ a, F (r * h) (r * b) a :=
        sum_congr rfl fun h _ => sum_congr rfl fun b _ => e (fun a => F (r * h) (r * b) a)
    _ = ∑ h, ∑ b, ∑ a, F (r * h) b a :=
        sum_congr rfl fun h _ => e (fun b => ∑ a, F (r * h) b a)
    _ = ∑ h, ∑ b, ∑ a, F h b a := e (fun h => ∑ b, ∑ a, F h b a)

/-- Line tests are invariant under the Clifford dilation `x ↦ r x`. -/
lemma lineTest_comp_mul (h2 : (2 : ZMod p) ≠ 0) (h3 : (3 : ZMod p) ≠ 0)
    (h6 : (6 : ZMod p) ≠ 0) (hQ : s ^ 2 + s + 1 ≠ 0) (z : ZMod p → ℂ) (r : ZMod p) (hr : r ≠ 0) :
    lineTest s (fun x => z (r * x)) = lineTest s z := by
  rw [lineTest_eq s h2 h3 h6 hQ, lineTest_eq s h2 h3 h6 hQ]
  refine Eq.trans ?_
    (sum3_mul r hr (fun h b a => (∏ j, z (Aof s h b a j)) * conj (∏ j, z (Bof s h b a j))))
  have hA : ∀ h b a j, r * Aof s h b a j = Aof s (r * h) (r * b) (r * a) j := by
    intro h b a j
    simp only [Aof]
    ring
  have hB : ∀ h b a j, r * Bof s h b a j = Bof s (r * h) (r * b) (r * a) j := by
    intro h b a j
    simp only [Bof]
    ring
  simp only [hA, hB]

end geometry

/-! ### The cubic-phase vectors -/

/-- The amplitude `1 + u·[x = 0]`. -/
noncomputable def wt (u : ℝ) (x : ZMod p) : ℂ := if x = 0 then 1 + (u : ℂ) else 1

/-- `y_c(x) = ψ(c x³) (1 + u·[x = 0])`. -/
noncomputable def yfun (u : ℝ) (c x : ZMod p) : ℂ := psi (c * x ^ 3) * wt u x

lemma conj_wt (u : ℝ) (x : ZMod p) : conj (wt u x) = wt u x := by
  unfold wt
  split_ifs <;> simp

/-- The product of the amplitudes over a pair. -/
noncomputable def W (s : ZMod p) (u : ℝ) (h b a : ZMod p) : ℂ :=
  (∏ j, wt u (Aof s h b a j)) * ∏ j, wt u (Bof s h b a j)

lemma term_yfun (s : ZMod p) (u : ℝ) (c h b a : ZMod p) :
    (∏ j, yfun u c (Aof s h b a j)) * conj (∏ j, yfun u c (Bof s h b a j)) =
      psi (c * (-(6 * (s * (-1 - s))) * (a * (a - 3 * b) * (a + 3 * b)))) * W s u h b a := by
  have key : psi (c * (-(6 * (s * (-1 - s))) * (a * (a - 3 * b) * (a + 3 * b)))) =
      psi (c * Aof s h b a 0 ^ 3) * psi (c * Aof s h b a 1 ^ 3) * psi (c * Aof s h b a 2 ^ 3) *
        psi (-(c * Bof s h b a 0 ^ 3)) * psi (-(c * Bof s h b a 1 ^ 3)) *
        psi (-(c * Bof s h b a 2 ^ 3)) := by
    simp only [← psi_add]
    congr 1
    simp only [Aof, Bof, vdir, wdir, Matrix.cons_val]
    ring
  simp only [W, Fin.prod_univ_three, yfun, map_mul, conj_psi, conj_wt, key]
  ring

section average

variable (s : ZMod p)

lemma sum_c_lineTest (h2 : (2 : ZMod p) ≠ 0) (h3 : (3 : ZMod p) ≠ 0) (h6 : (6 : ZMod p) ≠ 0)
    (hQ : s ^ 2 + s + 1 ≠ 0) (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) (u : ℝ) :
    ∑ c, lineTest s (yfun u c) =
      ∑ h, ∑ b, ∑ a, (if a * (a - 3 * b) * (a + 3 * b) = 0 then (p : ℂ) else 0) *
        W s u h b a := by
  simp only [lineTest_eq s h2 h3 h6 hQ, term_yfun]
  conv_lhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun h _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun b _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_mul, sum_psi_mul]
  have hK : -(6 * (s * (-1 - s))) ≠ 0 := by
    have : (-1 - s) ≠ 0 := by
      intro h
      apply hs1
      linear_combination -h
    exact neg_ne_zero.mpr (mul_ne_zero h6 (mul_ne_zero hs0 this))
  by_cases hD : a * (a - 3 * b) * (a + 3 * b) = 0
  · rw [if_pos (by rw [hD, mul_zero]), if_pos hD]
  · rw [if_neg (mul_ne_zero hK hD), if_neg hD]

lemma yfun_cube (u : ℝ) (r : ZMod p) (hr : r ≠ 0) :
    yfun u (r ^ 3) = fun x => yfun u 1 (r * x) := by
  funext x
  simp only [yfun, wt, one_mul, mul_pow, mul_eq_zero, hr, false_or]

lemma lineTest_yfun_zero (h2 : (2 : ZMod p) ≠ 0) (h3 : (3 : ZMod p) ≠ 0)
    (h6 : (6 : ZMod p) ≠ 0) (hQ : s ^ 2 + s + 1 ≠ 0) (u : ℝ) :
    lineTest s (yfun u 0) = ∑ h, ∑ b, ∑ a, W s u h b a := by
  simp only [lineTest_eq s h2 h3 h6 hQ, term_yfun, zero_mul, psi_zero, one_mul]

lemma sum_c_split (h5 : 5 ≤ p) (h2mod : p % 3 = 2) (h2 : (2 : ZMod p) ≠ 0)
    (h3 : (3 : ZMod p) ≠ 0) (h6 : (6 : ZMod p) ≠ 0) (hQ : s ^ 2 + s + 1 ≠ 0) (u : ℝ) :
    ∑ c, lineTest s (yfun u c) =
      lineTest s (yfun u 0) + ((p : ℂ) - 1) * lineTest s (yfun u 1) := by
  classical
  have hbij : Function.Bijective (fun x : ZMod p => x ^ 3) :=
    Finite.injective_iff_bijective.mp (cube_injective h5 h2mod)
  rw [← Fintype.sum_bijective _ hbij (fun r => lineTest s (yfun u (r ^ 3)))
    (fun c => lineTest s (yfun u c)) (fun r => rfl)]
  rw [Fintype.sum_eq_add_sum_compl 0]
  rw [show (0 : ZMod p) ^ 3 = 0 by ring]
  congr 1
  have hconst : ∀ r ∈ ({0}ᶜ : Finset (ZMod p)),
      lineTest s (yfun u (r ^ 3)) = lineTest s (yfun u 1) := by
    intro r hr
    have hr0 : r ≠ 0 := by simpa using hr
    rw [yfun_cube u r hr0]
    exact lineTest_comp_mul s h2 h3 h6 hQ _ r hr0
  rw [Finset.sum_congr rfl hconst]
  rw [Finset.sum_const, Finset.card_compl, Finset.card_singleton, ZMod.card, nsmul_eq_mul,
    Nat.cast_sub (by omega), Nat.cast_one]

lemma key_identity (h5 : 5 ≤ p) (h2mod : p % 3 = 2) (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0)
    (u : ℝ) :
    ((p : ℂ) - 1) * lineTest s (yfun u 1) =
      ∑ h, ∑ b, ∑ a, ((if a * (a - 3 * b) * (a + 3 * b) = 0 then (p : ℂ) else 0) - 1) *
        W s u h b a := by
  have h2 := two_ne h5
  have h3 := three_ne h5
  have h6 := six_ne h5
  have hQ := quad_ne_zero h5 h2mod s
  have e1 := sum_c_lineTest s h2 h3 h6 hQ hs0 hs1 u
  rw [sum_c_split s h5 h2mod h2 h3 h6 hQ u, lineTest_yfun_zero s h2 h3 h6 hQ u] at e1
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib]
  linear_combination e1

end average

/-! ### The count -/

section counting

variable (s : ZMod p)

/-- `D(b, a) = a (a − 3b) (a + 3b)`. -/
def Dpoly (b a : ZMod p) : ZMod p := a * (a - 3 * b) * (a + 3 * b)

/-- The weight `p·[D = 0] − 1` left after averaging the cubic phase. -/
noncomputable def Fw (b a : ZMod p) : ℂ := (if Dpoly b a = 0 then (p : ℂ) else 0) - 1

/-- The coefficient of `a` in the six values of `h` where a coordinate of `A` or `B` vanishes. -/
def cA : Fin 6 → ZMod p := ![1, s, -1 - s, -1, -s, 1 + s]

/-- The coefficient of `b` in the same six values. -/
def cB : Fin 6 → ZMod p := ![-(2 * s + 1), s + 2, -(1 - s), -(2 * s + 1), s + 2, -(1 - s)]

/-- `A_k = 0 ↔ h = ell 0..2`, `B_k = 0 ↔ h = ell 3..5`. -/
def ell (k : Fin 6) (b a : ZMod p) : ZMod p := cA s k * a + cB s k * b

lemma wt_eq (u : ℝ) (x : ZMod p) : wt u x = 1 + (u : ℂ) * (if x = 0 then 1 else 0) := by
  unfold wt
  split_ifs <;> ring

lemma W_eq (u : ℝ) (h b a : ZMod p) :
    W s u h b a = ∏ k : Fin 6, (1 + (u : ℂ) * (if h = ell s k b a then 1 else 0)) := by
  have i0 : Aof s h b a 0 = 0 ↔ h = ell s 0 b a := by
    simp only [Aof, ell, vdir, wdir, cA, cB, Matrix.cons_val]
    constructor <;> intro H <;> linear_combination H
  have i1 : Aof s h b a 1 = 0 ↔ h = ell s 1 b a := by
    simp only [Aof, ell, vdir, wdir, cA, cB, Matrix.cons_val]
    constructor <;> intro H <;> linear_combination H
  have i2 : Aof s h b a 2 = 0 ↔ h = ell s 2 b a := by
    simp only [Aof, ell, vdir, wdir, cA, cB, Matrix.cons_val]
    constructor <;> intro H <;> linear_combination H
  have i3 : Bof s h b a 0 = 0 ↔ h = ell s 3 b a := by
    simp only [Bof, ell, vdir, wdir, cA, cB, Matrix.cons_val]
    constructor <;> intro H <;> linear_combination H
  have i4 : Bof s h b a 1 = 0 ↔ h = ell s 4 b a := by
    simp only [Bof, ell, vdir, wdir, cA, cB, Matrix.cons_val]
    constructor <;> intro H <;> linear_combination H
  have i5 : Bof s h b a 2 = 0 ↔ h = ell s 5 b a := by
    simp only [Bof, ell, vdir, wdir, cA, cB, Matrix.cons_val]
    constructor <;> intro H <;> linear_combination H
  simp only [W, Fin.prod_univ_three, Fin.prod_univ_six, wt_eq, i0, i1, i2, i3, i4, i5]
  ring

lemma expand_prod (u : ℂ) (χ : Fin 6 → ℂ) :
    ∏ k, (1 + u * χ k) = ∑ J ∈ (univ : Finset (Fin 6)).powerset, u ^ J.card * ∏ k ∈ J, χ k := by
  have := Finset.prod_add (fun k => u * χ k) (fun _ => (1 : ℂ)) (univ : Finset (Fin 6))
  simp only [prod_const_one, mul_one] at this
  rw [show (∏ k, (1 + u * χ k)) = ∏ k, (u * χ k + 1) by simp only [add_comm], this]
  refine sum_congr rfl fun J _ => ?_
  rw [prod_mul_distrib, prod_const]

/-- All `ell k` agree on `J`. -/
def const (J : Finset (Fin 6)) (b a : ZMod p) : Prop :=
  ∀ i ∈ J, ∀ j ∈ J, ell s i b a = ell s j b a

open Classical in
lemma sum_h_prod (J : Finset (Fin 6)) (hJ : J.Nonempty) (b a : ZMod p) :
    ∑ h : ZMod p, ∏ k ∈ J, (if h = ell s k b a then (1 : ℂ) else 0) =
      if const s J b a then 1 else 0 := by
  obtain ⟨j0, hj0⟩ := hJ
  simp only [Finset.prod_boole]
  split_ifs with hc
  · rw [Fintype.sum_eq_single (ell s j0 b a)]
    · rw [if_pos]
      intro k hk
      exact hc j0 hj0 k hk
    · intro h hh
      rw [if_neg]
      intro hall
      exact hh (hall j0 hj0)
  · apply Finset.sum_eq_zero
    intro h _
    rw [if_neg]
    intro hall
    apply hc
    intro i hi j hj
    rw [← hall i hi, ← hall j hj]

/-- The contribution of one subset `J` of the six zero indicators. -/
noncomputable def cval (J : Finset (Fin 6)) : ℂ :=
  ∑ b : ZMod p, ∑ a : ZMod p,
    Fw b a * ∑ h : ZMod p, ∏ k ∈ J, (if h = ell s k b a then (1 : ℂ) else 0)

lemma sum3_swap {α β γ : Type*} (S : Finset α) (T : Finset β) (R : Finset γ)
    (f : α → β → γ → ℂ) :
    ∑ x ∈ S, ∑ y ∈ T, ∑ z ∈ R, f x y z = ∑ y ∈ T, ∑ z ∈ R, ∑ x ∈ S, f x y z := by
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_comm

lemma S_eq (u : ℝ) :
    ∑ h : ZMod p, ∑ b : ZMod p, ∑ a : ZMod p, Fw b a * W s u h b a =
      ∑ J ∈ (univ : Finset (Fin 6)).powerset, (u : ℂ) ^ J.card * cval s J := by
  calc ∑ h : ZMod p, ∑ b : ZMod p, ∑ a : ZMod p, Fw b a * W s u h b a
      = ∑ b : ZMod p, ∑ a : ZMod p, ∑ h : ZMod p, Fw b a * W s u h b a := sum3_swap _ _ _ _
    _ = ∑ b : ZMod p, ∑ a : ZMod p, ∑ J ∈ (univ : Finset (Fin 6)).powerset,
          (u : ℂ) ^ J.card *
            (Fw b a * ∑ h : ZMod p, ∏ k ∈ J, (if h = ell s k b a then (1 : ℂ) else 0)) := by
        refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
        rw [← Finset.mul_sum]
        simp only [W_eq, expand_prod]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine sum_congr rfl fun J _ => ?_
        rw [← Finset.mul_sum]
        ring
    _ = ∑ J ∈ (univ : Finset (Fin 6)).powerset, ∑ b : ZMod p, ∑ a : ZMod p,
          (u : ℂ) ^ J.card *
            (Fw b a * ∑ h : ZMod p, ∏ k ∈ J, (if h = ell s k b a then (1 : ℂ) else 0)) :=
        (sum3_swap _ _ _ _).symm
    _ = _ := by
        unfold cval
        simp only [Finset.mul_sum]

end counting

/-! ### Evaluating the contributions -/

section values

variable (s : ZMod p)

lemma Dpoly_split (h3 : (3 : ZMod p) ≠ 0) (h6 : (6 : ZMod p) ≠ 0) (b : ZMod p) (hb : b ≠ 0)
    (a : ZMod p) :
    (if Dpoly b a = 0 then (p : ℂ) else 0) =
      (if a = 0 then (p : ℂ) else 0) + (if a = 3 * b then (p : ℂ) else 0) +
        (if a = -(3 * b) then (p : ℂ) else 0) := by
  have h3b : 3 * b ≠ 0 := mul_ne_zero h3 hb
  have hn3b : -(3 * b) ≠ 0 := neg_ne_zero.mpr h3b
  have h6b : 3 * b ≠ -(3 * b) := by
    intro h
    apply mul_ne_zero h6 hb
    linear_combination h
  by_cases ha0 : a = 0
  · subst ha0
    rw [if_pos (by simp [Dpoly]), if_pos rfl, if_neg (Ne.symm h3b), if_neg (Ne.symm hn3b)]
    ring
  · by_cases ha1 : a = 3 * b
    · subst ha1
      rw [if_pos (by simp [Dpoly]), if_neg h3b, if_pos rfl, if_neg h6b]
      ring
    · by_cases ha2 : a = -(3 * b)
      · subst ha2
        rw [if_pos (by simp only [Dpoly]; ring), if_neg hn3b, if_neg (Ne.symm h6b), if_pos rfl]
        ring
      · have hD : Dpoly b a ≠ 0 := by
          simp only [Dpoly]
          exact mul_ne_zero (mul_ne_zero ha0 (sub_ne_zero.mpr ha1))
            (fun h => ha2 (by linear_combination h))
        rw [if_neg hD, if_neg ha0, if_neg ha1, if_neg ha2]
        ring

lemma sum_a_ite_D (h3 : (3 : ZMod p) ≠ 0) (h6 : (6 : ZMod p) ≠ 0) (b : ZMod p) :
    ∑ a : ZMod p, (if Dpoly b a = 0 then (p : ℂ) else 0) = if b = 0 then (p : ℂ) else 3 * p := by
  split_ifs with hb
  · subst hb
    have hc : ∀ a : ZMod p,
        (if Dpoly 0 a = 0 then (p : ℂ) else 0) = if a = 0 then (p : ℂ) else 0 := by
      intro a
      refine if_congr ?_ rfl rfl
      simp [Dpoly]
    simp only [hc, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  · rw [Finset.sum_congr rfl (fun a _ => Dpoly_split h3 h6 b hb a)]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring

lemma sum_a_Fw (h3 : (3 : ZMod p) ≠ 0) (h6 : (6 : ZMod p) ≠ 0) (b : ZMod p) :
    ∑ a : ZMod p, Fw b a = if b = 0 then 0 else 2 * (p : ℂ) := by
  simp only [Fw, Finset.sum_sub_distrib, sum_a_ite_D h3 h6 b, Finset.sum_const,
    Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  split_ifs <;> ring

lemma sum_Fw_all (h3 : (3 : ZMod p) ≠ 0) (h6 : (6 : ZMod p) ≠ 0) :
    ∑ b : ZMod p, ∑ a : ZMod p, Fw b a = 2 * (p : ℂ) * (p - 1) := by
  simp only [sum_a_Fw h3 h6]
  have hc : ∀ b : ZMod p,
      (if b = 0 then (0 : ℂ) else 2 * p) = 2 * p - (if b = 0 then 2 * (p : ℂ) else 0) := by
    intro b
    split_ifs <;> ring
  simp only [hc, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

lemma line_sum (β α : ZMod p) (hβ : β ≠ 0) :
    ∑ b : ZMod p, ∑ a : ZMod p, Fw b a * (if β * b + α * a = 0 then (1 : ℂ) else 0) =
      if β ^ 2 = 9 * α ^ 2 then (p : ℂ) * (p - 1) else 0 := by
  rw [Finset.sum_comm]
  have hrow : ∀ a : ZMod p,
      ∑ b : ZMod p, Fw b a * (if β * b + α * a = 0 then (1 : ℂ) else 0) =
        Fw (-(α * a) / β) a := by
    intro a
    rw [Fintype.sum_eq_single (-(α * a) / β)]
    · rw [if_pos (by field_simp; ring), mul_one]
    · intro b hb
      have hne : ¬(β * b + α * a = 0) := by
        intro hl
        apply hb
        field_simp
        linear_combination hl
      rw [if_neg hne, mul_zero]
  simp only [hrow]
  have hD : ∀ a : ZMod p, Dpoly (-(α * a) / β) a * β ^ 2 = a ^ 3 * (β ^ 2 - 9 * α ^ 2) := by
    intro a
    simp only [Dpoly]
    field_simp
    ring
  split_ifs with hc
  · have hF : ∀ a : ZMod p, Fw (-(α * a) / β) a = (p : ℂ) - 1 := by
      intro a
      unfold Fw
      rw [if_pos]
      have h : Dpoly (-(α * a) / β) a * β ^ 2 = 0 := by rw [hD a, hc, sub_self, mul_zero]
      exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero 2 hβ)
    simp only [hF, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  · have hF : ∀ a : ZMod p, Fw (-(α * a) / β) a = (if a = 0 then (p : ℂ) else 0) - 1 := by
      intro a
      unfold Fw
      congr 1
      refine if_congr ?_ rfl rfl
      constructor
      · intro h0
        have h := hD a
        rw [h0, zero_mul] at h
        have h' := (mul_eq_zero.mp h.symm).resolve_right (sub_ne_zero.mpr hc)
        exact (pow_eq_zero_iff (by norm_num)).mp h'
      · rintro rfl
        simp [Dpoly]
    simp only [hF, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one, sub_self]

lemma line_sum_zero (α : ZMod p) (hα : α ≠ 0) :
    ∑ b : ZMod p, ∑ a : ZMod p,
      Fw b a * (if (0 : ZMod p) * b + α * a = 0 then (1 : ℂ) else 0) = (p : ℂ) * (p - 1) := by
  have hrow : ∀ b : ZMod p,
      ∑ a : ZMod p, Fw b a * (if (0 : ZMod p) * b + α * a = 0 then (1 : ℂ) else 0) =
        (p : ℂ) - 1 := by
    intro b
    rw [Fintype.sum_eq_single 0]
    · rw [if_pos (by ring), mul_one]
      simp [Fw, Dpoly]
    · intro a ha
      rw [if_neg (by rw [zero_mul, zero_add]; exact mul_ne_zero hα ha), mul_zero]
  simp only [hrow, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]

lemma pair_value (β α : ZMod p) (hβα : β ≠ 0 ∨ α ≠ 0) :
    ∑ b : ZMod p, ∑ a : ZMod p, Fw b a * (if β * b + α * a = 0 then (1 : ℂ) else 0) =
      if β = 0 ∨ β ^ 2 = 9 * α ^ 2 then (p : ℂ) * (p - 1) else 0 := by
  by_cases hβ : β = 0
  · subst hβ
    rw [if_pos (Or.inl rfl)]
    exact line_sum_zero α (hβα.resolve_left (not_not.mpr rfl))
  · rw [line_sum β α hβ]
    by_cases hc : β ^ 2 = 9 * α ^ 2
    · rw [if_pos hc, if_pos (Or.inr hc)]
    · rw [if_neg hc, if_neg (not_or.mpr ⟨hβ, hc⟩)]

open Classical in
lemma cval_nonempty (J : Finset (Fin 6)) (hJ : J.Nonempty) :
    cval s J = ∑ b : ZMod p, ∑ a : ZMod p, Fw b a * (if const s J b a then (1 : ℂ) else 0) := by
  unfold cval
  simp only [sum_h_prod s J hJ]

lemma cval_empty (h3 : (3 : ZMod p) ≠ 0) (h6 : (6 : ZMod p) ≠ 0) :
    cval s ∅ = (p : ℂ) * (2 * p * (p - 1)) := by
  unfold cval
  simp only [Finset.prod_empty, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    mul_one]
  rw [← sum_Fw_all h3 h6, Finset.mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  ring

open Classical in
lemma cval_single (h3 : (3 : ZMod p) ≠ 0) (h6 : (6 : ZMod p) ≠ 0) (k : Fin 6) :
    cval s {k} = 2 * (p : ℂ) * (p - 1) := by
  rw [cval_nonempty s {k} (Finset.singleton_nonempty k)]
  have hc : ∀ b a : ZMod p, const s {k} b a := by
    intro b a i hi j hj
    rw [Finset.mem_singleton] at hi hj
    rw [hi, hj]
  simp only [hc, ↓reduceIte, mul_one]
  exact sum_Fw_all h3 h6

open Classical in
lemma cval_pair (i j : Fin 6) (hβα : cB s i - cB s j ≠ 0 ∨ cA s i - cA s j ≠ 0) :
    cval s {i, j} =
      if cB s i - cB s j = 0 ∨ (cB s i - cB s j) ^ 2 = 9 * (cA s i - cA s j) ^ 2
      then (p : ℂ) * (p - 1) else 0 := by
  rw [cval_nonempty s {i, j} (Finset.insert_nonempty i {j}), ← pair_value _ _ hβα]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  congr 1
  refine if_congr ?_ rfl rfl
  have key : ell s i b a = ell s j b a ↔
      (cB s i - cB s j) * b + (cA s i - cA s j) * a = 0 := by
    unfold ell
    constructor <;> intro H <;> linear_combination H
  rw [← key]
  constructor
  · intro hc
    exact hc i (by simp) j (by simp)
  · intro he x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · exact he
    · exact he.symm
    · rfl

lemma solve2 {β1 α1 β2 α2 b a : ZMod p} (e1 : β1 * b + α1 * a = 0) (e2 : β2 * b + α2 * a = 0)
    (hdet : β1 * α2 - β2 * α1 ≠ 0) : b = 0 ∧ a = 0 := by
  constructor
  · have h : (β1 * α2 - β2 * α1) * b = 0 := by linear_combination α2 * e1 - α1 * e2
    exact (mul_eq_zero.mp h).resolve_left hdet
  · have h : (β1 * α2 - β2 * α1) * a = 0 := by linear_combination β1 * e2 - β2 * e1
    exact (mul_eq_zero.mp h).resolve_left hdet

set_option maxHeartbeats 4000000 in
lemma det_ne (h6 : (6 : ZMod p) ≠ 0) (hQ : s ^ 2 + s + 1 ≠ 0) (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0)
    (x y z : Fin 6) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (cB s x - cB s y) * (cA s x - cA s z) - (cB s x - cB s z) * (cA s x - cA s y) ≠ 0 := by
  have n1 : 6 * s ≠ 0 := mul_ne_zero h6 hs0
  have n2 : -(6 * s) ≠ 0 := neg_ne_zero.mpr n1
  have n3 : 6 * (s + 1) ≠ 0 := mul_ne_zero h6 hs1
  have n4 : -(6 * (s + 1)) ≠ 0 := neg_ne_zero.mpr n3
  have n5 : 6 * s * (s + 1) ≠ 0 := mul_ne_zero n1 hs1
  have n6 : -(6 * s * (s + 1)) ≠ 0 := neg_ne_zero.mpr n5
  have n7 : 6 * (s ^ 2 + s + 1) ≠ 0 := mul_ne_zero h6 hQ
  have n8 : -(6 * (s ^ 2 + s + 1)) ≠ 0 := neg_ne_zero.mpr n7
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    first
    | exact absurd rfl hxy
    | exact absurd rfl hxz
    | exact absurd rfl hyz
    | (simp only [cA, cB, Matrix.cons_val, Fin.isValue, Fin.reduceFinMk, Fin.zero_eta,
          Fin.mk_one]
       first
       | exact ne_of_eq_ne' (by ring1) n1 | exact ne_of_eq_ne' (by ring1) n2
       | exact ne_of_eq_ne' (by ring1) n3 | exact ne_of_eq_ne' (by ring1) n4
       | exact ne_of_eq_ne' (by ring1) n5 | exact ne_of_eq_ne' (by ring1) n6
       | exact ne_of_eq_ne' (by ring1) n7 | exact ne_of_eq_ne' (by ring1) n8)

open Classical in
lemma cval_big (h6 : (6 : ZMod p) ≠ 0) (hQ : s ^ 2 + s + 1 ≠ 0) (hs0 : s ≠ 0)
    (hs1 : s + 1 ≠ 0) (J : Finset (Fin 6)) (hJ : 2 < J.card) :
    cval s J = (p : ℂ) - 1 := by
  have hne : J.Nonempty := Finset.card_pos.mp (by omega)
  rw [cval_nonempty s J hne]
  have hc : ∀ b a : ZMod p, const s J b a ↔ (b = 0 ∧ a = 0) := by
    intro b a
    constructor
    · intro hc
      obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.mp hJ
      have e1 := hc x hx y hy
      have e2 := hc x hx z hz
      unfold ell at e1 e2
      exact solve2 (by linear_combination e1) (by linear_combination e2)
        (det_ne s h6 hQ hs0 hs1 x y z hxy hxz hyz)
    · rintro ⟨rfl, rfl⟩ i _ j _
      simp [ell]
  simp only [hc]
  rw [Fintype.sum_eq_single 0, Fintype.sum_eq_single 0]
  · simp [Fw, Dpoly]
  · intro a ha
    simp [ha]
  · intro b hb
    apply Finset.sum_eq_zero
    intro a _
    simp [hb]

/-- `J` meets both the `A` indices `0, 1, 2` and the `B` indices `3, 4, 5`. -/
abbrev isCross (J : Finset (Fin 6)) : Prop := ∃ i ∈ J, ∃ j ∈ J, i.val < 3 ∧ 3 ≤ j.val

set_option maxHeartbeats 4000000 in
lemma pair_eval (h5 : 5 ≤ p) (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) (i j : Fin 6) (hij : i ≠ j) :
    cval s {i, j} = ((p : ℂ) - 1) * (if isCross {i, j} then (p : ℂ) else 0) := by
  have h3 := three_ne h5
  have h2 := two_ne h5
  have h36 : (36 : ZMod p) ≠ 0 := by
    rw [show (36 : ZMod p) = 6 * 6 by norm_num]
    exact mul_ne_zero (six_ne h5) (six_ne h5)
  have nb1 : 3 * (s + 1) ≠ 0 := mul_ne_zero h3 hs1
  have nb2 : -(3 * (s + 1)) ≠ 0 := neg_ne_zero.mpr nb1
  have nb3 : 3 * s ≠ 0 := mul_ne_zero h3 hs0
  have nb4 : -(3 * s) ≠ 0 := neg_ne_zero.mpr nb3
  have nb5 : (3 : ZMod p) ≠ 0 := h3
  have nb6 : -(3 : ZMod p) ≠ 0 := neg_ne_zero.mpr h3
  have na1 : (2 : ZMod p) ≠ 0 := h2
  have na2 : -(2 : ZMod p) ≠ 0 := neg_ne_zero.mpr h2
  have na3 : 2 * s ≠ 0 := mul_ne_zero h2 hs0
  have na4 : -(2 * s) ≠ 0 := neg_ne_zero.mpr na3
  have na5 : 2 * (s + 1) ≠ 0 := mul_ne_zero h2 hs1
  have na6 : -(2 * (s + 1)) ≠ 0 := neg_ne_zero.mpr na5
  have nq1 : 36 * s ≠ 0 := mul_ne_zero h36 hs0
  have nq2 : -(36 * s) ≠ 0 := neg_ne_zero.mpr nq1
  have nq3 : 36 * (s + 1) ≠ 0 := mul_ne_zero h36 hs1
  have nq4 : -(36 * (s + 1)) ≠ 0 := neg_ne_zero.mpr nq3
  have nq5 : 36 * s * (s + 1) ≠ 0 := mul_ne_zero nq1 hs1
  have nq6 : -(36 * s * (s + 1)) ≠ 0 := neg_ne_zero.mpr nq5
  have hβα : cB s i - cB s j ≠ 0 ∨ cA s i - cA s j ≠ 0 := by
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | (simp only [cA, cB, Matrix.cons_val, Fin.isValue, Fin.reduceFinMk, Fin.zero_eta,
            Fin.mk_one]
         first
         | exact Or.inl (ne_of_eq_ne' (by ring1) nb1) | exact Or.inl (ne_of_eq_ne' (by ring1) nb2)
         | exact Or.inl (ne_of_eq_ne' (by ring1) nb3) | exact Or.inl (ne_of_eq_ne' (by ring1) nb4)
         | exact Or.inl (ne_of_eq_ne' (by ring1) nb5) | exact Or.inl (ne_of_eq_ne' (by ring1) nb6)
         | exact Or.inr (ne_of_eq_ne' (by ring1) na1) | exact Or.inr (ne_of_eq_ne' (by ring1) na2)
         | exact Or.inr (ne_of_eq_ne' (by ring1) na3) | exact Or.inr (ne_of_eq_ne' (by ring1) na4)
         | exact Or.inr (ne_of_eq_ne' (by ring1) na5) | exact Or.inr (ne_of_eq_ne' (by ring1) na6))
  rw [cval_pair s i j hβα]
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | (simp only [cA, cB, Matrix.cons_val, Fin.isValue, Fin.reduceFinMk, Fin.zero_eta,
          Fin.mk_one]
       first
       | (rw [if_pos (Or.inl (by ring1)), if_pos (by decide)]; ring1)
       | (rw [if_pos (Or.inr (by ring1)), if_pos (by decide)]; ring1)
       | (rw [if_neg (not_or.mpr ⟨by
              first
              | exact ne_of_eq_ne' (by ring1) nb1 | exact ne_of_eq_ne' (by ring1) nb2
              | exact ne_of_eq_ne' (by ring1) nb3 | exact ne_of_eq_ne' (by ring1) nb4
              | exact ne_of_eq_ne' (by ring1) nb5 | exact ne_of_eq_ne' (by ring1) nb6,
            fun h => by
              first
              | exact ne_of_eq_ne' (by ring1) nq1 (sub_eq_zero.mpr h)
              | exact ne_of_eq_ne' (by ring1) nq2 (sub_eq_zero.mpr h)
              | exact ne_of_eq_ne' (by ring1) nq3 (sub_eq_zero.mpr h)
              | exact ne_of_eq_ne' (by ring1) nq4 (sub_eq_zero.mpr h)
              | exact ne_of_eq_ne' (by ring1) nq5 (sub_eq_zero.mpr h)
              | exact ne_of_eq_ne' (by ring1) nq6 (sub_eq_zero.mpr h)⟩),
            if_neg (by decide)]
          ring1))

open Classical in
/-- The value of `cval J / (p - 1)`. -/
noncomputable def kappa (p : ℕ) (J : Finset (Fin 6)) : ℂ :=
  if J.card = 0 then 2 * (p : ℂ) ^ 2 else if J.card = 1 then 2 * (p : ℂ)
  else if J.card = 2 then (if isCross J then (p : ℂ) else 0) else 1

lemma cval_eq (h5 : 5 ≤ p) (hQ : s ^ 2 + s + 1 ≠ 0) (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0)
    (J : Finset (Fin 6)) : cval s J = ((p : ℂ) - 1) * kappa p J := by
  have h3 := three_ne h5
  have h6 := six_ne h5
  unfold kappa
  rcases Nat.lt_or_ge 2 J.card with hbig | hsmall
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), mul_one]
    exact cval_big s h6 hQ hs0 hs1 J hbig
  · rcases (show J.card = 0 ∨ J.card = 1 ∨ J.card = 2 by omega) with hc | hc | hc
    · rw [Finset.card_eq_zero.mp hc, cval_empty s h3 h6]
      simp only [Finset.card_empty, ↓reduceIte]
      ring
    · obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp hc
      rw [cval_single s h3 h6 k]
      simp only [Finset.card_singleton, one_ne_zero, ↓reduceIte]
      ring
    · rw [if_neg (by omega), if_neg (by omega), if_pos hc]
      obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hc
      exact pair_eval s h5 hs0 hs1 i j hij

lemma kappa_sum (u : ℂ) :
    ∑ J ∈ (univ : Finset (Fin 6)).powerset, u ^ J.card * kappa p J =
      2 * (p : ℂ) ^ 2 + 12 * p * u + 9 * p * u ^ 2 + 20 * u ^ 3 + 15 * u ^ 4 + 6 * u ^ 5 +
        u ^ 6 := by
  classical
  have hpt : ∀ J : Finset (Fin 6), u ^ J.card * kappa p J =
      (if J.card = 0 then 2 * (p : ℂ) ^ 2 else 0) + (if J.card = 1 then 2 * (p : ℂ) * u else 0) +
      (if J.card = 2 ∧ isCross J then (p : ℂ) * u ^ 2 else 0) +
      (if J.card = 3 then u ^ 3 else 0) + (if J.card = 4 then u ^ 4 else 0) +
      (if J.card = 5 then u ^ 5 else 0) + (if J.card = 6 then u ^ 6 else 0) := by
    intro J
    have hle : J.card ≤ 6 := by simpa using Finset.card_le_univ J
    unfold kappa
    by_cases hx : isCross J <;>
    rcases (show J.card = 0 ∨ J.card = 1 ∨ J.card = 2 ∨ J.card = 3 ∨ J.card = 4 ∨ J.card = 5 ∨
      J.card = 6 by omega) with h | h | h | h | h | h | h <;>
    simp [h, hx] <;> ring
  simp only [hpt, Finset.sum_add_distrib]
  simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have c0 : ((univ : Finset (Fin 6)).powerset.filter (fun J => J.card = 0)).card = 1 := by
    decide
  have c1 : ((univ : Finset (Fin 6)).powerset.filter (fun J => J.card = 1)).card = 6 := by
    decide
  have c2 : ((univ : Finset (Fin 6)).powerset.filter (fun J => J.card = 2 ∧ isCross J)).card =
      9 := by
    decide
  have c3 : ((univ : Finset (Fin 6)).powerset.filter (fun J => J.card = 3)).card = 20 := by
    decide
  have c4 : ((univ : Finset (Fin 6)).powerset.filter (fun J => J.card = 4)).card = 15 := by
    decide
  have c5 : ((univ : Finset (Fin 6)).powerset.filter (fun J => J.card = 5)).card = 6 := by
    decide
  have c6 : ((univ : Finset (Fin 6)).powerset.filter (fun J => J.card = 6)).card = 1 := by
    decide
  simp only [c0, c1, c2, c3, c4, c5, c6]
  push_cast
  ring

end values

/-! ### The line test of `y_1` -/

theorem lineTest_yfun_one (h5 : 5 ≤ p) (h2mod : p % 3 = 2) (s : ZMod p) (hs0 : s ≠ 0)
    (hsm1 : s ≠ -1) (u : ℝ) :
    lineTest s (yfun u 1) =
      2 * (p : ℂ) ^ 2 + 12 * p * u + 9 * p * u ^ 2 + 20 * u ^ 3 + 15 * u ^ 4 + 6 * u ^ 5 +
        u ^ 6 := by
  have hs1 : s + 1 ≠ 0 := fun h => hsm1 (by linear_combination h)
  have hQ := quad_ne_zero h5 h2mod s
  have hp1 : (p : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show p ≠ 1 by omega))
  have e := key_identity s h5 h2mod hs0 hs1 u
  have e3 : ∑ h, ∑ b, ∑ a,
      ((if a * (a - 3 * b) * (a + 3 * b) = 0 then (p : ℂ) else 0) - 1) * W s u h b a =
      ∑ h : ZMod p, ∑ b : ZMod p, ∑ a : ZMod p, Fw b a * W s u h b a := rfl
  rw [e3, S_eq s u] at e
  simp only [cval_eq s h5 hQ hs0 hs1] at e
  have e4 : ∑ J ∈ (univ : Finset (Fin 6)).powerset, (u : ℂ) ^ J.card * (((p : ℂ) - 1) * kappa p J) =
      ((p : ℂ) - 1) * ∑ J ∈ (univ : Finset (Fin 6)).powerset, (u : ℂ) ^ J.card * kappa p J := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun J _ => by ring
  rw [e4, kappa_sum] at e
  exact mul_left_cancel₀ hp1 e

/-! ### Normalization and the choice of `u` -/

lemma lineTest_smul (s : ZMod p) (r : ℝ) (z : ZMod p → ℂ) :
    lineTest s (fun x => (r : ℂ) * z x) = (r : ℂ) ^ 6 * lineTest s z := by
  unfold lineTest
  rw [Finset.mul_sum]
  refine sum_congr rfl fun A _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun B _ => ?_
  split_ifs
  · simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      map_mul, map_pow, Complex.conj_ofReal]
    ring
  · ring

lemma sum_normSq_yfun (u : ℝ) :
    ∑ x : ZMod p, Complex.normSq (yfun u 1 x) = p + 2 * u + u ^ 2 := by
  have hx : ∀ x : ZMod p,
      Complex.normSq (yfun u 1 x) = 1 + (if x = 0 then 2 * u + u ^ 2 else 0) := by
    intro x
    simp only [yfun, Complex.normSq_mul, normSq_psi, one_mul, wt]
    split_ifs
    · rw [show (1 : ℂ) + (u : ℂ) = ((1 + u : ℝ) : ℂ) by push_cast; ring, Complex.normSq_ofReal]
      ring
    · simp
  simp only [hx, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

lemma exists_root (h5 : 5 ≤ p) : ∃ u : ℝ,
    ((p : ℝ) + 2) * (2 * p ^ 2 + 12 * p * u + 9 * p * u ^ 2 + 20 * u ^ 3 + 15 * u ^ 4 +
      6 * u ^ 5 + u ^ 6) = 3 * (p + 2 * u + u ^ 2) ^ 3 := by
  let g : ℝ → ℝ := fun u => ((p : ℝ) + 2) * (2 * p ^ 2 + 12 * p * u + 9 * p * u ^ 2 +
    20 * u ^ 3 + 15 * u ^ 4 + 6 * u ^ 5 + u ^ 6) - 3 * (p + 2 * u + u ^ 2) ^ 3
  have hcont : Continuous g := by fun_prop
  have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast h5
  have g0 : g 0 ≤ 0 := by
    show ((p : ℝ) + 2) * (2 * p ^ 2 + 12 * p * 0 + 9 * p * 0 ^ 2 + 20 * 0 ^ 3 + 15 * 0 ^ 4 +
      6 * 0 ^ 5 + 0 ^ 6) - 3 * (p + 2 * 0 + 0 ^ 2) ^ 3 ≤ 0
    nlinarith [mul_nonneg (sq_nonneg (p : ℝ)) (sub_nonneg.mpr hp5), sq_nonneg (p : ℝ)]
  have gp : 0 ≤ g p := by
    obtain ⟨t, ht⟩ : ∃ t : ℕ, p = t + 5 := ⟨p - 5, by omega⟩
    show 0 ≤ ((p : ℝ) + 2) * (2 * (p : ℝ) ^ 2 + 12 * p * p + 9 * p * (p : ℝ) ^ 2 +
      20 * (p : ℝ) ^ 3 + 15 * (p : ℝ) ^ 4 + 6 * (p : ℝ) ^ 5 + (p : ℝ) ^ 6) -
      3 * (p + 2 * p + (p : ℝ) ^ 2) ^ 3
    rw [ht]
    push_cast
    ring_nf
    positivity
  obtain ⟨u, -, hu⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ p by positivity)
    hcont.continuousOn ⟨g0, gp⟩
  exact ⟨u, by simp only [g] at hu; linarith⟩

/-! ### The theorem -/

/-- **One Clifford orbit for every prime `p ≡ 2 (mod 3)`.** For every prime `p ≥ 5` with
`p ≡ 2 (mod 3)` there is a unit vector `z ∈ ℂ^p` whose line tests all equal `3/(p+2)`.
By the criterion of Zhu et al. cited in `PhaseDesigns.pdf` (references [1,3], not formalized
here) this says the Clifford orbit of `z` is an exact projective 3-design. -/
theorem exists_fiducial (h5 : 5 ≤ p) (h2mod : p % 3 = 2) :
    ∃ z : ZMod p → ℂ, ∑ x, Complex.normSq (z x) = 1 ∧
      ∀ s : ZMod p, s ≠ 0 → s ≠ -1 → lineTest s z = 3 / ((p : ℂ) + 2) := by
  obtain ⟨u, hu⟩ := exists_root (p := p) h5
  have hN : 0 < (p : ℝ) + 2 * u + u ^ 2 := by
    have : (5 : ℝ) ≤ p := by exact_mod_cast h5
    nlinarith [sq_nonneg (u + 1)]
  set N : ℝ := (p : ℝ) + 2 * u + u ^ 2 with hNdef
  set r : ℝ := (Real.sqrt N)⁻¹ with hr
  have hr2 : r ^ 2 = N⁻¹ := by rw [hr, inv_pow, Real.sq_sqrt hN.le]
  refine ⟨fun x => (r : ℂ) * yfun u 1 x, ?_, ?_⟩
  · simp only [Complex.normSq_mul, Complex.normSq_ofReal, ← Finset.mul_sum, sum_normSq_yfun]
    rw [← hNdef, ← sq, hr2, inv_mul_cancel₀ hN.ne']
  · intro s hs0 hsm1
    rw [lineTest_smul, lineTest_yfun_one h5 h2mod s hs0 hsm1 u]
    have hp2 : ((p : ℝ) + 2) ≠ 0 := by positivity
    have key : r ^ 6 * (2 * (p : ℝ) ^ 2 + 12 * p * u + 9 * p * u ^ 2 + 20 * u ^ 3 + 15 * u ^ 4 +
        6 * u ^ 5 + u ^ 6) = 3 / ((p : ℝ) + 2) := by
      rw [show r ^ 6 = (r ^ 2) ^ 3 by ring, hr2]
      field_simp
      linear_combination hu
    have hC : ((r ^ 6 * (2 * (p : ℝ) ^ 2 + 12 * p * u + 9 * p * u ^ 2 + 20 * u ^ 3 +
        15 * u ^ 4 + 6 * u ^ 5 + u ^ 6) : ℝ) : ℂ) = ((3 / ((p : ℝ) + 2) : ℝ) : ℂ) := by
      rw [key]
    push_cast at hC
    linear_combination hC

end CliffordOrbit
