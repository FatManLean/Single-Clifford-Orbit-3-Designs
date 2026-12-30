import CliffordOrbit.Curvature
import CliffordOrbit.Cone

/-!
# The curvature bound, stage 2: the Hessian at `w_c` as kernels

Along a horizontal vector `b = w_c g`, `g(x) = ∑_t α_t e(t x)`, the second variation of the line
test at `w_c` is a sum of quadratic forms in `α` with explicit kernels (`lineTestD2_wq`):
`p R''_v = 2 (∑_{i,j} ∑ α_t conj α_t' M_ij(t,t') + ∑_{i<j} ∑ α_t α_t' S_ij(t,t')
  + ∑_{i<j} ∑ conj α_t conj α_t' S'_ij(t,t'))`, where, with `κ(a,q) = 3cs(s+1) a (36q² − a²)`,
`X_k = q d_k − v_k a/2` and `Y_k = q d_k + v_k a/2`,
* `M_ij(t,t') = p⁻¹ ∑_{a,q : κ + t − t' = 0} e(t X_i − t' Y_j)`,
* `S_ij(t,t') = p⁻¹ ∑_{a,q : κ + t + t' = 0} e(t X_i + t' X_j)`,
* `S'_ij(t,t') = p⁻¹ ∑_{a,q : κ − t − t' = 0} e(−t Y_i − t' Y_j)`.
-/

open Finset ComplexConjugate

namespace CliffordOrbit

open Classical

variable {p : ℕ} [hp : Fact p.Prime]

/-- `g(x) = ∑_t α_t e(t x)`. -/
noncomputable def gfun (α : ZMod p → ℂ) (x : ZMod p) : ℂ := ∑ t, α t * psi (t * x)

/-- The phase `κ(a, q) = c · 3s(s+1) a (36 q² − a²)`. -/
def kap (c s a q : ZMod p) : ZMod p := c * (3 * s * (s + 1) * a * (36 * q ^ 2 - a ^ 2))

/-- The `A` positions `q d_k − v_k a/2`. -/
noncomputable def Xpos (s : ZMod p) (k : Fin 3) (a q : ZMod p) : ZMod p := q * dd s k - vdir s k * a / 2

/-- The `B` positions `q d_k + v_k a/2`. -/
noncomputable def Ypos (s : ZMod p) (k : Fin 3) (a q : ZMod p) : ZMod p := q * dd s k + vdir s k * a / 2

/-- The mixed kernel `M_ij`. -/
noncomputable def Mker (c s : ZMod p) (i j : Fin 3) (t t' : ZMod p) : ℂ :=
  (p : ℂ)⁻¹ * ∑ a : ZMod p, ∑ q : ZMod p,
    if kap c s a q + t - t' = 0 then psi (t * Xpos s i a q - t' * Ypos s j a q) else 0

/-- The pure kernel `S_ij`. -/
noncomputable def Sker (c s : ZMod p) (i j : Fin 3) (t t' : ZMod p) : ℂ :=
  (p : ℂ)⁻¹ * ∑ a : ZMod p, ∑ q : ZMod p,
    if kap c s a q + t + t' = 0 then psi (t * Xpos s i a q + t' * Xpos s j a q) else 0

/-- The conjugate pure kernel `S'_ij`. -/
noncomputable def Sker' (c s : ZMod p) (i j : Fin 3) (t t' : ZMod p) : ℂ :=
  (p : ℂ)⁻¹ * ∑ a : ZMod p, ∑ q : ZMod p,
    if kap c s a q - t - t' = 0 then psi (-(t * Ypos s i a q) - t' * Ypos s j a q) else 0

/-! ### Sums over `h` -/

lemma sum_h_two (κ t t' U U' : ZMod p) :
    ∑ h : ZMod p, psi (h * κ) * (psi (t * (h + U)) * psi (t' * (h + U'))) =
      if κ + t + t' = 0 then (p : ℂ) * psi (t * U + t' * U') else 0 := by
  have e : ∀ h : ZMod p, psi (h * κ) * (psi (t * (h + U)) * psi (t' * (h + U'))) =
      psi (h * (κ + t + t')) * psi (t * U + t' * U') := fun h => by
    rw [← psi_add, ← psi_add, ← psi_add]
    congr 1
    ring
  simp_rw [e]
  rw [← Finset.sum_mul, sum_psi_mul]
  split_ifs <;> simp

lemma conj_gfun (α : ZMod p → ℂ) (x : ZMod p) :
    conj (gfun α x) = ∑ t, conj (α t) * psi (-t * x) := by
  unfold gfun
  rw [map_sum]
  exact Finset.sum_congr rfl fun t _ => by rw [map_mul, conj_psi, neg_mul]

/-- `∑_h e(hκ) g(h + U) g(h + U')`. -/
lemma sum_h_gg (α : ZMod p → ℂ) (κ U U' : ZMod p) :
    ∑ h : ZMod p, psi (h * κ) * (gfun α (h + U) * gfun α (h + U')) =
      (p : ℂ) * ∑ t, ∑ t', α t * α t' *
        (if κ + t + t' = 0 then psi (t * U + t' * U') else 0) := by
  have e : ∀ h : ZMod p, psi (h * κ) * (gfun α (h + U) * gfun α (h + U')) =
      ∑ t, ∑ t', α t * α t' * (psi (h * κ) * (psi (t * (h + U)) * psi (t' * (h + U')))) :=
    fun h => by
      unfold gfun
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun t' _ => by ring
  simp_rw [e]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t' _ => ?_
  rw [← Finset.mul_sum, sum_h_two]
  split_ifs <;> ring

/-- `∑_h e(hκ) g(h + U) conj g(h + U')`. -/
lemma sum_h_gc (α : ZMod p → ℂ) (κ U U' : ZMod p) :
    ∑ h : ZMod p, psi (h * κ) * (gfun α (h + U) * conj (gfun α (h + U'))) =
      (p : ℂ) * ∑ t, ∑ t', α t * conj (α t') *
        (if κ + t - t' = 0 then psi (t * U - t' * U') else 0) := by
  have e : ∀ h : ZMod p, psi (h * κ) * (gfun α (h + U) * conj (gfun α (h + U'))) =
      ∑ t, ∑ t', α t * conj (α t') *
        (psi (h * κ) * (psi (t * (h + U)) * psi (-t' * (h + U')))) :=
    fun h => by
      rw [conj_gfun]
      unfold gfun
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun t' _ => by ring
  simp_rw [e]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t' _ => ?_
  rw [← Finset.mul_sum, sum_h_two]
  rw [show κ + t + -t' = κ + t - t' by ring, show t * U + -t' * U' = t * U - t' * U' by ring]
  split_ifs <;> ring

/-- `∑_h e(hκ) conj g(h + U) conj g(h + U')`. -/
lemma sum_h_cc (α : ZMod p → ℂ) (κ U U' : ZMod p) :
    ∑ h : ZMod p, psi (h * κ) * (conj (gfun α (h + U)) * conj (gfun α (h + U'))) =
      (p : ℂ) * ∑ t, ∑ t', conj (α t) * conj (α t') *
        (if κ - t - t' = 0 then psi (-(t * U) - t' * U') else 0) := by
  have e : ∀ h : ZMod p, psi (h * κ) * (conj (gfun α (h + U)) * conj (gfun α (h + U'))) =
      ∑ t, ∑ t', conj (α t) * conj (α t') *
        (psi (h * κ) * (psi (-t * (h + U)) * psi (-t' * (h + U')))) :=
    fun h => by
      rw [conj_gfun, conj_gfun, Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun t' _ => by ring
  simp_rw [e]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t' _ => ?_
  rw [← Finset.mul_sum, sum_h_two]
  rw [show κ + -t + -t' = κ - t - t' by ring,
    show -t * U + -t' * U' = -(t * U) - t' * U' by ring]
  split_ifs <;> ring

/-! ### The bracket of second-order terms -/

/-- The second-order bracket at one configuration: `σ₂(g at A) + σ₁(g at A) conj σ₁(g at B)
+ conj σ₂(g at B)`, with `A = h + X`, `B = h + Y`. -/
noncomputable def bracket (α : ZMod p → ℂ) (X Y : Fin 3 → ZMod p) (h : ZMod p) : ℂ :=
  (gfun α (h + X 0) * gfun α (h + X 1) + gfun α (h + X 0) * gfun α (h + X 2) +
      gfun α (h + X 1) * gfun α (h + X 2)) +
    (gfun α (h + X 0) + gfun α (h + X 1) + gfun α (h + X 2)) *
      (conj (gfun α (h + Y 0)) + conj (gfun α (h + Y 1)) + conj (gfun α (h + Y 2))) +
    (conj (gfun α (h + Y 0)) * conj (gfun α (h + Y 1)) +
      conj (gfun α (h + Y 0)) * conj (gfun α (h + Y 2)) +
      conj (gfun α (h + Y 1)) * conj (gfun α (h + Y 2)))

/-- Integrand of the mixed kernel. -/
noncomputable def mI (κ : ZMod p) (X Y : Fin 3 → ZMod p) (i j : Fin 3) (t t' : ZMod p) : ℂ :=
  if κ + t - t' = 0 then psi (t * X i - t' * Y j) else 0

/-- Integrand of the pure kernel. -/
noncomputable def sI (κ : ZMod p) (X : Fin 3 → ZMod p) (i j : Fin 3) (t t' : ZMod p) : ℂ :=
  if κ + t + t' = 0 then psi (t * X i + t' * X j) else 0

/-- Integrand of the conjugate pure kernel. -/
noncomputable def sI' (κ : ZMod p) (Y : Fin 3 → ZMod p) (i j : Fin 3) (t t' : ZMod p) : ℂ :=
  if κ - t - t' = 0 then psi (-(t * Y i) - t' * Y j) else 0

/-- The quadratic form of a kernel against `α ⊗ conj α`. -/
noncomputable def qM (α : ZMod p → ℂ) (K : ZMod p → ZMod p → ℂ) : ℂ :=
  ∑ t, ∑ t', α t * conj (α t') * K t t'

/-- The quadratic form of a kernel against `α ⊗ α`. -/
noncomputable def qS (α : ZMod p → ℂ) (K : ZMod p → ZMod p → ℂ) : ℂ :=
  ∑ t, ∑ t', α t * α t' * K t t'

/-- The quadratic form of a kernel against `conj α ⊗ conj α`. -/
noncomputable def qS' (α : ZMod p → ℂ) (K : ZMod p → ZMod p → ℂ) : ℂ :=
  ∑ t, ∑ t', conj (α t) * conj (α t') * K t t'

lemma sum_h_bracket (α : ZMod p → ℂ) (κ : ZMod p) (X Y : Fin 3 → ZMod p) :
    ∑ h : ZMod p, psi (h * κ) * bracket α X Y h =
      (p : ℂ) * ((qS α (sI κ X 0 1) + qS α (sI κ X 0 2) + qS α (sI κ X 1 2)) +
        (∑ i : Fin 3, ∑ j : Fin 3, qM α (mI κ X Y i j)) +
        (qS' α (sI' κ Y 0 1) + qS' α (sI' κ Y 0 2) + qS' α (sI' κ Y 1 2))) := by
  unfold bracket
  simp only [mul_add, add_mul, Finset.sum_add_distrib, sum_h_gg, sum_h_gc, sum_h_cc]
  simp only [qS, qM, qS', sI, mI, sI', Fin.sum_univ_three]
  ring

/-! ### The kernel form at `w_c` -/

lemma varTerm2_wq (c : ZMod p) (α : ZMod p → ℂ) (A B : Fin 3 → ZMod p) :
    varTerm2 (wq c) (fun j => wq c j * gfun α j) A B =
      (∏ i, (wq c (A i) * conj (wq c (B i)))) * (2 *
        ((gfun α (A 0) * gfun α (A 1) + gfun α (A 0) * gfun α (A 2) +
            gfun α (A 1) * gfun α (A 2)) +
          (gfun α (A 0) + gfun α (A 1) + gfun α (A 2)) *
            (conj (gfun α (B 0)) + conj (gfun α (B 1)) + conj (gfun α (B 2))) +
          (conj (gfun α (B 0)) * conj (gfun α (B 1)) +
            conj (gfun α (B 0)) * conj (gfun α (B 2)) +
            conj (gfun α (B 1)) * conj (gfun α (B 2))))) := by
  unfold varTerm2 tri0 tri1 tri2
  simp only [map_mul, map_add, Fin.prod_univ_three, map_ofNat]
  ring

lemma sum4_comm (G : ZMod p → ZMod p → ZMod p → ZMod p → ℂ) :
    ∑ t, ∑ t', ∑ a, ∑ q, G t t' a q = ∑ a, ∑ q, ∑ t, ∑ t', G t t' a q := by
  calc ∑ t, ∑ t', ∑ a, ∑ q, G t t' a q = ∑ t, ∑ a, ∑ t', ∑ q, G t t' a q :=
        Finset.sum_congr rfl fun t _ => Finset.sum_comm
    _ = ∑ a, ∑ t, ∑ t', ∑ q, G t t' a q := Finset.sum_comm
    _ = ∑ a, ∑ t, ∑ q, ∑ t', G t t' a q :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun t _ => Finset.sum_comm
    _ = ∑ a, ∑ q, ∑ t, ∑ t', G t t' a q := Finset.sum_congr rfl fun a _ => Finset.sum_comm

lemma qS_sum (α : ZMod p → ℂ) (F : ZMod p → ZMod p → ZMod p → ZMod p → ℂ) :
    qS α (fun t t' => ∑ a, ∑ q, F a q t t') = ∑ a, ∑ q, qS α (F a q) := by
  unfold qS
  simp_rw [Finset.mul_sum]
  exact sum4_comm _

lemma qM_sum (α : ZMod p → ℂ) (F : ZMod p → ZMod p → ZMod p → ZMod p → ℂ) :
    qM α (fun t t' => ∑ a, ∑ q, F a q t t') = ∑ a, ∑ q, qM α (F a q) := by
  unfold qM
  simp_rw [Finset.mul_sum]
  exact sum4_comm _

lemma qS'_sum (α : ZMod p → ℂ) (F : ZMod p → ZMod p → ZMod p → ZMod p → ℂ) :
    qS' α (fun t t' => ∑ a, ∑ q, F a q t t') = ∑ a, ∑ q, qS' α (F a q) := by
  unfold qS'
  simp_rw [Finset.mul_sum]
  exact sum4_comm _

lemma qS_smul (α : ZMod p → ℂ) (r : ℂ) (K : ZMod p → ZMod p → ℂ) :
    qS α (fun t t' => r * K t t') = r * qS α K := by
  unfold qS; simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => by ring

lemma qM_smul (α : ZMod p → ℂ) (r : ℂ) (K : ZMod p → ZMod p → ℂ) :
    qM α (fun t t' => r * K t t') = r * qM α K := by
  unfold qM; simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => by ring

lemma qS'_smul (α : ZMod p → ℂ) (r : ℂ) (K : ZMod p → ZMod p → ℂ) :
    qS' α (fun t t' => r * K t t') = r * qS' α K := by
  unfold qS'; simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => by ring

/-- **The Hessian at `w_c` in kernel form.** -/
theorem lineTestD2_wq (h5 : 5 ≤ p) (c s : ZMod p) (hs1 : s ≠ -1) (α : ZMod p → ℂ) :
    (p : ℂ) * lineTestD2 s (wq c) (fun j => wq c j * gfun α j) =
      2 * ((qS α (Sker c s 0 1) + qS α (Sker c s 0 2) + qS α (Sker c s 1 2)) +
        (∑ i : Fin 3, ∑ j : Fin 3, qM α (Mker c s i j)) +
        (qS' α (Sker' c s 0 1) + qS' α (Sker' c s 0 2) + qS' α (Sker' c s 1 2))) := by
  have h2 := two_ne (p := p) h5
  have h3 := three_ne (p := p) h5
  have hs1' : s + 1 ≠ 0 := fun h => hs1 (by linear_combination h)
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  unfold lineTestD2
  rw [sum_pairs_eq h2 (vdir s) (by simp [vdir]) _]
  have hJ : ∀ a : ZMod p, (∑ J : Fin 3 → ZMod p, if ∑ i, vdir s i * J i = 0 then
      varTerm2 (wq c) (fun j => wq c j * gfun α j) (fun i => J i - vdir s i * a / 2)
        (fun i => J i + vdir s i * a / 2) else 0) =
      ∑ q : ZMod p, ∑ h : ZMod p, 2 / (p : ℂ) ^ 3 *
        (psi (h * kap c s a q) * bracket α (fun k => Xpos s k a q) (fun k => Ypos s k a q) h) := by
    intro a
    rw [sum_perp h3 s hs1', Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun h _ => ?_
    rw [varTerm2_wq]
    simp only []
    rw [prod_wq_param h2]
    unfold bracket Xpos Ypos kap
    simp only [add_sub_assoc, add_assoc]
    ring
  simp_rw [hJ]
  simp_rw [← Finset.mul_sum, sum_h_bracket]
  set E : ZMod p → ZMod p → ℂ := fun a q =>
    (qS α (sI (kap c s a q) (fun k => Xpos s k a q) 0 1) +
      qS α (sI (kap c s a q) (fun k => Xpos s k a q) 0 2) +
      qS α (sI (kap c s a q) (fun k => Xpos s k a q) 1 2)) +
    (∑ i : Fin 3, ∑ j : Fin 3,
      qM α (mI (kap c s a q) (fun k => Xpos s k a q) (fun k => Ypos s k a q) i j)) +
    (qS' α (sI' (kap c s a q) (fun k => Ypos s k a q) 0 1) +
      qS' α (sI' (kap c s a q) (fun k => Ypos s k a q) 0 2) +
      qS' α (sI' (kap c s a q) (fun k => Ypos s k a q) 1 2)) with hE
  have hL : (p : ℂ) * (2 / (p : ℂ) ^ 3 * ∑ a : ZMod p, ∑ q : ZMod p, (p : ℂ) * E a q) =
      2 / (p : ℂ) * ∑ a, ∑ q, E a q := by
    simp_rw [← Finset.mul_sum]
    field_simp
  rw [hL]
  have eS : ∀ i j : Fin 3, qS α (Sker c s i j) = (p : ℂ)⁻¹ * ∑ a, ∑ q,
      qS α (sI (kap c s a q) (fun k => Xpos s k a q) i j) := fun i j => by
    rw [← qS_sum, ← qS_smul]
    rfl
  have eM : ∀ i j : Fin 3, qM α (Mker c s i j) = (p : ℂ)⁻¹ * ∑ a, ∑ q,
      qM α (mI (kap c s a q) (fun k => Xpos s k a q) (fun k => Ypos s k a q) i j) := fun i j => by
    rw [← qM_sum, ← qM_smul]
    rfl
  have eS' : ∀ i j : Fin 3, qS' α (Sker' c s i j) = (p : ℂ)⁻¹ * ∑ a, ∑ q,
      qS' α (sI' (kap c s a q) (fun k => Ypos s k a q) i j) := fun i j => by
    rw [← qS'_sum, ← qS'_smul]
    rfl
  simp only [eS, eM, eS', hE, Fin.sum_univ_three, Finset.sum_add_distrib]
  ring

/-! ### At `w_c`, in the coordinates of the horizontal basis -/

/-- The complex coefficients `α_t = a_{(t,0)} + i a_{(t,1)}` of a horizontal vector, `α_0 = 0`. -/
noncomputable def alphaOf (a : EuclideanSpace ℝ (HIdx p)) (t : ZMod p) : ℂ :=
  if h : t ≠ 0 then (a (⟨t, h⟩, 0) : ℂ) + (a (⟨t, h⟩, 1) : ℂ) * Complex.I else 0

lemma alphaOf_zero (a : EuclideanSpace ℝ (HIdx p)) : alphaOf a 0 = 0 := by
  simp [alphaOf]

lemma Φp_eq_gfun (c : ZMod p) (a : EuclideanSpace ℝ (HIdx p)) :
    ((Φp c a : EuclideanSpace ℂ (ZMod p)) : ZMod p → ℂ) = fun j => wq c j * gfun (alphaOf a) j := by
  funext j
  rw [Φp_apply]
  congr 1
  unfold gfun
  have := sum_eq_sum_ne (fun t => alphaOf a t * psi (t * j))
  simp only [alphaOf_zero, zero_mul, sub_zero] at this
  rw [← this]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [alphaOf, t.2]

lemma mass1_wq_Φp (c : ZMod p) (a : EuclideanSpace ℝ (HIdx p)) :
    mass1 (wq c) ((Φp c a : EuclideanSpace ℂ (ZMod p)) : ZMod p → ℂ) = 0 := by
  rw [Φp_eq_gfun]
  unfold mass1
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have e : ∀ j : ZMod p, (conj (wq c j) * (wq c j * gfun (alphaOf a) j)).re =
      (gfun (alphaOf a) j).re / p := fun j => by
    rw [← mul_assoc, mul_comm (conj (wq c j)), Complex.mul_conj, normSq_wq]
    rw [show ((1 / (p : ℝ) : ℝ) : ℂ) * gfun (alphaOf a) j =
      ((1 / (p : ℝ) : ℝ) : ℂ) * gfun (alphaOf a) j from rfl, Complex.re_ofReal_mul]
    ring
  simp_rw [e]
  rw [← Finset.sum_div, ← Complex.re_sum]
  have : ∑ j : ZMod p, gfun (alphaOf a) j = 0 := by
    unfold gfun
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [← Finset.mul_sum]
    by_cases ht : t = 0
    · rw [ht, alphaOf_zero, zero_mul]
    · rw [sum_psi_ne t ht, mul_zero]
  rw [this]
  simp

/-- **The Hessian at `w_c` along a horizontal vector, in kernel form.** Row `r` of
`d²/dt² F(w_c + t Φ a)` is `Re (2 (pure + mixed + pure')) − 18p/(p+2) ‖a‖²`. -/
theorem secondLine_wc {ρ : Type*} [Fintype ρ] (h5 : 5 ≤ p) (c : ZMod p) (rowOf : ρ → ZMod p)
    (hrow : ∀ r, rowOf r ≠ -1) (a : EuclideanSpace ℝ (HIdx p)) (r : ρ) :
    secondLine rowOf ((wc c : EuclideanSpace ℂ (ZMod p)) : ZMod p → ℂ)
        ((Φp c a : EuclideanSpace ℂ (ZMod p)) : ZMod p → ℂ) r =
      (2 * ((qS (alphaOf a) (Sker c (rowOf r) 0 1) + qS (alphaOf a) (Sker c (rowOf r) 0 2) +
          qS (alphaOf a) (Sker c (rowOf r) 1 2)) +
        (∑ i : Fin 3, ∑ j : Fin 3, qM (alphaOf a) (Mker c (rowOf r) i j)) +
        (qS' (alphaOf a) (Sker' c (rowOf r) 0 1) + qS' (alphaOf a) (Sker' c (rowOf r) 0 2) +
          qS' (alphaOf a) (Sker' c (rowOf r) 1 2)))).re -
        18 * (p : ℝ) / ((p : ℝ) + 2) * ‖a‖ ^ 2 := by
  have hmass : massSq (p := p) ((Φp c a : EuclideanSpace ℂ (ZMod p)) : ZMod p → ℂ) = ‖a‖ ^ 2 := by
    rw [massSq_eq_norm_sq, norm_Φp]
  unfold secondLine
  change (p : ℝ) * ((lineTestD2 (rowOf r) (wq c) _).re - _) = _
  simp only [wc_coe]
  rw [mass1_wq_Φp, hmass, massSq_wq]
  rw [Φp_eq_gfun]
  have := lineTestD2_wq h5 c (rowOf r) (hrow r) (alphaOf a)
  have hre : ((p : ℂ) * lineTestD2 (rowOf r) (wq c) (fun j => wq c j * gfun (alphaOf a) j)).re =
      (p : ℝ) * (lineTestD2 (rowOf r) (wq c) (fun j => wq c j * gfun (alphaOf a) j)).re := by
    rw [← Complex.re_ofReal_mul]; rfl
  rw [← this, hre]
  field_simp
  ring

end CliffordOrbit
