import Std
open Lean.Grind OrderedRing Field.IsOrdered
namespace Clifford
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

def Works (e C m d t : K) : Prop :=
  0 < t ∧ e + C*t^2 < m*t ∧ C*t < d

theorem constructRadius {e C m d h : K}
    (he : 0 < e) (hm : h < m) (hd : h ≤ d)
    (gap : C*e < h*(m-h)) :
    Works e C m d (e/(m-h)) := by
  have hp : 0 < m-h := by grind
  let t := e/(m-h)
  have ht : 0 < t := by
    unfold t
    rw [Field.div_eq_mul_inv]
    exact mul_pos he (inv_pos_iff.mpr hp)
  have eq : t*(m-h) = e := by
    unfold t
    rw [Field.div_eq_mul_inv]
    have hi := Field.mul_inv_cancel (a := m-h) (by grind)
    grind
  have cut : C*t < h := by
    apply (mul_lt_mul_iff_of_pos_right hp).mp
    rw [Semiring.mul_assoc, eq]
    exact gap
  have aux := mul_lt_mul_of_pos_right cut ht
  change Works e C m d t
  unfold Works
  grind

theorem exactThreshold {e C m d h : K}
    (he : 0 < e) (hc : 0 < C) (hm : h < m) (hd : h ≤ d)
    (half : h+h ≤ m) (active : h = d ∨ h+h = m) :
    (∃ t, Works e C m d t) ↔ C*e < h*(m-h) := by
  constructor
  · rintro ⟨t, _, ht, htd⟩
    have a := mul_lt_mul_of_pos_left ht hc
    rcases active with h1 | h2
    · have b := mul_nonneg (a := h-C*t) (b := m-h-C*t) (by grind) (by grind)
      grind
    · have b := sq_nonneg (a := h-C*t)
      have c := congrArg (fun x => x*(C*t-h)) h2
      grind
  · intro gap
    exact ⟨_, constructRadius he hm hd gap⟩

-- T is the maximum admissible squared radius. h = min(d, m/2, C*T).
theorem cappedThreshold {e C m d h T : K}
    (he : 0 < e) (hc : 0 < C) (hm : h < m) (hd : h ≤ d)
    (half : h+h ≤ m) (cap : h ≤ C*T)
    (active : h = d ∨ h+h = m ∨ h = C*T) :
    (∃ t, t ≤ T ∧ Works e C m d t) ↔ C*e < h*(m-h) := by
  constructor
  · rintro ⟨t, hT, hw⟩
    by_cases edge : h = C*T
    · obtain ⟨_, ht, _⟩ := hw
      have a := mul_lt_mul_of_pos_left ht hc
      have c := (mul_le_mul_iff_of_pos_left hc).mpr hT
      have b := mul_nonneg (a := h-C*t) (b := m-h-C*t) (by grind) (by grind)
      grind
    · exact (exactThreshold he hc hm hd half (by grind)).mp ⟨t,hw⟩
  · intro gap
    have hw := constructRadius he hm hd gap
    have cut := (constructRadius he hm (d := h) (by grind) gap).2.2
    refine ⟨_, ?_, hw⟩
    apply (mul_le_mul_iff_of_pos_left hc).mp
    grind

-- Old t = 2e/m = 3/10 violates the side test. New t = 1/5 works.
example : Works (3/20 : Rat) 1 1 (1/4) (1/5) ∧
    ¬ Works (3/20 : Rat) 1 1 (1/4) (3/10) := by
  unfold Works
  decide +kernel

end Clifford
#print axioms Clifford.constructRadius
#print axioms Clifford.exactThreshold
#print axioms Clifford.cappedThreshold
