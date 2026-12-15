import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PC2675Averaging

private theorem mul_log_tangent (x : ℝ) (hx : 0 ≤ x) : x-1 ≤ x*Real.log x := by
  by_cases h : x=0
  · simp [h]
  · have hp : 0 < x := lt_of_le_of_ne hx (Ne.symm h)
    calc
      x-1 = x*(1-x⁻¹) := by field_simp [h] <;> ring
      _ ≤ x*Real.log x := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hp) hx

private theorem mul_log_gap_two (x : ℝ) (hx : 0 ≤ x) :
    x*Real.log x ≤ (x+2)*Real.log (x+2) := by
  have hxp : 1 ≤ x+2 := by linarith
  have hr := Real.log_nonneg hxp
  by_cases h : 1 ≤ x
  · have hpos : 0 < x := by linarith
    calc
      x*Real.log x ≤ x*Real.log (x+2) :=
        mul_le_mul_of_nonneg_left (Real.log_le_log hpos (by linarith)) hx
      _ ≤ (x+2)*Real.log (x+2) := mul_le_mul_of_nonneg_right (by linarith) hr
  · have hh : x ≤ 1 := (lt_of_not_ge h).le
    exact (mul_nonpos_of_nonneg_of_nonpos hx (Real.log_nonpos hx hh)).trans
      (mul_nonneg (by linarith) hr)

/-- The endpoint term in the exact integral of log |x-a| on [-1,1] never
    lowers the integral below -2, for every possible real root a. -/
theorem endpoint_log_difference_nonnegative (a : ℝ) :
    0 ≤ (1-a)*Real.log (1-a) - (-1-a)*Real.log (-1-a) := by
  by_cases hm : -1 ≤ a ∧ a ≤ 1
  · have h₁ := mul_log_tangent (1-a) (by linarith [hm.2])
    have h₂ := mul_log_tangent (1+a) (by linarith [hm.1])
    have he : (-1-a)*Real.log (-1-a) = -(1+a)*Real.log (1+a) := by
      rw [show -1-a=-(1+a) by ring, Real.log_neg_eq_log]
    rw [he, neg_mul, sub_neg_eq_add]
    linarith
  · by_cases ha : 1 ≤ a
    · rw [show 1-a = -(a-1) by ring, show -1-a = -(a+1) by ring,
        Real.log_neg_eq_log (a-1), Real.log_neg_eq_log (a+1)]
      have h := mul_log_gap_two (a-1) (by linarith)
      rw [show a-1+2=a+1 by ring] at h
      rw [neg_mul, neg_mul]
      linarith
    · have ha' : a ≤ -1 := by
        by_contra hn
        exact hm ⟨(lt_of_not_ge hn).le, (lt_of_not_ge ha).le⟩
      have h := mul_log_gap_two (-1-a) (by linarith)
      rw [show -1-a+2=1-a by ring] at h
      linarith

#print axioms endpoint_log_difference_nonnegative
end PC2675Averaging
