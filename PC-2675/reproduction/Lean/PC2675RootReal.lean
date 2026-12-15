import PC2675AveragingAlgebra
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory

namespace PC2675Averaging

/-- The integral of the logarithmic potential of a real root over the normalized disorder box
before dividing by its length. The logarithm's value at the isolated root is immaterial. -/
theorem real_uniform_log_lower (z : ℝ) :
    -2 ≤ ∫ x in (-1 : ℝ)..1, Real.log (x-z) := by
  rw [intervalIntegral.integral_comp_sub_right, integral_log]
  linarith only [endpoint_log_difference_nonnegative z]

theorem shifted_real_log_integrable (z : ℝ) :
    IntervalIntegrable (fun x => Real.log (x-z)) volume (-1) 1 := by
  have h : IntervalIntegrable Real.log volume (-1-z) (1-z) :=
    intervalIntegral.intervalIntegrable_log'
  simpa only [sub_add_cancel] using h.comp_sub_right z

#print axioms real_uniform_log_lower
#print axioms shifted_real_log_integrable
end PC2675Averaging
