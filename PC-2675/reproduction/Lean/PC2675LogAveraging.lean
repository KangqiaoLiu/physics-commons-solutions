import PC2675RootReal
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FunProp

open Filter MeasureTheory Set
open scoped ENNReal

namespace PC2675Averaging
noncomputable section

/-- Definitionally the same measure as the frozen PC-2675 one-site law. -/
def uniformReal : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • volume.restrict (Icc (-1 : ℝ) 1)

instance : IsProbabilityMeasure uniformReal := by
  constructor
  rw [uniformReal, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

instance : NullSingletonClass uniformReal := by
  constructor
  intro x
  rw [uniformReal, Measure.smul_apply, smul_eq_mul]
  simp

theorem uniformReal_ae_mem : ∀ᵐ x ∂uniformReal, x ∈ Icc (-1 : ℝ) 1 :=
  Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _

theorem integral_uniformReal (f : ℝ → ℝ) :
    (∫ x, f x ∂uniformReal) = (∫ x in (-1 : ℝ)..1, f x) / 2 := by
  rw [uniformReal, integral_smul_measure, integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  norm_num [ENNReal.toReal_inv, smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem integrable_uniformReal_of_intervalIntegrable {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-1) 1) : Integrable f uniformReal := by
  have hIcc := (intervalIntegrable_iff_integrableOn_Icc_of_le
    (by norm_num : (-1 : ℝ) ≤ 1)).mp hf
  exact hIcc.smul_measure (by simp)

theorem complex_log_distance_integrable (z : ℂ) :
    IntervalIntegrable (fun x : ℝ => Real.log ‖(x : ℂ)-z‖) volume (-1) 1 := by
  by_cases hz : z.im=0
  · have hRe : z=(z.re:ℂ) := Complex.ext (by simp) (by simpa using hz)
    have hx (x : ℝ) : Real.log ‖(x : ℂ)-z‖ = Real.log (x-z.re) := by
      conv_lhs => rw [hRe]
      simp only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Real.log_abs]
    simpa only [hx] using shifted_real_log_integrable z.re
  · apply Continuous.intervalIntegrable
    apply Continuous.log
    · fun_prop
    · intro x h
      have hh : (x : ℂ)-z=0 := norm_eq_zero.mp h
      exact hz (by simpa using (congrArg Complex.im (sub_eq_zero.mp hh)).symm)

theorem complex_root_ne_zero_ae (μ : Measure ℝ) [NullSingletonClass μ] (z : ℂ) :
    ∀ᵐ x : ℝ ∂μ, (x : ℂ)-z ≠ 0 := by
  filter_upwards [μ.ae_ne z.re] with x hx
  intro h
  exact hx (by simpa using congrArg Complex.re (sub_eq_zero.mp h))

/-- Projecting a complex root to the real axis can only decrease its logarithmic average. -/
theorem complex_uniform_log_lower (z : ℂ) :
    -2 ≤ ∫ x in (-1 : ℝ)..1, Real.log ‖(x : ℂ)-z‖ := by
  refine (real_uniform_log_lower z.re).trans
    (intervalIntegral.integral_mono_ae (by norm_num)
      (shifted_real_log_integrable z.re) (complex_log_distance_integrable z) ?_)
  filter_upwards [((volume : Measure ℝ).ae_ne z.re)] with x hx
  change Real.log (x-z.re) ≤ Real.log ‖(x:ℂ)-z‖
  rw [← Real.log_abs (x-z.re)]
  apply Real.log_le_log (abs_pos.mpr (sub_ne_zero.mpr hx))
  simpa only [Complex.sub_re, Complex.ofReal_re] using Complex.abs_re_le_norm ((x:ℂ)-z)

private theorem affine_log_eq_ae (c z : ℂ) (hc : c ≠ 0) :
    (fun x : ℝ => Real.log ‖c*((x : ℂ)-z)‖) =ᵐ[volume]
      (fun x => Real.log ‖c‖ + Real.log ‖(x : ℂ)-z‖) := by
  filter_upwards [complex_root_ne_zero_ae volume z] with x hx
  exact (congrArg Real.log (norm_mul c ((x:ℂ)-z))).trans
    (Real.log_mul (norm_ne_zero_iff.mpr hc) (norm_ne_zero_iff.mpr hx))

theorem complex_affine_uniform_log_integrable (c z : ℂ) (hc : c ≠ 0) :
    Integrable (fun x : ℝ => Real.log ‖c*((x : ℂ)-z)‖) uniformReal := by
  apply integrable_uniformReal_of_intervalIntegrable
  exact (intervalIntegrable_const.add (complex_log_distance_integrable z)).congr_ae
    (ae_restrict_of_ae (affine_log_eq_ae c z hc).symm)

/-- Averaging the onsite fluctuation loses at most one from the logarithm of its slope. -/
theorem complex_affine_uniform_log_lower (c z : ℂ) (hc : c ≠ 0) :
    Real.log ‖c‖ - 1 ≤ ∫ x : ℝ, Real.log ‖c*((x : ℂ)-z)‖ ∂uniformReal := by
  have heq : ∀ᵐ x : ℝ ∂volume, x ∈ uIoc (-1 : ℝ) 1 →
      Real.log ‖c*((x : ℂ)-z)‖ = Real.log ‖c‖ + Real.log ‖(x:ℂ)-z‖ :=
    (affine_log_eq_ae c z hc).mono fun _ hx _ => hx
  rw [integral_uniformReal, intervalIntegral.integral_congr_ae heq,
      intervalIntegral.integral_add intervalIntegrable_const (complex_log_distance_integrable z),
      intervalIntegral.integral_const]
  norm_num [smul_eq_mul]
  linarith only [complex_uniform_log_lower z]

#print axioms uniformReal_ae_mem
#print axioms real_uniform_log_lower
#print axioms complex_uniform_log_lower
#print axioms complex_affine_uniform_log_integrable
#print axioms complex_affine_uniform_log_lower

end
end PC2675Averaging
