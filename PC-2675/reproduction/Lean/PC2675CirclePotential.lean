import PC2675SpectralPotential
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

open Filter MeasureTheory Complex Set Real
open scoped Interval Topology ENNReal

namespace PC2675Fluctuation
noncomputable section

def angleLength : ℝ := 2 * Real.pi
def angleMeasure : Measure ℝ := volume.restrict (Ioc 0 angleLength)

theorem angleLength_pos : 0 < angleLength := mul_pos (by norm_num) Real.pi_pos
instance : IsFiniteMeasure angleMeasure := by
  unfold angleMeasure
  infer_instance

theorem angleMeasure_mass : angleMeasure.real univ = angleLength := by
  unfold angleMeasure Measure.real
  rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal angleLength_pos.le]

theorem circle_log_clip (c z : ℂ) (r : ℝ) (hr : 0 < r) :
    Real.circleAverage (fun w => Real.log ‖w-z‖) c r = Real.log (max r ‖c-z‖) := by
  rw [circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hr.ne']
  rw [Real.posLog_eq_log_max_one (mul_nonneg (inv_nonneg.mpr hr.le) (norm_nonneg _))]
  rw [← Real.log_mul hr.ne' (by positivity : max 1 (r⁻¹*‖c-z‖) ≠ 0)]
  congr 1
  rw [mul_max_of_nonneg _ _ hr.le, mul_one, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

theorem angleLog_integrable (c z : ℂ) (r : ℝ) :
    Integrable (fun θ => Real.log ‖circleMap c r θ-z‖) angleMeasure :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le angleLength_pos.le).1
    (circleIntegrable_log_norm_sub_const (c := c) (a := z) r)

theorem angleLog_integral (c z : ℂ) (r : ℝ) (hr : 0 < r) :
    (∫ θ, Real.log ‖circleMap c r θ-z‖ ∂angleMeasure) =
      angleLength * Real.log (max r ‖c-z‖) := by
  have h := circle_log_clip c z r hr
  rw [Real.circleAverage_def] at h
  change angleLength⁻¹ • (∫ θ in 0..angleLength, Real.log ‖circleMap c r θ-z‖) = _ at h
  rw [intervalIntegral.integral_of_le angleLength_pos.le, smul_eq_mul] at h
  change angleLength⁻¹ * (∫ θ, Real.log ‖circleMap c r θ-z‖ ∂angleMeasure) =
    Real.log (max r ‖c-z‖) at h
  calc
    _ = angleLength * (angleLength⁻¹ * ∫ θ, Real.log ‖circleMap c r θ-z‖ ∂angleMeasure) := by
      rw [← mul_assoc, mul_inv_cancel₀ angleLength_pos.ne', one_mul]
    _ = _ := congrArg (angleLength * ·) h

theorem angleLog_upper (c z : ℂ) (θ r R : ℝ) (hr : 0 < r) (hR : ‖z‖ ≤ R) :
    Real.log ‖circleMap c r θ-z‖ ≤ Real.log (max 1 (‖c‖+r+R)) := by
  have hs : ‖circleMap c r θ‖ ≤ ‖c‖+r := by
    have h := norm_add_le c (circleMap 0 r θ)
    rw [norm_circleMap_zero, abs_of_pos hr] at h
    simpa only [circleMap, zero_add] using h
  have h := (norm_sub_le (circleMap c r θ) z).trans (add_le_add hs hR)
  by_cases hz : circleMap c r θ-z = 0
  · simpa only [hz, norm_zero, Real.log_zero] using Real.log_nonneg (le_max_left 1 (‖c‖+r+R))
  · exact Real.log_le_log (norm_pos_iff.mpr hz) (h.trans (le_max_right _ _))

theorem angleLog_prod_integrable (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (c : ℂ) (r R : ℝ) (hr : 0 < r) (hμ : ∀ᵐ z ∂μ, ‖z‖ ≤ R) :
    Integrable (fun p : ℂ × ℝ => Real.log ‖circleMap c r p.2-p.1‖)
      (μ.prod angleMeasure) := by
  let f : ℂ × ℝ → ℝ := fun p => Real.log ‖circleMap c r p.2-p.1‖
  let C := Real.log (max 1 (‖c‖+r+R))
  have hC : 0 ≤ C := Real.log_nonneg (le_max_left _ _)
  have hf : Measurable f := Real.measurable_log.comp
    ((((continuous_circleMap c r).measurable.comp measurable_snd).sub measurable_fst).norm)
  apply (integrable_prod_iff hf.aestronglyMeasurable).2
  refine ⟨ae_of_all _ (fun z => angleLog_integrable c z r), ?_⟩
  refine (integrable_const (angleLength*(2*C-Real.log r))).mono_nonneg
    hf.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    (ae_of_all _ (fun _ => integral_nonneg (fun _ => norm_nonneg _))) ?_
  filter_upwards [hμ] with z hz
  have hI := angleLog_integrable c z r
  have hK : Integrable (fun θ => 2*C-f (z,θ)) angleMeasure := (integrable_const _).sub hI
  calc
    (∫ θ, ‖f (z,θ)‖ ∂angleMeasure) ≤ ∫ θ, 2*C-f (z,θ) ∂angleMeasure := by
      refine integral_mono hI.norm hK (fun θ => ?_)
      rw [Real.norm_eq_abs]
      have hB : f (z,θ) ≤ C := angleLog_upper c z θ r R hr hz
      exact abs_le.mpr ⟨by linarith only [hC], by linarith only [hB]⟩
    _ = angleLength*(2*C-Real.log (max r ‖c-z‖)) := by
      rw [integral_sub (integrable_const (2*C)) hI, integral_const, angleMeasure_mass, smul_eq_mul]
      change angleLength*(2*C) - (∫ θ, Real.log ‖circleMap c r θ-z‖ ∂angleMeasure) = _
      rw [angleLog_integral c z r hr]
      ring
    _ ≤ angleLength*(2*C-Real.log r) := mul_le_mul_of_nonneg_left
      (sub_le_sub_left (Real.log_le_log hr (le_max_left _ _)) _) angleLength_pos.le

def clippedPotential (μ : Measure ℂ) (r : ℝ) (c : ℂ) : ℝ :=
  ∫ z, Real.log (max r ‖c-z‖) ∂μ

theorem angleAverage_potential_eq_clipped (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (c : ℂ) (r R : ℝ) (hr : 0 < r) (hμ : ∀ᵐ z ∂μ, ‖z‖ ≤ R) :
    angleLength⁻¹ * (∫ θ, logPotential μ (circleMap c r θ) ∂angleMeasure) =
      clippedPotential μ r c := by
  have hF := angleLog_prod_integrable μ c r R hr hμ
  unfold logPotential clippedPotential
  rw [← integral_integral_swap (f := fun z θ => Real.log ‖circleMap c r θ-z‖) hF]
  simp only [angleLog_integral c _ r hr, integral_const_mul, ← mul_assoc,
    inv_mul_cancel₀ angleLength_pos.ne', one_mul]

theorem measurable_logPotential (μ : Measure ℂ) [SFinite μ] : Measurable (logPotential μ) := by
  have hf : Measurable (fun p : ℂ × ℂ => Real.log ‖p.1-p.2‖) :=
    Real.measurable_log.comp ((measurable_fst.sub measurable_snd).norm)
  exact hf.stronglyMeasurable.integral_prod_right'.measurable

/-- Translation invariance and Fubini, not polar change of coordinates, let us use
each fixed radius. Compact support only enters the legitimate angular integration. -/
theorem clippedPotential_ae_eq_of_logPotential_ae_eq (μ ν : Measure ℂ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (r R : ℝ) (hr : 0 < r)
    (hμ : ∀ᵐ z ∂μ, ‖z‖ ≤ R) (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ R)
    (h : logPotential μ =ᵐ[volume] logPotential ν) :
    clippedPotential μ r =ᵐ[volume] clippedPotential ν r := by
  let T := fun p : ℝ × ℂ => circleMap p.2 r p.1
  have hTe : T = fun p => p.2 + circleMap 0 r p.1 := by
    funext p
    simp only [T, circleMap, zero_add]
  have hT : Measurable T := by
    rw [hTe]
    exact measurable_snd.add ((continuous_circleMap 0 r).measurable.comp measurable_fst)
  have hm : MeasurableSet {p | logPotential μ (T p) = logPotential ν (T p)} :=
    measurableSet_eq_fun ((measurable_logPotential μ).comp hT) ((measurable_logPotential ν).comp hT)
  have hθ : ∀ᵐ θ ∂angleMeasure, ∀ᵐ c ∂(volume : Measure ℂ),
      logPotential μ (T (θ,c)) = logPotential ν (T (θ,c)) := by
    refine ae_of_all _ (fun θ => ?_)
    simpa only [hTe] using (measurePreserving_add_right (volume : Measure ℂ)
      (circleMap 0 r θ)).quasiMeasurePreserving.ae h
  have hc := (Measure.ae_ae_comm hm).1 hθ
  filter_upwards [hc] with c hc
  rw [← angleAverage_potential_eq_clipped μ c r R hr hμ,
    ← angleAverage_potential_eq_clipped ν c r R hr hν,
    integral_congr_ae hc]

#print axioms angleAverage_potential_eq_clipped
#print axioms clippedPotential_ae_eq_of_logPotential_ae_eq

end
end PC2675Fluctuation
