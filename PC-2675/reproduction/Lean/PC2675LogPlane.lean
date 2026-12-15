import PC2675PotentialUnique
import Mathlib.Analysis.SpecialFunctions.PolarCoord

open Filter MeasureTheory Set Real Complex
open scoped ENNReal Topology

namespace PC2675Fluctuation
noncomputable section

def logLoss (τ : ℝ) (w : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal ‖Real.log (max τ ‖w‖) - Real.log ‖w‖‖

theorem measurable_logLoss (τ : ℝ) : Measurable (logLoss τ) :=
  ENNReal.measurable_ofReal.comp ((Real.measurable_log.comp
    (measurable_const.max continuous_norm.measurable)).sub
    (Real.measurable_log.comp continuous_norm.measurable)).norm

theorem weighted_logLoss_le {s τ : ℝ} (hs : 0 < s) (hτ : 0 < τ) (hst : s ≤ τ) :
    s*‖Real.log (max τ s)-Real.log s‖ ≤ τ := by
  have h : 0 ≤ Real.log τ-Real.log s := sub_nonneg.mpr (Real.log_le_log hs hst)
  rw [max_eq_left hst, Real.norm_eq_abs, abs_of_nonneg h, ← Real.log_div hτ.ne' hs.ne']
  have hLog := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hτ hs)) hs.le
  have hE : s*(τ/s - 1) = τ - s := by field_simp [hs.ne']
  rw [hE] at hLog
  exact hLog.trans (sub_le_self _ hs.le)

theorem lintegral_logLoss_le (τ : ℝ) (hτ : 0 < τ) :
    (∫⁻ w : ℂ, logLoss τ w) ≤ ENNReal.ofReal (2*Real.pi*τ^2) := by
  let P := Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi
  let D := Ioc (0:ℝ) τ ×ˢ Ioo (-Real.pi) Real.pi
  have hP : MeasurableSet P := measurableSet_Ioi.prod measurableSet_Ioo
  have hD : MeasurableSet D := measurableSet_Ioc.prod measurableSet_Ioo
  have hdom : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)).restrict P,
      ENNReal.ofReal p.1 • logLoss τ (Complex.polarCoord.symm p) ≤
        D.indicator (fun _ => ENNReal.ofReal τ) p := by
    filter_upwards [ae_restrict_mem hP] with p hp
    have hs : 0 < p.1 := hp.1
    rw [logLoss, Complex.norm_polarCoord_symm, abs_of_pos hs, smul_eq_mul,
      ← ENNReal.ofReal_mul hs.le]
    by_cases hst : p.1 ≤ τ
    · rw [indicator_of_mem (show p ∈ D from ⟨⟨hs,hst⟩,hp.2⟩)]
      exact ENNReal.ofReal_le_ofReal (weighted_logLoss_le hs hτ hst)
    · simp only [max_eq_right (le_of_not_ge hst), sub_self, norm_zero, mul_zero, ENNReal.ofReal_zero,
        zero_le]
  rw [← Complex.lintegral_comp_polarCoord_symm]
  change (∫⁻ p in P, ENNReal.ofReal p.1 • logLoss τ (Complex.polarCoord.symm p)) ≤ _
  calc
    _ ≤ ∫⁻ p in P, D.indicator (fun _ => ENNReal.ofReal τ) p := lintegral_mono_ae hdom
    _ ≤ ∫⁻ p : ℝ × ℝ, D.indicator (fun _ => ENNReal.ofReal τ) p :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := by
      rw [lintegral_indicator_const hD, show D = Ioc (0:ℝ) τ ×ˢ Ioo (-Real.pi) Real.pi from rfl,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioo, sub_zero,
        sub_neg_eq_add, ← ENNReal.ofReal_mul hτ.le, ← ENNReal.ofReal_mul hτ.le]
      congr 1
      ring

theorem lintegral_logLoss_shift (τ : ℝ) (z : ℂ) :
    (∫⁻ c : ℂ, logLoss τ (c-z)) = ∫⁻ c : ℂ, logLoss τ c := by
  simp only [sub_eq_add_neg]
  exact lintegral_add_right_eq_self (logLoss τ) (-z)

theorem lintegral_logLoss_over_measure (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (τ : ℝ) (hτ : 0 < τ) :
    (∫⁻ c : ℂ, ∫⁻ z, logLoss τ (c-z) ∂μ) ≤ ENNReal.ofReal (2*Real.pi*τ^2) := by
  have hm : Measurable (Function.uncurry (fun c z : ℂ => logLoss τ (c-z))) :=
    (measurable_logLoss τ).comp (measurable_fst.sub measurable_snd)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp_rw [lintegral_logLoss_shift]
  simpa using lintegral_logLoss_le τ hτ

#print axioms lintegral_logLoss_over_measure

end
end PC2675Fluctuation

