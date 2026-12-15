import PC2675RadialKernel
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal CompactlySupported

namespace PC2675Fluctuation
noncomputable section

def radialAverage (r : ℝ) (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  (radialNormalizer r)⁻¹ * (∫ w, f (z+w)*radialKernel r w ∂(volume : Measure ℂ))

theorem measurable_radialAverage (r : ℝ) (hr : 0 < r) {f : ℂ → ℝ} (hf : Continuous f) :
    Measurable (radialAverage r f) := by
  have hl : Measurable (fun p : ℂ × ℂ => f (p.1+p.2)*radialKernel r p.2) :=
    (hf.measurable.comp (measurable_fst.add measurable_snd)).mul
      ((radialKernel_continuous r hr).measurable.comp measurable_snd)
  exact measurable_const.mul hl.stronglyMeasurable.integral_prod_right'.measurable

theorem radial_integrand_integrable (r : ℝ) (hr : 0 < r) {f : ℂ → ℝ} (hf : Continuous f) (z : ℂ) :
    Integrable (fun w => f (z+w)*radialKernel r w) (volume : Measure ℂ) := by
  have hC : Continuous (fun w : ℂ => f (z+w)*radialKernel r w) :=
    (hf.comp ((continuous_const : Continuous (fun _ : ℂ => z)).add continuous_id)).mul
      (radialKernel_continuous r hr)
  apply hC.integrable_of_hasCompactSupport
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℂ) (2*r)) ?_
  intro w hw
  change f (z+w)*radialKernel r w ≠ 0 at hw
  rw [mem_closedBall, dist_zero_right]
  exact (lt_of_not_ge (fun hh => right_ne_zero_of_mul hw (radialKernel_zero_of_ge hh hr))).le

theorem norm_radialAverage_sub_le (r : ℝ) (hr : 0 < r) {f : ℂ → ℝ} (hf : Continuous f)
    (z : ℂ) (ε : ℝ) (hε : 0 ≤ ε)
    (hnear : ∀ w : ℂ, ‖w‖ ≤ 2*r → ‖f (z+w)-f z‖ ≤ ε) :
    ‖radialAverage r f z - f z‖ ≤ ε := by
  let K := radialNormalizer r
  have hK : 0 < K := radialNormalizer_pos r hr
  have hk : Integrable (radialKernel r) (volume : Measure ℂ) :=
    (radialKernel_continuous r hr).integrable_of_hasCompactSupport (radialKernel_hasCompactSupport r hr)
  have hi := radial_integrand_integrable r hr hf z
  let F : ℂ → ℝ := fun w => (f (z+w)-f z)*radialKernel r w
  have hI : (∫ w, F w ∂(volume : Measure ℂ)) =
      (∫ w, f (z+w)*radialKernel r w ∂(volume : Measure ℂ)) - f z*K := by
    simp only [F, sub_mul, K, radialNormalizer]
    rw [integral_sub hi (hk.const_mul _), integral_const_mul]
  have hN : (∫ w, ε*radialKernel r w ∂(volume : Measure ℂ)) = ε*K :=
    integral_const_mul ε (radialKernel r)
  have hb : ‖∫ w, F w ∂(volume : Measure ℂ)‖ ≤ ε*K := by
    rw [← hN]
    refine norm_integral_le_of_norm_le (hk.const_mul _) (ae_of_all _ (fun w => ?_))
    by_cases hw : ‖w‖ ≤ 2*r
    · change ‖(f (z+w)-f z)*radialKernel r w‖ ≤ ε*radialKernel r w
      rw [norm_mul, Real.norm_eq_abs (radialKernel r w), abs_of_nonneg (radialKernel_nonneg r hr w)]
      exact mul_le_mul_of_nonneg_right (hnear w hw) (radialKernel_nonneg r hr w)
    · simp [F,radialKernel_zero_of_ge (le_of_not_ge hw) hr]
  have he : radialAverage r f z-f z = K⁻¹*(∫ w, F w ∂(volume : Measure ℂ)) := by
    rw [hI]
    change K⁻¹*(∫ w, f (z+w)*radialKernel r w ∂(volume : Measure ℂ))-f z = _
    field_simp [hK.ne']
  rw [he, norm_mul, Real.norm_eq_abs (K⁻¹), abs_of_pos (inv_pos.mpr hK)]
  exact (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hK.le)).trans_eq (by
    rw [mul_comm ε K, ← mul_assoc, inv_mul_cancel₀ hK.ne', one_mul])

theorem radialAverage_uniform_approx (f : ℂ →C_c ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ r > 0, ∀ z, ‖radialAverage r f z-f z‖ ≤ ε := by
  have hUC := f.hasCompactSupport.uniformContinuous_of_continuous f.continuous
  obtain ⟨d,hd,hD⟩ := Metric.uniformContinuous_iff.1 hUC ε hε
  refine ⟨d/3, by positivity, fun z => ?_⟩
  apply norm_radialAverage_sub_le (d/3) (by positivity) f.continuous z ε hε.le
  intro w hw
  have hDist : dist (z+w) z < d := by
    rw [dist_eq_norm, add_sub_cancel_left]
    linarith only [hw,hd]
  exact (by simpa only [dist_eq_norm] using hD hDist :
    ‖f (z+w)-f z‖ < ε).le

theorem radialAverage_integral_error {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (f : ℂ →C_c ℝ) {r ε : ℝ} (hr : 0 < r) (hε : 0 ≤ ε)
    (h : ∀ z, ‖radialAverage r f z-f z‖ ≤ ε) :
    ‖(∫ z, radialAverage r f z ∂μ) - ∫ z, f z ∂μ‖ ≤ ε := by
  have hB := ((f.integrable (μ := μ)).norm.add (integrable_const ε))
  have hI : Integrable (radialAverage r f) μ := by
    refine hB.mono' (measurable_radialAverage r hr f.continuous).aestronglyMeasurable
      (ae_of_all _ (fun z => ?_))
    change ‖radialAverage r f z‖ ≤ ‖f z‖+ε
    have hNorm := norm_add_le (radialAverage r f z-f z) (f z)
    rw [sub_add_cancel] at hNorm
    linarith only [hNorm,h z]
  rw [← integral_sub hI f.integrable]
  exact (norm_integral_le_of_norm_le_const (ae_of_all _ h)).trans_eq (by simp)

/-- Compactly supported probability measures with equal logarithmic potential a.e.
coincide. No distributional Laplacian or π-system of balls is needed. -/
theorem measure_eq_of_logPotential_ae_eq (μ ν : Measure ℂ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (R : ℝ)
    (hμ : ∀ᵐ z ∂μ, ‖z‖ ≤ R) (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ R)
    (h : logPotential μ =ᵐ[volume] logPotential ν) : μ = ν := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  let Iμ := ∫ z, f z ∂μ
  let Iν := ∫ z, f z ∂ν
  by_contra hn
  have hD : 0 < ‖Iμ-Iν‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  let ε := ‖Iμ-Iν‖/3
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨r,hr,hU⟩ := radialAverage_uniform_approx f ε hε
  let C := ∫ z, radialAverage r f z ∂μ
  have hEq : C = ∫ z, radialAverage r f z ∂ν := by
    dsimp only [C, radialAverage]
    rw [integral_const_mul, integral_const_mul,
      radial_test_convolution_integral_eq μ ν r R hr hμ hν h f]
  have hOne : ‖C-Iμ‖ ≤ ε := radialAverage_integral_error f hr hε.le hU
  have hTwo : ‖C-Iν‖ ≤ ε := by
    rw [hEq]
    exact radialAverage_integral_error f hr hε.le hU
  have h3 : ‖Iμ-Iν‖ ≤ ‖C-Iμ‖+‖C-Iν‖ := by
    rw [norm_sub_rev C Iμ, ← sub_add_sub_cancel Iμ C Iν]
    exact norm_add_le _ _
  dsimp only [ε] at hOne hTwo
  linarith only [hD,hOne,hTwo,h3]

#print axioms measure_eq_of_logPotential_ae_eq

end
end PC2675Fluctuation

