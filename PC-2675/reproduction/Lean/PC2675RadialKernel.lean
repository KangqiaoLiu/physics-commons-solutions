import PC2675CirclePotential
import Mathlib.MeasureTheory.Integral.CompactlySupported

open Filter MeasureTheory Metric Set Complex
open scoped Topology ENNReal CompactlySupported

namespace PC2675Fluctuation
noncomputable section

def radialKernel (r : ℝ) (w : ℂ) : ℝ :=
  Real.log (max (2*r) ‖w‖)-Real.log (max r ‖w‖)

theorem continuous_clippedLog (r : ℝ) (hr : 0 < r) :
    Continuous (fun w : ℂ => Real.log (max r ‖w‖)) :=
  (continuous_const.max continuous_norm).log (fun w => (hr.trans_le (le_max_left _ _)).ne')

theorem radialKernel_continuous (r : ℝ) (hr : 0 < r) : Continuous (radialKernel r) :=
  (continuous_clippedLog (2*r) (by positivity)).sub (continuous_clippedLog r hr)

theorem radialKernel_nonneg (r : ℝ) (hr : 0 < r) (w : ℂ) : 0 ≤ radialKernel r w :=
  sub_nonneg.mpr (Real.log_le_log (hr.trans_le (le_max_left _ _))
    (max_le_max (by linarith only [hr]) le_rfl))

theorem radialKernel_zero_of_ge {r : ℝ} {w : ℂ} (hw : 2*r ≤ ‖w‖) (hr : 0 < r) :
    radialKernel r w = 0 := by
  have hw' : r ≤ ‖w‖ := (show r ≤ 2*r by linarith only [hr]).trans hw
  simp only [radialKernel, max_eq_right hw, max_eq_right hw', sub_self]

theorem radialKernel_hasCompactSupport (r : ℝ) (hr : 0 < r) : HasCompactSupport (radialKernel r) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℂ) (2*r)) ?_
  intro w hw
  change radialKernel r w ≠ 0 at hw
  rw [mem_closedBall, dist_zero_right]
  exact (lt_of_not_ge (fun h => hw (radialKernel_zero_of_ge h hr))).le

theorem radialKernel_zero_value (r : ℝ) (hr : 0 < r) : radialKernel r 0 = Real.log 2 := by
  have hD : 0 < 2*r := by positivity
  simp only [radialKernel, norm_zero, max_eq_left hr.le, max_eq_left hD.le,
    Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hr.ne', add_sub_cancel_right]

def radialNormalizer (r : ℝ) : ℝ := ∫ w, radialKernel r w ∂(volume : Measure ℂ)

theorem radialNormalizer_pos (r : ℝ) (hr : 0 < r) : 0 < radialNormalizer r :=
  (radialKernel_continuous r hr).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (radialKernel_hasCompactSupport r hr) (radialKernel_nonneg r hr)
    (x := (0:ℂ)) (by rw [radialKernel_zero_value r hr]; exact (Real.log_pos (by norm_num)).ne')

theorem clippedLog_integrable (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (c : ℂ) (r R : ℝ) (hr : 0 < r) (hμ : ∀ᵐ z ∂μ, ‖z‖ ≤ R) :
    Integrable (fun z => Real.log (max r ‖c-z‖)) μ := by
  have hM : μ.restrict (closedBall 0 R) = μ :=
    Measure.restrict_eq_self_of_ae_mem (hμ.mono (fun z hz => by
      simpa only [mem_closedBall, dist_zero_right] using hz))
  have hC : Continuous (fun z : ℂ => Real.log (max r ‖c-z‖)) :=
    (continuous_clippedLog r hr).comp ((continuous_const : Continuous (fun _ : ℂ => c)).sub continuous_id)
  have h := hC.continuousOn.integrableOn_compact (μ := μ) (isCompact_closedBall (0:ℂ) R)
  rwa [IntegrableOn,hM] at h

theorem radial_convolution_ae_eq_of_potential (μ ν : Measure ℂ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (r R : ℝ) (hr : 0 < r)
    (hμ : ∀ᵐ z ∂μ, ‖z‖ ≤ R) (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ R)
    (h : logPotential μ =ᵐ[volume] logPotential ν) :
    (fun c => ∫ z, radialKernel r (c-z) ∂μ) =ᵐ[volume]
      (fun c => ∫ z, radialKernel r (c-z) ∂ν) := by
  have hr2 : 0 < 2*r := by positivity
  filter_upwards [clippedPotential_ae_eq_of_logPotential_ae_eq μ ν r R hr hμ hν h,
    clippedPotential_ae_eq_of_logPotential_ae_eq μ ν (2*r) R hr2 hμ hν h] with c h1 h2
  change (∫ z, radialKernel r (c-z) ∂μ) = ∫ z, radialKernel r (c-z) ∂ν
  unfold radialKernel
  rw [integral_sub (clippedLog_integrable μ c (2*r) R hr2 hμ)
      (clippedLog_integrable μ c r R hr hμ),
    integral_sub (clippedLog_integrable ν c (2*r) R hr2 hν)
      (clippedLog_integrable ν c r R hr hν)]
  change clippedPotential μ (2*r) c - clippedPotential μ r c =
    clippedPotential ν (2*r) c - clippedPotential ν r c
  rw [h1,h2]

theorem radial_test_product_compact (f : C_c(ℂ,ℝ)) (r : ℝ) (hr : 0 < r) :
    HasCompactSupport (fun p : ℂ × ℂ => f p.1 * radialKernel r (p.1-p.2)) := by
  have ht : IsCompact (tsupport (f : ℂ → ℝ)) := f.hasCompactSupport
  obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp ht.isBounded
  refine HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0:ℂ) C).prod (isCompact_closedBall (0:ℂ) (C+2*r))) ?_
  intro p hp
  have hp' : f p.1 * radialKernel r (p.1-p.2) ≠ 0 := hp
  have h1 : ‖p.1‖ ≤ C := hC _ (subset_tsupport _ (left_ne_zero_of_mul hp'))
  have h2 : ‖p.1-p.2‖ < 2*r := lt_of_not_ge
    (fun hh => right_ne_zero_of_mul hp' (radialKernel_zero_of_ge hh hr))
  have h3 : ‖p.2‖ ≤ ‖p.1‖+‖p.1-p.2‖ := by
    conv_lhs => rw [show p.2 = p.1-(p.1-p.2) by abel]
    exact norm_sub_le _ _
  change p.1 ∈ closedBall 0 C ∧ p.2 ∈ closedBall 0 (C+2*r)
  simp only [mem_closedBall, dist_zero_right]
  exact ⟨h1, by linarith only [h1,h2,h3]⟩

theorem radial_test_convolution_integral_eq (μ ν : Measure ℂ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (r R : ℝ) (hr : 0 < r)
    (hμ : ∀ᵐ z ∂μ, ‖z‖ ≤ R) (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ R)
    (h : logPotential μ =ᵐ[volume] logPotential ν) (f : C_c(ℂ,ℝ)) :
    (∫ z, (∫ y, f (z+y) * radialKernel r y ∂(volume : Measure ℂ)) ∂μ) =
      ∫ z, (∫ y, f (z+y) * radialKernel r y ∂(volume : Measure ℂ)) ∂ν := by
  let g := fun c z => f c * radialKernel r (c-z)
  have hg : Continuous (Function.uncurry g) :=
    (f.continuous.comp continuous_fst).mul ((radialKernel_continuous r hr).comp
      (continuous_fst.sub continuous_snd))
  have hgc : HasCompactSupport (Function.uncurry g) := radial_test_product_compact f r hr
  have hshift (z : ℂ) :
      (∫ y, f (z+y)*radialKernel r y ∂(volume : Measure ℂ)) =
        ∫ c, g c z ∂(volume : Measure ℂ) := by
    rw [← integral_add_right_eq_self (fun c => g c z) z]
    simp only [g, add_sub_cancel_right, add_sub_cancel_left, add_comm]
  simp_rw [hshift]
  rw [← integral_integral_swap_of_hasCompactSupport (μ := (volume : Measure ℂ)) (ν := μ) hg hgc,
    ← integral_integral_swap_of_hasCompactSupport (μ := (volume : Measure ℂ)) (ν := ν) hg hgc]
  apply integral_congr_ae
  filter_upwards [radial_convolution_ae_eq_of_potential μ ν r R hr hμ hν h] with c hc
  change (∫ z, f c * radialKernel r (c-z) ∂μ) = ∫ z, f c * radialKernel r (c-z) ∂ν
  rw [integral_const_mul, integral_const_mul]
  exact congrArg (f c * ·) hc

#print axioms radialNormalizer_pos
#print axioms radial_test_convolution_integral_eq

end
end PC2675Fluctuation
