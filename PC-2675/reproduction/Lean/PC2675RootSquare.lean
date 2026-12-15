import PC2675LogAveraging
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

open Filter MeasureTheory Set

namespace PC2675Averaging
noncomputable section

def invRoot (x : ℝ) : ℝ := |x|^(-(1/2:ℝ))

theorem invRoot_nonneg (x : ℝ) : 0 ≤ invRoot x := Real.rpow_nonneg (abs_nonneg x) _

theorem invRoot_interval : IntervalIntegrable invRoot volume (-3) 3 := by
  have h₀ : IntervalIntegrable (fun x : ℝ => x^(-(1/2:ℝ))) volume 0 3 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h₁ : IntervalIntegrable invRoot volume 0 3 := by
    apply h₀.congr_uIoo
    intro x hx
    rw [uIoo_of_le (by norm_num : (0:ℝ) ≤ 3)] at hx
    simp [invRoot, abs_of_pos hx.1]
  have h₂ : IntervalIntegrable invRoot volume 0 (-3) := by
    have h := (IntervalIntegrable.iff_comp_neg (a := (0:ℝ)) (b := 3) (f := invRoot)).mp h₁
    change IntervalIntegrable (fun x : ℝ => |x|^(-(1/2:ℝ))) volume 0 (-3)
    simpa only [neg_zero,invRoot,abs_neg] using h
  exact h₂.symm.trans h₁

def invRootMass : ℝ := (∫ x in (-3:ℝ)..3, invRoot x)/2

theorem invRootMass_nonneg : 0 ≤ invRootMass := by
  unfold invRootMass
  exact div_nonneg (intervalIntegral.integral_nonneg (by norm_num) (fun x _ => invRoot_nonneg x))
    (by norm_num)

theorem shiftedInvRoot_bound (t : ℝ) (ht : |t| ≤ 2) :
    Integrable (fun x => invRoot (x-t)) uniformReal ∧
      (∫ x, invRoot (x-t) ∂uniformReal) ≤ invRootMass := by
  obtain ⟨hl,hu⟩ := abs_le.mp ht
  have hSub : Ioc (-1-t) (1-t) ⊆ Ioc (-3 : ℝ) 3 :=
    Ioc_subset_Ioc (by linarith) (by linarith)
  have hab : -1-t ≤ 1-t := by linarith
  have hIntegrable : IntervalIntegrable invRoot volume (-1-t) (1-t) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (invRoot_interval.1.mono_set hSub)
  have hw : IntervalIntegrable (fun x => invRoot (x-t)) volume (-1) 1 := by
    simpa only [sub_add_cancel] using hIntegrable.comp_sub_right t
  refine ⟨integrable_uniformReal_of_intervalIntegrable hw, ?_⟩
  rw [integral_uniformReal, intervalIntegral.integral_comp_sub_right, invRootMass]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have hI : uIoc (-1-t) (1-t) ⊆ uIoc (-3:ℝ) 3 := by
    simpa only [uIoc_of_le hab, uIoc_of_le (by norm_num : (-3:ℝ) ≤ 3)] using hSub
  have hAbs := intervalIntegral.abs_integral_mono_interval hI
    (ae_of_all _ invRoot_nonneg) invRoot_interval
  have hN : 0 ≤ ∫ x in (-3:ℝ)..3, invRoot x :=
    intervalIntegral.integral_nonneg (by norm_num) (fun x _ => invRoot_nonneg x)
  rw [abs_of_nonneg hN] at hAbs
  exact (le_abs_self _).trans hAbs

/-- Elementary control of squared log singularities; exact evaluation of a squared-log
integral is unnecessary for the uniform variance bound. -/
theorem log_sq_le_invRoot {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) :
    (Real.log x)^2 ≤ 16*invRoot x := by
  let t := -Real.log x
  have ht : 0 ≤ t := neg_nonneg.mpr (Real.log_nonpos hx.le hx')
  have h : t ≤ 4*Real.exp (t/4) := by linarith [Real.add_one_le_exp (t/4)]
  calc
    (Real.log x)^2 = t^2 := by simp [t]
    _ ≤ (4*Real.exp (t/4))^2 := (sq_le_sq₀ ht (by positivity)).mpr h
    _ = 16*invRoot x := by
      rw [invRoot, abs_of_pos hx, Real.rpow_def_of_pos hx, mul_pow, ← Real.exp_nat_mul]
      norm_num
      congr 2
      dsimp [t]
      ring

def centeredRootLog (z : ℂ) (x : ℝ) : ℝ :=
  Real.log ‖(x:ℂ)-z‖ - Real.log (1+‖z‖)

def scalarRootSquareBound : ℝ := 2*(Real.log 3)^2+32*invRootMass

theorem measurable_centeredRootLog (z : ℂ) : Measurable (centeredRootLog z) := by
  have h : Continuous (fun x : ℝ => ‖(x:ℂ)-z‖) :=
    (Complex.continuous_ofReal.sub continuous_const).norm
  exact (Real.measurable_log.comp h.measurable).sub measurable_const

private theorem root_distance_upper (z : ℂ) {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    ‖(x:ℂ)-z‖ ≤ 1+‖z‖ := by
  have hA : ‖(x:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr hx
  exact (norm_sub_le _ _).trans (add_le_add_left hA _)

private theorem centeredRootLog_nonpos (z : ℂ) {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1)
    (hn : (x:ℂ)-z ≠ 0) : centeredRootLog z x ≤ 0 :=
  sub_nonpos.mpr (Real.log_le_log (norm_pos_iff.mpr hn) (root_distance_upper z hx))

theorem centeredRootLog_far_sq_le {z : ℂ} (hz : 2 ≤ ‖z‖) {x : ℝ}
    (hx : x ∈ Icc (-1:ℝ) 1) (hn : (x:ℂ)-z ≠ 0) :
    (centeredRootLog z x)^2 ≤ (Real.log 3)^2 := by
  have hA : ‖(x:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr hx
  have hD : ‖z‖ - 1 ≤ ‖(x:ℂ)-z‖ := by
    have h := norm_sub_norm_le z (x:ℂ)
    rw [norm_sub_rev] at h
    linarith
  have hscale : (1+‖z‖)/3 ≤ ‖(x:ℂ)-z‖ := by linarith
  have hlog := Real.log_le_log (by positivity : 0 < (1+‖z‖)/3) hscale
  rw [Real.log_div (by positivity) (by norm_num)] at hlog
  have hneg := neg_nonneg.mpr (centeredRootLog_nonpos z hx hn)
  have hB : -centeredRootLog z x ≤ Real.log 3 := by
    unfold centeredRootLog
    linarith
  rw [← neg_sq]
  exact (sq_le_sq₀ hneg (Real.log_nonneg (by norm_num))).mpr hB

theorem centeredRootLog_near_sq_le {z : ℂ} (hz : ‖z‖ ≤ 2) {x : ℝ}
    (hx : x ∈ Icc (-1:ℝ) 1) (hx' : x ≠ z.re) :
    (centeredRootLog z x)^2 ≤ 2*(Real.log 3)^2+32*invRoot (x-z.re) := by
  have hR : 0 < |x-z.re| := abs_pos.mpr (sub_ne_zero.mpr hx')
  have hD : |x-z.re| ≤ ‖(x:ℂ)-z‖ := by
    simpa only [Complex.sub_re,Complex.ofReal_re] using Complex.abs_re_le_norm ((x:ℂ)-z)
  have hn : (x:ℂ)-z ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (hR.trans_le hD))
  have h₀ := centeredRootLog_nonpos z hx hn
  have hlog₁ := Real.log_le_log hR hD
  have hlog₂ := Real.log_le_log (by positivity : 0 < 1+‖z‖) (show 1+‖z‖≤3 by linarith)
  have hg : -centeredRootLog z x ≤ Real.log 3-Real.log |x-z.re| := by
    unfold centeredRootLog
    linarith
  have hlog3 := Real.log_nonneg (by norm_num : (1:ℝ)≤3)
  by_cases hL : 1 ≤ |x-z.re|
  · have hA := Real.log_nonneg hL
    have hm : -centeredRootLog z x ≤ Real.log 3 := by linarith
    have hu := (sq_le_sq₀ (neg_nonneg.mpr h₀) hlog3).mpr hm
    rw [neg_sq] at hu
    nlinarith [invRoot_nonneg (x-z.re), sq_nonneg (Real.log 3)]
  · have hS : |x-z.re| ≤ 1 := (lt_of_not_ge hL).le
    have htarget : 0 ≤ Real.log 3-Real.log |x-z.re| :=
      sub_nonneg.mpr ((Real.log_nonpos hR.le hS).trans hlog3)
    have hu := (sq_le_sq₀ (neg_nonneg.mpr h₀) htarget).mpr hg
    rw [neg_sq] at hu
    have hh : (Real.log |x-z.re|)^2 ≤ 16*invRoot (x-z.re) := by
      simpa only [invRoot, abs_abs] using log_sq_le_invRoot hR hS
    nlinarith [sq_nonneg (Real.log 3+Real.log |x-z.re|)]

theorem centeredRootLog_L2 (z : ℂ) :
    Integrable (fun x => (centeredRootLog z x)^2) uniformReal ∧
    (∫ x, (centeredRootLog z x)^2 ∂uniformReal) ≤ scalarRootSquareBound := by
  have hf : Measurable (fun x => (centeredRootLog z x)^2) := (measurable_centeredRootLog z).pow_const _
  have hf₀ : ∀ᵐ x ∂uniformReal, 0 ≤ (centeredRootLog z x)^2 :=
    ae_of_all _ fun _ => sq_nonneg _
  by_cases hz : 2 ≤ ‖z‖
  · have hM : ∀ᵐ x ∂uniformReal, (centeredRootLog z x)^2 ≤ (Real.log 3)^2 := by
      filter_upwards [uniformReal_ae_mem, complex_root_ne_zero_ae uniformReal z] with x hB hN
      exact centeredRootLog_far_sq_le hz hB hN
    have hG : Integrable (fun _ : ℝ => (Real.log 3)^2) uniformReal := integrable_const _
    have hI := hG.mono_nonneg hf.aestronglyMeasurable hf₀ hM
    refine ⟨hI,(integral_mono_ae hI hG hM).trans ?_⟩
    simp only [integral_const,probReal_univ,one_smul]
    unfold scalarRootSquareBound
    nlinarith [invRootMass_nonneg, sq_nonneg (Real.log 3)]
  · have hz' : ‖z‖ ≤ 2 := (lt_of_not_ge hz).le
    obtain ⟨hg,hgB⟩ := shiftedInvRoot_bound z.re ((Complex.abs_re_le_norm z).trans hz')
    have hM : ∀ᵐ x ∂uniformReal, (centeredRootLog z x)^2 ≤ 2*(Real.log 3)^2+32*invRoot (x-z.re) := by
      filter_upwards [uniformReal_ae_mem, uniformReal.ae_ne z.re] with x hB hN
      exact centeredRootLog_near_sq_le hz' hB hN
    have hG : Integrable (fun x => 2*(Real.log 3)^2+32*invRoot (x-z.re)) uniformReal :=
      (integrable_const _).add (hg.const_mul _)
    have hI := hG.mono_nonneg hf.aestronglyMeasurable hf₀ hM
    refine ⟨hI,(integral_mono_ae hI hG hM).trans ?_⟩
    rw [integral_add (integrable_const _) (hg.const_mul _),
      integral_const_mul (32:ℝ) (fun x : ℝ => invRoot (x-z.re))]
    simp only [integral_const, probReal_univ, one_smul, scalarRootSquareBound]
    linarith only [hgB]

#print axioms shiftedInvRoot_bound
#print axioms log_sq_le_invRoot
#print axioms centeredRootLog_L2
end
end PC2675Averaging
