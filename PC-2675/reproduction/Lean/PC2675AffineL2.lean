import PC2675RootSquare
import Mathlib.Probability.Moments.Variance

open Filter MeasureTheory ProbabilityTheory

namespace PC2675Averaging
noncomputable section

def affineRootLog (c z : ℂ) (x : ℝ) : ℝ := Real.log ‖c*((x:ℂ)-z)‖
def affineRootCenter (c z : ℂ) : ℝ := Real.log ‖c‖ + Real.log (1+‖z‖)

theorem measurable_affineRootLog (c z : ℂ) : Measurable (affineRootLog c z) :=
  Real.measurable_log.comp
    ((continuous_const.mul (Complex.continuous_ofReal.sub continuous_const)).norm.measurable)

theorem affineRootCentered_eq_ae {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    (fun x => affineRootLog c z x - affineRootCenter c z) =ᵐ[uniformReal] centeredRootLog z := by
  filter_upwards [complex_root_ne_zero_ae uniformReal z] with x hx
  unfold affineRootLog affineRootCenter centeredRootLog
  rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hc) (norm_ne_zero_iff.mpr hx)]
  ring

theorem affineRootCentered_L2 {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    Integrable (fun x => (affineRootLog c z x - affineRootCenter c z)^2) uniformReal ∧
    (∫ x, (affineRootLog c z x - affineRootCenter c z)^2 ∂uniformReal) ≤ scalarRootSquareBound := by
  have hAE := (affineRootCentered_eq_ae hc z).fun_comp (fun x : ℝ => x^2)
  obtain ⟨hI,hB⟩ := centeredRootLog_L2 z
  exact ⟨hI.congr hAE.symm, (integral_congr_ae hAE).trans_le hB⟩

theorem affineRootLog_memLp {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    MemLp (affineRootLog c z) 2 uniformReal := by
  have h0 : MemLp (fun x => affineRootLog c z x - affineRootCenter c z) 2 uniformReal :=
    (memLp_two_iff_integrable_sq ((measurable_affineRootLog c z).sub measurable_const).aestronglyMeasurable).2
      (affineRootCentered_L2 hc z).1
  have h := h0.add (memLp_const (affineRootCenter c z))
  exact h.ae_eq (ae_of_all _ fun x => by simp)

theorem affineRootLog_variance {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    variance (affineRootLog c z) uniformReal ≤ scalarRootSquareBound := by
  have hm : AEStronglyMeasurable (affineRootLog c z) uniformReal := (measurable_affineRootLog c z).aestronglyMeasurable
  rw [← variance_sub_const hm (affineRootCenter c z)]
  exact (variance_le_expectation_sq (hm.sub aestronglyMeasurable_const)).trans
    (affineRootCentered_L2 hc z).2

/-- Replacing exactly one sampled real onsite variable does not involve the size of its
affine determinant coefficient. The same center cancels in the two evaluations. -/
theorem affineRootLog_replacement {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    Integrable (fun p : ℝ × ℝ => (affineRootLog c z p.1-affineRootLog c z p.2)^2)
        (uniformReal.prod uniformReal) ∧
      (∫ p : ℝ × ℝ, (affineRootLog c z p.1-affineRootLog c z p.2)^2 ∂uniformReal.prod uniformReal) ≤
        4*scalarRootSquareBound := by
  let f := affineRootLog c z
  let G := affineRootCenter c z
  have hF := affineRootLog_memLp hc z
  have hm₁ := measurePreserving_fst (μ := uniformReal) (ν := uniformReal)
  have hm₂ := measurePreserving_snd (μ := uniformReal) (ν := uniformReal)
  have hI := ((hF.comp_measurePreserving hm₁).sub (hF.comp_measurePreserving hm₂)).integrable_sq
  have hC : Integrable (fun x => (f x-G)^2) uniformReal := (affineRootCentered_L2 hc z).1
  have hA : Integrable (fun p : ℝ × ℝ => (f p.1-G)^2) (uniformReal.prod uniformReal) :=
    hm₁.integrable_comp_of_integrable hC
  have hB : Integrable (fun p : ℝ × ℝ => (f p.2-G)^2) (uniformReal.prod uniformReal) :=
    hm₂.integrable_comp_of_integrable hC
  have hu : Integrable (fun p : ℝ × ℝ => 2*(f p.1-G)^2+2*(f p.2-G)^2)
      (uniformReal.prod uniformReal) := (hA.const_mul _).add (hB.const_mul _)
  refine ⟨hI,(integral_mono hI hu (fun p => ?_)).trans ?_⟩
  · change (f p.1 - f p.2)^2 ≤ 2*(f p.1-G)^2 + 2*(f p.2-G)^2
    nlinarith [sq_nonneg (f p.1+f p.2-2*G)]
  · rw [integral_add (hA.const_mul _) (hB.const_mul _),
      integral_const_mul (2:ℝ) (fun p : ℝ×ℝ => (f p.1-G)^2),
      integral_const_mul (2:ℝ) (fun p : ℝ×ℝ => (f p.2-G)^2)]
    have h₁ : (∫ p : ℝ×ℝ, (f p.1-G)^2 ∂uniformReal.prod uniformReal) =
        ∫ x, (f x-G)^2 ∂uniformReal := by
      have hm := integral_map (μ := uniformReal.prod uniformReal) hm₁.measurable.aemeasurable
        (f := fun x => (f x-G)^2) (by rw [hm₁.map_eq]; exact hC.aestronglyMeasurable)
      rw [hm₁.map_eq] at hm
      exact hm.symm
    have h₂ : (∫ p : ℝ×ℝ, (f p.2-G)^2 ∂uniformReal.prod uniformReal) =
        ∫ x, (f x-G)^2 ∂uniformReal := by
      have hm := integral_map (μ := uniformReal.prod uniformReal) hm₂.measurable.aemeasurable
        (f := fun x => (f x-G)^2) (by rw [hm₂.map_eq]; exact hC.aestronglyMeasurable)
      rw [hm₂.map_eq] at hm
      exact hm.symm
    rw [h₁,h₂]
    linarith only [(affineRootCentered_L2 hc z).2]

#print axioms affineRootCentered_L2
#print axioms affineRootLog_memLp
#print axioms affineRootLog_variance
#print axioms affineRootLog_replacement

end
end PC2675Averaging
