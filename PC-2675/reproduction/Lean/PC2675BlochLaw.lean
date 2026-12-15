import PC2675FrozenWeak
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

open Filter MeasureTheory Set Complex
open scoped ENNReal Topology

namespace PC2675Zero
noncomputable section

def angularUnitBox : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
def angularLebesgue : Measure (ℝ × ℝ) := volume.restrict angularUnitBox

instance : IsProbabilityMeasure angularLebesgue where
  measure_univ := by
    rw [angularLebesgue, Measure.restrict_apply_univ, angularUnitBox, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]

theorem angular_support : angularLebesgue.support = angularUnitBox := by
  have hK : IsClosed angularUnitBox := isClosed_Icc.prod isClosed_Icc
  have hInt : interior angularUnitBox = Ioo 0 1 ×ˢ Ioo 0 1 := by
    simp only [angularUnitBox, interior_prod_eq, interior_Icc]
  have hDense : closure (interior angularUnitBox) = angularUnitBox := by
    rw [hInt, closure_prod_eq]
    change closure (Ioo (0:ℝ) 1) ×ˢ closure (Ioo (0:ℝ) 1) = Icc 0 1 ×ˢ Icc 0 1
    simp only [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]
  refine Subset.antisymm ?_ ?_
  · exact angularLebesgue.support_subset_of_isClosed hK (ae_restrict_mem hK.measurableSet)
  · rw [← hDense]
    apply Measure.isClosed_support.closure_subset_iff.mpr
    have h := Measure.interior_inter_support (μ := (volume : Measure (ℝ × ℝ))) (s := angularUnitBox)
    rwa [Measure.support_eq_univ, inter_univ] at h

def blochPush (p : ℝ × ℝ) : ℂ := (2:ℂ) * (Real.cos (Real.pi*p.1):ℝ) +
  Complex.I * (Real.cos (Real.pi*p.2):ℝ)

theorem continuous_blochPush : Continuous blochPush := by
  unfold blochPush
  fun_prop

def blochLaw : ProbabilityMeasure ℂ :=
  ⟨angularLebesgue.map blochPush, (Measure.isProbabilityMeasure_map_iff continuous_blochPush.measurable.aemeasurable).2 inferInstance⟩

def blochRectangle : Set ℂ := {z | |z.re| ≤ 2 ∧ |z.im| ≤ 1}

theorem blochPush_re (p : ℝ × ℝ) : (blochPush p).re = 2*Real.cos (Real.pi*p.1) := by
  simp [blochPush, Complex.mul_re, ← Complex.ofReal_cos, ← Complex.ofReal_mul]

theorem blochPush_im (p : ℝ × ℝ) : (blochPush p).im = Real.cos (Real.pi*p.2) := by
  simp [blochPush, Complex.mul_im, ← Complex.ofReal_cos, ← Complex.ofReal_mul]

theorem blochPush_image : blochPush '' angularUnitBox = blochRectangle := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨p,_,rfl⟩
    change |(blochPush p).re| ≤ 2 ∧ |(blochPush p).im| ≤ 1
    rw [blochPush_re,blochPush_im,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have h := Real.abs_cos_le_one (Real.pi*p.1)
    exact ⟨by linarith only [h], Real.abs_cos_le_one _⟩
  · intro z hz
    change |z.re| ≤ 2 ∧ |z.im| ≤ 1 at hz
    obtain ⟨hl,hu⟩ := abs_le.mp hz.1
    obtain ⟨hl',hu'⟩ := abs_le.mp hz.2
    let x := Real.arccos (z.re/2)
    let y := Real.arccos z.im
    have hx : x ∈ Icc (0:ℝ) Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    have hy : y ∈ Icc (0:ℝ) Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    have hs (w : ℝ) (hw : w ∈ Icc (0:ℝ) Real.pi) : w/Real.pi ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg hw.1 Real.pi_pos.le,
        (div_le_iff₀ Real.pi_pos).2 (by simpa only [one_mul] using hw.2)⟩
    refine ⟨(x/Real.pi,y/Real.pi),⟨hs x hx,hs y hy⟩,?_⟩
    apply Complex.ext
    · rw [blochPush_re]
      change 2*Real.cos (Real.pi*(x/Real.pi)) = z.re
      rw [show Real.pi*(x/Real.pi)=x by field_simp [Real.pi_ne_zero]]
      rw [show Real.cos x = z.re/2 from Real.cos_arccos (by linarith only [hl]) (by linarith only [hu])]
      ring
    · rw [blochPush_im]
      change Real.cos (Real.pi*(y/Real.pi)) = z.im
      rw [show Real.pi*(y/Real.pi)=y by field_simp [Real.pi_ne_zero]]
      exact Real.cos_arccos hl' hu'

/-- The limiting Bloch law has exactly the physical rectangle as support. This
identifies the geometry of the candidate, not yet the actual δ→0 limit. -/
theorem blochLaw_support : (blochLaw : Measure ℂ).support = blochRectangle := by
  rw [← blochPush_image]
  have hK : IsCompact angularUnitBox := isCompact_Icc.prod isCompact_Icc
  have hK' : IsClosed angularUnitBox := hK.isClosed
  have hC := (hK.image continuous_blochPush).isClosed
  have hm : (blochLaw : Measure ℂ) = angularLebesgue.map blochPush := rfl
  refine Subset.antisymm (Measure.support_subset_of_isClosed hC ?_) ?_
  · rw [hm]
    exact (ae_map_iff continuous_blochPush.measurable.aemeasurable hC.measurableSet).2
      ((ae_restrict_mem hK'.measurableSet : ∀ᵐ p ∂angularLebesgue, p ∈ angularUnitBox).mono
        (fun p hp => mem_image_of_mem _ hp))
  · rintro _ ⟨p,hp,rfl⟩
    rw [Measure.support_eq_forall_isOpen]
    intro U hU hOpen
    rw [hm, Measure.map_apply continuous_blochPush.measurable hOpen.measurableSet]
    have hps : p ∈ angularLebesgue.support := angular_support.symm ▸ hp
    exact (Measure.mem_support_iff_forall p).1 hps _ ((hOpen.preimage continuous_blochPush).mem_nhds hU)

#print axioms blochLaw_support

end
end PC2675Zero

