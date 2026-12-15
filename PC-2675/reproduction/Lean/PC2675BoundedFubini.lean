import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

open MeasureTheory Filter

namespace PC2675Deletion

/-- A log determinant is globally bounded above on a compact noise box, even near zeros.
Hence integrability of a lower bound for its conditional mean, together with integrability on
almost every fibre, suffices for integrability under the full product law. -/
theorem integrable_and_lower_of_conditional_lower {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    {f : X × Y → ℝ} {g : X → ℝ} {C : ℝ}
    (hf : Measurable f)
    (hfibre : ∀ᵐ x ∂μ, Integrable (fun y => f (x,y)) ν)
    (hupper : ∀ᵐ p ∂μ.prod ν, f p ≤ C)
    (hg : Integrable g μ)
    (hlower : ∀ᵐ x ∂μ, g x ≤ ∫ y, f (x,y) ∂ν) :
    Integrable f (μ.prod ν) ∧ (∫ x, g x ∂μ) ≤ ∫ p, f p ∂μ.prod ν := by
  let K := max C 0
  have hK : 0 ≤ K := le_max_right _ _
  have hCK : C ≤ K := le_max_left _ _
  have hout : Integrable (fun x => 2*K - g x) μ := (integrable_const _).sub hg
  have hnorm : Integrable (fun x => ∫ y, ‖f (x,y)‖ ∂ν) μ := by
    refine hout.mono_nonneg hf.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (ae_of_all μ fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
    filter_upwards [hfibre, Measure.ae_ae_of_ae_prod hupper, hlower] with x hfi hup hlow
    have h₂ : Integrable (fun y => 2*K-f (x,y)) ν := (integrable_const _).sub hfi
    calc
      (∫ y, ‖f (x,y)‖ ∂ν) ≤ ∫ y, 2*K-f (x,y) ∂ν := by
        apply integral_mono_ae hfi.norm h₂
        filter_upwards [hup] with y hy
        rw [Real.norm_eq_abs]
        refine abs_le.mpr ⟨?_, ?_⟩
        · linarith only [hK]
        · linarith only [hy, hCK]
      _ = 2*K - ∫ y, f (x,y) ∂ν := by
        rw [integral_sub (integrable_const _) hfi]
        simp
      _ ≤ 2*K - g x := sub_le_sub_left hlow _
  have hF : Integrable f (μ.prod ν) :=
    (integrable_prod_iff hf.aestronglyMeasurable).mpr ⟨hfibre, hnorm⟩
  refine ⟨hF, ?_⟩
  rw [integral_prod f hF]
  exact integral_mono_ae hg hF.integral_prod_left hlower

#print axioms integrable_and_lower_of_conditional_lower
end PC2675Deletion
