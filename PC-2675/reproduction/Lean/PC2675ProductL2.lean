import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance

open Filter MeasureTheory ProbabilityTheory

namespace PC2675Fluctuation

section Product
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- A measurable squared deviation with uniformly bounded conditional second moments
lies in L² of the product, even if the uncentered random variable is not known to be in L². -/
theorem product_L2_of_fibre_upper {f : X × Y → ℝ} {g : X → ℝ} (hf : Measurable f)
    (hfg : ∀ᵐ x ∂μ, Integrable (fun y => (f (x,y))^2) ν ∧
      (∫ y, (f (x,y))^2 ∂ν) ≤ g x) (hg : Integrable g μ) :
    MemLp f 2 (μ.prod ν) ∧ (∫ p, (f p)^2 ∂μ.prod ν) ≤ ∫ x, g x ∂μ := by
  let w : X × Y → ℝ := fun p => (f p)^2
  have hw : Measurable w := hf.pow_const 2
  have houter : Integrable (fun x => ∫ y, w (x,y) ∂ν) μ := by
    refine hg.mono_nonneg hw.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (ae_of_all _ fun x => integral_nonneg (fun y => sq_nonneg (f (x,y)))) ?_
    exact hfg.mono (fun x h => h.2)
  have hI : Integrable w (μ.prod ν) := by
    apply (integrable_prod_iff hw.aestronglyMeasurable).2
    refine ⟨hfg.mono (fun x h => h.1), ?_⟩
    simpa [w, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (f _))] using houter
  refine ⟨(memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 hI, ?_⟩
  change (∫ p, w p ∂μ.prod ν) ≤ _
  rw [integral_prod w hI]
  exact integral_mono_ae houter hg (hfg.mono (fun x h => h.2))

/-- Squared conditional means are bounded by the conditional second moments. -/
theorem fibre_mean_sq_le {f : Y → ℝ} (hf : MemLp f 2 ν) :
    (∫ y, f y ∂ν)^2 ≤ ∫ y, (f y)^2 ∂ν := by
  have hn := variance_nonneg f ν
  rw [variance_eq_sub hf] at hn
  exact sub_nonneg.mp hn

/-- Averaging out one independent factor contracts L². -/
theorem fibre_mean_L2 {f : X × Y → ℝ} (hf : Measurable f)
    (hF : MemLp f 2 (μ.prod ν)) :
    Measurable (fun x => ∫ y, f (x,y) ∂ν) ∧
    MemLp (fun x => ∫ y, f (x,y) ∂ν) 2 μ ∧
    (∫ x, (∫ y, f (x,y) ∂ν)^2 ∂μ) ≤ ∫ p, (f p)^2 ∂μ.prod ν := by
  let g := fun x => ∫ y, f (x,y) ∂ν
  let w : X × Y → ℝ := fun p => (f p)^2
  have hg : Measurable g := hf.stronglyMeasurable.integral_prod_right'.measurable
  have hI : Integrable w (μ.prod ν) := hF.integrable_sq
  have hB : ∀ᵐ x ∂μ, (g x)^2 ≤ ∫ y, w (x,y) ∂ν := by
    filter_upwards [hI.prod_right_ae] with x hx
    have hm : Measurable (fun y => f (x,y)) := hf.comp (measurable_const.prodMk measurable_id)
    exact fibre_mean_sq_le ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hx)
  have hG : Integrable (fun x => (g x)^2) μ :=
    hI.integral_prod_left.mono_nonneg (hg.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x => sq_nonneg (g x)) hB
  refine ⟨hg, (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).2 hG, ?_⟩
  change (∫ x, (g x)^2 ∂μ) ≤ ∫ p, w p ∂μ.prod ν
  rw [integral_prod w hI]
  exact integral_mono_ae hG hI.integral_prod_left hB

/-- Conditional centered square-budget form of the variance decomposition. The
comparison center may depend arbitrarily on the remaining coordinates. -/
theorem variance_prod_le_center {f : X × Y → ℝ} {c : X → ℝ}
    (hf : Measurable f) (hF : MemLp f 2 (μ.prod ν))
    (hc : Measurable c) (hC : MemLp c 2 μ) :
    variance f (μ.prod ν) ≤ variance (fun x => ∫ y, f (x,y) ∂ν) μ +
      ∫ p, (f p - c p.1)^2 ∂μ.prod ν := by
  let g := fun x => ∫ y, f (x,y) ∂ν
  let w : X × Y → ℝ := fun p => (f p)^2
  let t : X × Y → ℝ := fun p => (f p-c p.1)^2
  have hG : MemLp g 2 μ := (fibre_mean_L2 hf hF).2.1
  have hI : Integrable w (μ.prod ν) := hF.integrable_sq
  have hD : MemLp (fun p => f p-c p.1) 2 (μ.prod ν) :=
    hF.sub (hC.comp_measurePreserving measurePreserving_fst)
  have hT : Integrable t (μ.prod ν) := hD.integrable_sq
  have hB : ∀ᵐ x ∂μ, (∫ y, w (x,y) ∂ν) ≤ (g x)^2 + ∫ y, t (x,y) ∂ν := by
    filter_upwards [hI.prod_right_ae] with x hx
    have hm : Measurable (fun y => f (x,y)) := hf.comp (measurable_const.prodMk measurable_id)
    have hL : MemLp (fun y => f (x,y)) 2 ν :=
      (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hx
    have hMS : AEStronglyMeasurable (fun y => f (x,y)) ν := hm.aestronglyMeasurable
    have hdif : AEStronglyMeasurable (fun y => f (x,y)-c x) ν :=
      hMS.sub aestronglyMeasurable_const
    have hcenter := variance_le_expectation_sq hdif
    rw [variance_sub_const hMS (c x), variance_eq_sub hL] at hcenter
    change (∫ y, w (x,y) ∂ν) - (g x)^2 ≤ ∫ y, t (x,y) ∂ν at hcenter
    exact sub_le_iff_le_add'.mp hcenter
  have hconcl := integral_mono_ae hI.integral_prod_left
    (hG.integrable_sq.add hT.integral_prod_left) hB
  simp only [Pi.add_apply] at hconcl
  rw [integral_add hG.integrable_sq hT.integral_prod_left,
    ← integral_prod w hI, ← integral_prod t hT] at hconcl
  rw [variance_eq_sub hF, variance_eq_sub hG, integral_prod f (hF.integrable one_le_two)]
  change (∫ p, w p ∂μ.prod ν) - (∫ x, g x ∂μ)^2 ≤
    (∫ x, (g x)^2 ∂μ) - (∫ x, g x ∂μ)^2 + ∫ p, t p ∂μ.prod ν
  linarith only [hconcl]

end Product

#print axioms product_L2_of_fibre_upper
#print axioms fibre_mean_L2
#print axioms variance_prod_le_center

end PC2675Fluctuation
