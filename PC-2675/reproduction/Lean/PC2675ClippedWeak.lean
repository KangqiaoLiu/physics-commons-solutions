import PC2675LogPlane
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology BoundedContinuousFunction

namespace PC2675Fluctuation
noncomputable section

theorem measurable_clippedPotential (μ : Measure ℂ) [SFinite μ] (τ : ℝ) :
    Measurable (clippedPotential μ τ) := by
  have hf : Measurable (fun p : ℂ × ℂ => Real.log (max τ ‖p.1-p.2‖)) :=
    Real.measurable_log.comp (measurable_const.max (measurable_fst.sub measurable_snd).norm)
  exact hf.stronglyMeasurable.integral_prod_right'.measurable

theorem norm_of_log_between {l u x : ℝ} (hl : 0 < l) (hx : l ≤ x) (hu : x ≤ u) :
    ‖Real.log x‖ ≤ |Real.log l|+|Real.log u| := by
  rw [Real.norm_eq_abs]
  have hLo := Real.log_le_log hl hx
  have hHi := Real.log_le_log (hl.trans_le hx) hu
  exact abs_le.mpr ⟨by linarith only [hLo, neg_abs_le (Real.log l), abs_nonneg (Real.log u)],
    by linarith only [hHi, le_abs_self (Real.log u), abs_nonneg (Real.log l)]⟩

theorem clippedPotential_norm_le (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (τ R S : ℝ) (hτ : 0 < τ) (hμ : ∀ᵐ z ∂μ, ‖z‖ ≤ R)
    (c : ℂ) (hc : ‖c‖ ≤ S) :
    ‖clippedPotential μ τ c‖ ≤ |Real.log τ|+|Real.log (max τ (S+R))| := by
  refine (norm_integral_le_of_norm_le_const (C := |Real.log τ|+|Real.log (max τ (S+R))|) ?_).trans_eq (by simp)
  filter_upwards [hμ] with z hz
  exact norm_of_log_between hτ (le_max_left _ _)
    (max_le_max le_rfl ((norm_sub_le c z).trans (add_le_add hc hz)))

/-- The lower-clipped potential is weakly continuous on measures carried by a
fixed disk. On that disk a continuous cap at the top changes no integrals. -/
theorem clippedPotential_tendsto {m : ℕ → ProbabilityMeasure ℂ} {μ : ProbabilityMeasure ℂ}
    (h : Tendsto m atTop (𝓝 μ)) (R τ : ℝ) (hτ : 0 < τ)
    (hM : ∀ n, ∀ᵐ z ∂(m n : Measure ℂ), ‖z‖ ≤ R)
    (hμ : ∀ᵐ z ∂(μ : Measure ℂ), ‖z‖ ≤ R) (c : ℂ) :
    Tendsto (fun n => clippedPotential (m n) τ c) atTop (𝓝 (clippedPotential μ τ c)) := by
  let B := max τ (‖c‖+R)
  let f := fun z : ℂ => Real.log (max τ (min B ‖c-z‖))
  have hF : Continuous f := (continuous_const.max (continuous_const.min
    ((continuous_const : Continuous (fun _ : ℂ => c)).sub continuous_id).norm)).log
      (fun z => (hτ.trans_le (le_max_left _ _)).ne')
  have hNorm (z : ℂ) : ‖f z‖ ≤ |Real.log τ|+|Real.log B| :=
    norm_of_log_between hτ (le_max_left _ _) (max_le (le_max_left _ _) (min_le_left _ _))
  let g := BoundedContinuousFunction.ofNormedAddCommGroup f hF _ hNorm
  have hEq (z : ℂ) (hz : ‖z‖ ≤ R) : g z = Real.log (max τ ‖c-z‖) := by
    change f z = _
    have hB : ‖c-z‖ ≤ B := ((norm_sub_le c z).trans (add_le_add le_rfl hz)).trans (le_max_right _ _)
    simp only [f, min_eq_right hB]
  have hIm (n : ℕ) : (∫ z, g z ∂(m n : Measure ℂ)) = clippedPotential (m n) τ c :=
    integral_congr_ae ((hM n).mono (fun z hz => hEq z hz))
  have hIμ : (∫ z, g z ∂(μ : Measure ℂ)) = clippedPotential μ τ c :=
    integral_congr_ae (hμ.mono (fun z hz => hEq z hz))
  rw [← hIμ]
  exact ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h) g).congr hIm

theorem logKernel_integrable_ae (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (R : ℝ) (hμ : ∀ᵐ z ∂μ, ‖z‖ ≤ R) :
    ∀ᵐ c ∂(volume : Measure ℂ), Integrable (fun z => Real.log ‖c-z‖) μ := by
  let F := fun c : ℂ => ∫⁻ z, logLoss 1 (c-z) ∂μ
  have hm : Measurable F := Measurable.lintegral_prod_right (f := fun c z : ℂ =>
    logLoss 1 (c-z)) ((measurable_logLoss 1).comp (measurable_fst.sub measurable_snd))
  have hb : (∫⁻ c, F c) ≠ ∞ :=
    ((lintegral_logLoss_over_measure μ 1 (by norm_num)).trans_lt ENNReal.ofReal_lt_top).ne
  filter_upwards [ae_lt_top hm hb] with c hc
  let d := fun z : ℂ => Real.log (max 1 ‖c-z‖)-Real.log ‖c-z‖
  have hd : Measurable d := (Real.measurable_log.comp (measurable_const.max
    ((measurable_const : Measurable (fun _ : ℂ => c)).sub measurable_id).norm)).sub
    (Real.measurable_log.comp ((measurable_const : Measurable (fun _ : ℂ => c)).sub measurable_id).norm)
  have hI : Integrable d μ :=
    ⟨hd.aestronglyMeasurable, (hasFiniteIntegral_iff_norm d).2 hc⟩
  have h := (clippedLog_integrable μ c 1 R (by norm_num) hμ).sub hI
  exact h.congr (ae_of_all _ (fun z => by
    change Real.log (max 1 ‖c-z‖) -
      (Real.log (max 1 ‖c-z‖)-Real.log ‖c-z‖) = Real.log ‖c-z‖
    ring))

theorem potential_clip_loss_pointwise (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (τ R : ℝ) (hτ : 0 < τ) (hμ : ∀ᵐ z ∂μ, ‖z‖ ≤ R) :
    ∀ᵐ c ∂(volume : Measure ℂ),
      ENNReal.ofReal ‖clippedPotential μ τ c-logPotential μ c‖ ≤ ∫⁻ z, logLoss τ (c-z) ∂μ := by
  filter_upwards [logKernel_integrable_ae μ R hμ] with c hc
  have hi := clippedLog_integrable μ c τ R hτ hμ
  unfold clippedPotential logPotential
  rw [← integral_sub hi hc]
  refine (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)).trans_eq ?_
  exact ofReal_integral_eq_lintegral_ofReal (hi.sub hc).norm (ae_of_all _ (fun z => norm_nonneg _))

#print axioms clippedPotential_tendsto
#print axioms potential_clip_loss_pointwise

end
end PC2675Fluctuation
