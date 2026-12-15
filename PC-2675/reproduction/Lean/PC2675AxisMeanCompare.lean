import PC2675AxisSpectral
import PC2675PotentialL1Weak

open Filter MeasureTheory Set Metric NNReal
open scoped Topology ENNReal
open PC002675 PC2675Fluctuation

namespace PC2675Zero
noncomputable section

def clipDiskBound (S R τ : ℝ) : ℝ := |Real.log τ|+|Real.log (max τ (S+R))|

def axisCompareBudget (n : ℕ) (S δ η τ : ℝ) : ℝ≥0∞ :=
  energyBallLaw S univ * ENNReal.ofReal (-Real.log (1-δ/η)) +
    ENNReal.ofReal (((n:ℝ)+1)^2*(Real.pi*η^2)) * ENNReal.ofReal (2*clipDiskBound S 4 τ) +
    ENNReal.ofReal (2*Real.pi*τ^2)+ENNReal.ofReal (2*Real.pi*τ^2)

theorem measurable_integratedLogLoss (μ : Measure ℂ) [SFinite μ] (τ : ℝ) :
    Measurable (fun c : ℂ => ∫⁻ z, logLoss τ (c-z) ∂μ) :=
  Measurable.lintegral_prod_right (f := fun c z => logLoss τ (c-z))
    ((measurable_logLoss τ).comp (measurable_fst.sub measurable_snd))

theorem axisSamplePotential_norm_off (n : ℕ) (E : ℂ) (δ η : ℝ)
    (hδ : 0 < δ) (hη : 0 < η) (hsmall : δ/η < 1) (hE : E ∉ axisBadSet n η)
    (ω : Disorder) (hω : ∀ p, ω p ∈ Icc (-1:ℝ) 1) :
    ‖axisSamplePotential n E δ ω-logPotential (cleanGridLaw n) E‖ ≤
      -Real.log (1-δ/η) := by
  rw [cleanGridLaw_logPotential,axisSamplePotential,Real.norm_eq_abs]
  let x := siteLog (axisSquare (n+1)) E δ ω
  let y := ∑ p : Grid (n+1), Real.log ‖gridMode p-E‖
  let d := ((n:ℝ)+1)^2
  change |x/d-y/d| ≤ _
  have hd : 0 < d := by dsimp [d]; positivity
  rw [← sub_div x y d,abs_div,abs_of_pos hd]
  apply (div_le_iff₀ hd).2
  have ho := axis_logdet_compare_off (n+1) (by omega) E δ η hδ hη hsmall
    (fun p => norm_mode_sub_ge_off_bad hE p) ω hω
  simpa only [x,y,d,Nat.cast_succ,neg_mul,mul_neg,mul_comm] using ho

theorem axisSamplePotential_dist_le (n : ℕ) (S δ η τ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hη : 0 < η) (hsmall : δ/η < 1) (hτ : 0 < τ)
    (ω : Disorder) (hω : ∀ p, ω p ∈ Icc (-1:ℝ) 1) :
    potentialDist S (fun E => axisSamplePotential n E δ ω) (logPotential (cleanGridLaw n)) ≤
      axisCompareBudget n S δ η τ := by
  let β := energyBallLaw S
  let ν := axisDirtyLaw n δ ω
  let μ := cleanGridLaw n
  let F := fun c : ℂ => axisSamplePotential n c δ ω
  let C := ENNReal.ofReal (2*clipDiskBound S 4 τ)
  let J := ENNReal.ofReal (-Real.log (1-δ/η))
  let A := fun c : ℂ => ∫⁻ z, logLoss τ (c-z) ∂(ν : Measure ℂ)
  let B := fun c : ℂ => ∫⁻ z, logLoss τ (c-z) ∂(μ : Measure ℂ)
  let X := axisBadSet n η
  have hX : MeasurableSet X := axisBadSet_measurable n η
  have hν : ∀ᵐ z ∂(ν : Measure ℂ), ‖z‖ ≤ (4:ℝ) :=
    (axisDirtyLaw_ae_support n δ hδ.le ω hω).mono (fun z hz => hz.trans (by linarith))
  have hμ : ∀ᵐ z ∂(μ : Measure ℂ), ‖z‖ ≤ (4:ℝ) :=
    (cleanGridLaw_ae_norm_le_three n).mono (fun z hz => hz.trans (by norm_num))
  have hball : ∀ᵐ c ∂β, c ∈ closedBall 0 S := ae_restrict_mem isClosed_closedBall.measurableSet
  have hF : F =ᵐ[β] logPotential ν := ae_mono Measure.restrict_le_self
    (axisSamplePotential_eq_logPotential_ae n δ ω)
  have hA := ae_mono (μ := β) Measure.restrict_le_self (potential_clip_loss_pointwise ν τ 4 hτ hν)
  have hB := ae_mono (μ := β) Measure.restrict_le_self (potential_clip_loss_pointwise μ τ 4 hτ hμ)
  have hBound : ∀ᵐ c ∂β, ENNReal.ofReal ‖F c-logPotential μ c‖ ≤
      J + X.indicator (fun _ => C) c + A c+B c := by
    filter_upwards [hF,hA,hB,hball] with c hc hca hcb hcbal
    by_cases hmem : c ∈ X
    · rw [Set.indicator_of_mem hmem, hc]
      have hc' : ‖c‖ ≤ S := by simpa only [mem_closedBall,dist_zero_right] using hcbal
      let p := clippedPotential ν τ c
      let q := clippedPotential μ τ c
      have hC : ENNReal.ofReal ‖p-q‖ ≤ C := by
        apply ENNReal.ofReal_le_ofReal
        have ha := clippedPotential_norm_le ν τ 4 S hτ hν c hc'
        have hb := clippedPotential_norm_le μ τ 4 S hτ hμ c hc'
        change ‖p‖ ≤ clipDiskBound S 4 τ at ha
        change ‖q‖ ≤ clipDiskBound S 4 τ at hb
        exact (norm_sub_le p q).trans (by linarith)
      have hb : ‖logPotential ν c-logPotential μ c‖ ≤
          ‖p-logPotential ν c‖+‖p-q‖+‖q-logPotential μ c‖ := by
        rw [norm_sub_rev p (logPotential ν c)]
        calc
          _ = ‖(logPotential ν c-p)+(p-q)+(q-logPotential μ c)‖ := by congr 1; ring
          _ ≤ _ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have hle := ENNReal.ofReal_le_ofReal hb
      rw [ENNReal.ofReal_add (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _),
        ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)] at hle
      exact hle.trans ((add_le_add (add_le_add hca hC) hcb).trans
        (by calc A c+C+B c = C+A c+B c := by rw [add_comm (A c) C]
                _ ≤ J+C+A c+B c := by gcongr; exact le_add_self))
    · have hf := ENNReal.ofReal_le_ofReal (axisSamplePotential_norm_off n c δ η hδ hη hsmall hmem ω hω)
      exact hf.trans (by
        calc J ≤ J+X.indicator (fun _ => C) c := le_self_add
             _ ≤ J+X.indicator (fun _ => C) c + A c := le_self_add
             _ ≤ _ := le_self_add)
  have hI : (∫⁻ c, X.indicator (fun _ => C) c ∂β) ≤
      ENNReal.ofReal (((n:ℝ)+1)^2*(Real.pi*η^2))*C := by
    rw [lintegral_indicator hX,lintegral_const,Measure.restrict_apply_univ,mul_comm C]
    simpa only [mul_comm C] using
      (mul_le_mul_right ((Measure.restrict_le_self (μ := volume) (s := closedBall 0 S) X).trans
        (axisBadSet_area_le n η hη)) C)
  have hAint : (∫⁻ c, A c ∂β) ≤ ENNReal.ofReal (2*Real.pi*τ^2) :=
    (lintegral_mono' Measure.restrict_le_self le_rfl).trans (lintegral_logLoss_over_measure ν τ hτ)
  have hBint : (∫⁻ c, B c ∂β) ≤ ENNReal.ofReal (2*Real.pi*τ^2) :=
    (lintegral_mono' Measure.restrict_le_self le_rfl).trans (lintegral_logLoss_over_measure μ τ hτ)
  calc
    _ ≤ ∫⁻ c, J+X.indicator (fun _ => C) c+A c+B c ∂β := lintegral_mono_ae hBound
    _ = β univ*J+(∫⁻ c, X.indicator (fun _ => C) c ∂β)
          +(∫⁻ c, A c ∂β)+(∫⁻ c, B c ∂β) := by
      rw [lintegral_add_right _ (measurable_integratedLogLoss μ τ),
        lintegral_add_right _ (measurable_integratedLogLoss ν τ),
        lintegral_add_left measurable_const,lintegral_const,mul_comm J]
    _ ≤ _ := add_le_add (add_le_add (add_le_add le_rfl hI) hAint) hBint

theorem axisMeanPotential_dist_le (n : ℕ) (S δ η τ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hη : 0 < η) (hsmall : δ/η < 1) (hτ : 0 < τ) :
    potentialDist S (fun E => axisMeanPotential n E δ) (logPotential (cleanGridLaw n)) ≤
      axisCompareBudget n S δ η τ := by
  let ν := disorderLaw
  let β := energyBallLaw S
  let G := logPotential (cleanGridLaw n)
  let f := fun E ω => ENNReal.ofReal ‖axisSamplePotential n E δ ω-G E‖
  have hm : Measurable (Function.uncurry f) := ENNReal.measurable_ofReal.comp
    ((measurable_axisSamplePotential n δ).sub
      ((measurable_logPotential (cleanGridLaw n)).comp measurable_fst)).norm
  have hPoint (E : ℂ) : ENNReal.ofReal ‖axisMeanPotential n E δ-G E‖ ≤
      ∫⁻ ω, f E ω ∂ν := by
    have hInt : Integrable (fun ω => axisSamplePotential n E δ ω) ν :=
      (sitePencil_finite_basic (axisSquare (n+1)) E δ hδ).2.div_const _
    have hconst : (∫ _ω, G E ∂ν) = G E := by simp [ν]
    rw [axisMeanPotential_eq_integral, ← hconst, ← integral_sub hInt (integrable_const _)]
    exact (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)).trans_eq
      (ofReal_integral_eq_lintegral_ofReal (hInt.sub (integrable_const _)).norm
        (ae_of_all _ (fun _ => norm_nonneg _)))
  calc
    _ ≤ ∫⁻ E, ∫⁻ ω, f E ω ∂ν ∂β := lintegral_mono hPoint
    _ = ∫⁻ ω, ∫⁻ E, f E ω ∂β ∂ν := lintegral_lintegral_swap hm.aemeasurable
    _ ≤ ∫⁻ _ω, axisCompareBudget n S δ η τ ∂ν := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_frozen_noise_box] with ω hω
      exact axisSamplePotential_dist_le n S δ η τ hδ hδ1 hη hsmall hτ ω hω
    _ = _ := by simp [ν]

#print axioms axisMeanPotential_dist_le

end
end PC2675Zero
