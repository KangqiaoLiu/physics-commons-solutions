import PC2675ClippedWeak

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

namespace PC2675Fluctuation
noncomputable section

abbrev energyBallLaw (S : ℝ) : Measure ℂ := volume.restrict (closedBall 0 S)

instance (S : ℝ) : IsFiniteMeasure (energyBallLaw S) :=
  isFiniteMeasure_restrict.2 ((isCompact_closedBall (0:ℂ) S).measure_lt_top (μ := volume)).ne

theorem clippedPotential_L1_tendsto {m : ℕ → ProbabilityMeasure ℂ} {μ : ProbabilityMeasure ℂ}
    (h : Tendsto m atTop (𝓝 μ)) (R S τ : ℝ) (hτ : 0 < τ)
    (hM : ∀ n, ∀ᵐ z ∂(m n : Measure ℂ), ‖z‖ ≤ R)
    (hμ : ∀ᵐ z ∂(μ : Measure ℂ), ‖z‖ ≤ R) :
    Tendsto (fun n => ∫⁻ c, ENNReal.ofReal ‖clippedPotential (m n) τ c -
      clippedPotential μ τ c‖ ∂energyBallLaw S) atTop (𝓝 0) := by
  let η := energyBallLaw S
  let K := |Real.log τ|+|Real.log (max τ (S+R))|
  let F := fun n c => ENNReal.ofReal ‖clippedPotential (m n) τ c - clippedPotential μ τ c‖
  have hm (n : ℕ) : Measurable (F n) := ENNReal.measurable_ofReal.comp
    (((measurable_clippedPotential (m n) τ).sub (measurable_clippedPotential μ τ)).norm)
  have hb (n : ℕ) : F n ≤ᵐ[η] (fun _ => ENNReal.ofReal (2*K)) := by
    filter_upwards [ae_restrict_mem (isClosed_closedBall (x := (0:ℂ)) (ε := S)).measurableSet] with c hc
    have hc' : ‖c‖ ≤ S := by simpa only [mem_closedBall, dist_zero_right] using hc
    have h1 := clippedPotential_norm_le (m n) τ R S hτ (hM n) c hc'
    have h2 := clippedPotential_norm_le μ τ R S hτ hμ c hc'
    have h12 : ‖clippedPotential (m n) τ c‖+‖clippedPotential μ τ c‖ ≤ K+K := add_le_add h1 h2
    exact ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans (h12.trans_eq (by ring)))
  have hK : (∫⁻ _ : ℂ, ENNReal.ofReal (2*K) ∂η) ≠ ∞ := by
    rw [lintegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top η _)
  have hp : ∀ᵐ c ∂η, Tendsto (fun n => F n c) atTop (𝓝 (0:ℝ≥0∞)) := by
    refine ae_of_all _ (fun c => ?_)
    have ht := (clippedPotential_tendsto h R τ hτ hM hμ c).sub
      (tendsto_const_nhds (x := clippedPotential μ τ c))
    have hc := (ENNReal.continuous_ofReal.tendsto _).comp ht.norm
    simpa only [F, Function.comp_def, sub_self, norm_zero, ENNReal.ofReal_zero] using hc
  simpa only [lintegral_zero] using
    tendsto_lintegral_of_dominated_convergence (f := fun _ => 0)
      (fun _ => ENNReal.ofReal (2*K)) hm hb hK hp

theorem logPotential_L1_le_clipped {m : ℕ → ProbabilityMeasure ℂ} {μ : ProbabilityMeasure ℂ}
    (R S τ : ℝ) (hτ : 0 < τ)
    (hM : ∀ n, ∀ᵐ z ∂(m n : Measure ℂ), ‖z‖ ≤ R)
    (hμ : ∀ᵐ z ∂(μ : Measure ℂ), ‖z‖ ≤ R) (n : ℕ) :
    (∫⁻ c, ENNReal.ofReal ‖logPotential (m n) c-logPotential μ c‖ ∂energyBallLaw S) ≤
      ENNReal.ofReal (2*Real.pi*τ^2) +
      (∫⁻ c, ENNReal.ofReal ‖clippedPotential (m n) τ c-clippedPotential μ τ c‖ ∂energyBallLaw S) +
      ENNReal.ofReal (2*Real.pi*τ^2) := by
  let η := energyBallLaw S
  let U := logPotential (m n)
  let V := logPotential μ
  let p := clippedPotential (m n) τ
  let q := clippedPotential μ τ
  let A := fun c => ∫⁻ z, logLoss τ (c-z) ∂(m n : Measure ℂ)
  let B := fun c => ENNReal.ofReal ‖p c - q c‖
  let C := fun c => ∫⁻ z, logLoss τ (c-z) ∂(μ : Measure ℂ)
  let D := ENNReal.ofReal (2*Real.pi*τ^2)
  have hm (ν : ProbabilityMeasure ℂ) : Measurable (fun c => ∫⁻ z, logLoss τ (c-z) ∂(ν : Measure ℂ)) :=
    Measurable.lintegral_prod_right (f := fun c z => logLoss τ (c-z))
      ((measurable_logLoss τ).comp (measurable_fst.sub measurable_snd))
  have hae : ∀ᵐ c ∂η, ENNReal.ofReal ‖U c-V c‖ ≤ A c+B c+C c := by
    filter_upwards [ae_mono Measure.restrict_le_self (potential_clip_loss_pointwise (m n) τ R hτ (hM n)),
      ae_mono Measure.restrict_le_self (potential_clip_loss_pointwise μ τ R hτ hμ)]
      with c hp hq
    have hb : ‖U c - V c‖ ≤ ‖p c-U c‖+‖p c-q c‖+‖q c-V c‖ := by
      rw [norm_sub_rev (p c) (U c)]
      calc
        _ = ‖(U c-p c)+(p c-q c)+(q c-V c)‖ := by congr 1; ring
        _ ≤ _ := (norm_add_le _ _).trans
          (add_le_add (norm_add_le _ _) le_rfl)
    have hE := ENNReal.ofReal_le_ofReal hb
    rw [ENNReal.ofReal_add (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _),
      ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)] at hE
    exact hE.trans (add_le_add (add_le_add hp le_rfl) hq)
  have hA : (∫⁻ c, A c ∂η) ≤ D :=
    (lintegral_mono' (Measure.restrict_le_self) le_rfl).trans (lintegral_logLoss_over_measure (m n) τ hτ)
  have hC : (∫⁻ c, C c ∂η) ≤ D :=
    (lintegral_mono' (Measure.restrict_le_self) le_rfl).trans (lintegral_logLoss_over_measure μ τ hτ)
  change (∫⁻ c, ENNReal.ofReal ‖U c-V c‖ ∂η) ≤ D+(∫⁻ c, B c ∂η)+D
  calc
    _ ≤ ∫⁻ c, A c+B c+C c ∂η := lintegral_mono_ae hae
    _ = (∫⁻ c, A c ∂η)+(∫⁻ c, B c ∂η)+(∫⁻ c, C c ∂η) := by
      rw [lintegral_add_right _ (hm μ), lintegral_add_left (hm (m n))]
    _ ≤ _ := add_le_add (add_le_add hA le_rfl) hC

/-- If a spectral subsequence already converges weakly and its actual log potentials
converge pointwise a.e., that pointwise function is the weak limit's log potential. -/
theorem logPotential_identify_weak_limit {m : ℕ → ProbabilityMeasure ℂ} {μ : ProbabilityMeasure ℂ}
    (h : Tendsto m atTop (𝓝 μ)) (R : ℝ)
    (hM : ∀ n, ∀ᵐ z ∂(m n : Measure ℂ), ‖z‖ ≤ R)
    (hμ : ∀ᵐ z ∂(μ : Measure ℂ), ‖z‖ ≤ R)
    {F : ℂ → ℝ} (hF : Measurable F)
    (ha : ∀ᵐ c ∂(volume : Measure ℂ), Tendsto (fun n => logPotential (m n) c)
      atTop (𝓝 (F c))) :
    F =ᵐ[volume] logPotential μ := by
  let f := fun c => ENNReal.ofReal ‖F c-logPotential μ c‖
  let g := fun n c => ENNReal.ofReal ‖logPotential (m n) c-logPotential μ c‖
  have hf : Measurable f :=
    ENNReal.measurable_ofReal.comp (hF.sub (measurable_logPotential μ)).norm
  have hg (n : ℕ) : Measurable (g n) := ENNReal.measurable_ofReal.comp
    ((measurable_logPotential (m n)).sub (measurable_logPotential μ)).norm
  have ht : ∀ᵐ c ∂(volume : Measure ℂ), Tendsto (fun n => g n c) atTop (𝓝 (f c)) := by
    filter_upwards [ha] with c hc
    exact (ENNReal.continuous_ofReal.tendsto _).comp
      (hc.sub (tendsto_const_nhds (x := logPotential μ c))).norm
  have hBall (S : ℕ) : F =ᵐ[energyBallLaw (S:ℝ)] logPotential μ := by
    let η := energyBallLaw (S:ℝ)
    have hFatou : (∫⁻ c, f c ∂η) ≤ liminf (fun n => ∫⁻ c, g n c ∂η) atTop := by
      have hrt : ∀ᵐ c ∂η, Tendsto (fun n => g n c) atTop (𝓝 (f c)) :=
        ae_mono (show η ≤ volume from Measure.restrict_le_self) ht
      have hrf : ∀ᵐ c ∂η, f c = liminf (fun n => g n c) atTop :=
        hrt.mono (fun c hc => hc.liminf_eq.symm)
      rw [lintegral_congr_ae hrf]
      exact lintegral_liminf_le hg
    have hτ (τ : ℝ) (hτ : 0 < τ) : (∫⁻ c, f c ∂η) ≤
        ENNReal.ofReal (2*Real.pi*τ^2)+ENNReal.ofReal (2*Real.pi*τ^2) := by
      let D := ENNReal.ofReal (2*Real.pi*τ^2)
      let e := fun n => ∫⁻ c, ENNReal.ofReal ‖clippedPotential (m n) τ c-clippedPotential μ τ c‖ ∂η
      have he : Tendsto e atTop (𝓝 0) := clippedPotential_L1_tendsto h R (S:ℝ) τ hτ hM hμ
      have hE : Tendsto (fun n => D + e n + D) atTop (𝓝 (D+D)) := by
        simpa only [add_zero] using (tendsto_const_nhds.add he).add
          (tendsto_const_nhds (x := D))
      have hLe : ∀ᶠ n in atTop, (∫⁻ c, g n c ∂η) ≤ D+e n+D :=
        .of_forall (fun n => logPotential_L1_le_clipped R (S:ℝ) τ hτ hM hμ n)
      have hb := liminf_le_liminf hLe
      rw [hE.liminf_eq] at hb
      exact hFatou.trans hb
    have hz : (∫⁻ c, f c ∂η) = 0 := by
      apply le_antisymm ?_ bot_le
      let u := fun n : ℕ => 1/((n:ℝ)+1)
      have hu : Tendsto u atTop (𝓝 (0:ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
      have hzero : Tendsto (fun n => ENNReal.ofReal (2*Real.pi*(u n)^2)+
        ENNReal.ofReal (2*Real.pi*(u n)^2)) atTop (𝓝 0) := by
        have hsu := (tendsto_const_nhds (x := 2*Real.pi)).mul (hu.pow 2)
        have he := (ENNReal.continuous_ofReal.tendsto _).comp hsu
        simpa only [Function.comp_apply, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero,
          ENNReal.ofReal_zero, add_zero] using he.add he
      exact ge_of_tendsto hzero (.of_forall (fun n => hτ (u n) (by dsimp [u]; positivity)))
    filter_upwards [(lintegral_eq_zero_iff hf).1 hz] with c hc
    change ENNReal.ofReal ‖F c-logPotential μ c‖ = 0 at hc
    rw [ENNReal.ofReal_eq_zero, norm_le_zero_iff, sub_eq_zero] at hc
    exact hc
  have hh : ∀ᵐ c ∂(volume : Measure ℂ), ∀ S : ℕ, c ∈ closedBall 0 (S:ℝ) →
      F c = logPotential μ c :=
    ae_all_iff.2 (fun S => (ae_restrict_iff' isClosed_closedBall.measurableSet).1 (hBall S))
  filter_upwards [hh] with c hc
  obtain ⟨S,hS⟩ := exists_nat_ge ‖c‖
  exact hc S (by simpa only [mem_closedBall, dist_zero_right] using hS)

#print axioms logPotential_identify_weak_limit

end
end PC2675Fluctuation

