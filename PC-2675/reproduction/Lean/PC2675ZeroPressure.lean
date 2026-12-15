import PC2675ZeroScales

open Filter MeasureTheory Set Metric
open scoped Topology ENNReal
open PC002675 PC2675Fluctuation

namespace PC2675Zero
noncomputable section

theorem pressure_le_bloch_clipped (δ τ : ℝ) (hδ : 0 < δ) (hτ : 0 < τ) (E : ℂ) :
    fixedDisorderPressure δ E ≤ clippedPotential blochLaw τ E+Real.log (1+δ/τ) := by
  have hA : Tendsto (fun n => axisMeanPotential n E δ) atTop
      (𝓝 (fixedDisorderPressure δ E)) := by
    simpa only [axisMeanPotential, Nat.cast_succ, fixedDisorderPressure] using
      axis_expected_logDet_tendsto E δ hδ
  have hB := (clippedPotential_tendsto cleanGridLaw_tendsto 3 τ hτ
    cleanGridLaw_ae_norm_le_three blochLaw_ae_norm_le_three E).add
    (tendsto_const_nhds (x := Real.log (1+δ/τ)))
  apply le_of_tendsto_of_tendsto hA hB (.of_forall fun n => ?_)
  have h := axis_expected_logdet_upper (n+1) (by omega) E δ τ hδ hτ
  change axisMeanPotential n E δ ≤ clippedPotential (cleanGridLaw n) τ E + Real.log (1+δ/τ)
  rw [clippedPotential,cleanGridLaw_integral]
  simp only [norm_sub_rev E]
  unfold axisMeanPotential
  apply (div_le_iff₀ (by positivity)).2
  have hd : ((n:ℝ)+1)^2 ≠ 0 := by positivity
  simp only [Nat.cast_succ] at h
  rw [add_mul,div_mul_cancel₀ _ hd,mul_comm (Real.log _)]
  exact h

theorem pressure_ge_axis_tile (δ : ℝ) (hδ : 0 < δ) (E : ℂ) (n : ℕ) :
    fillFraction n * axisMeanPotential n E δ+(1-fillFraction n)*(Real.log δ-1) ≤
      fixedDisorderPressure δ E := by
  unfold fixedDisorderPressure
  have h := le_csSup (squareTiles_bddAbove E δ hδ) (mem_range_self n)
  refine (le_of_eq ?_).trans (add_le_add h le_rfl)
  simp only [squareTiles,sitePressure,axisSquare_card,Nat.cast_pow,Nat.cast_succ,
    fillFraction,axisMeanPotential]
  have h1 : ((n:ℝ)+1) ≠ 0 := by positivity
  have h2 : ((n:ℝ)+1+1) ≠ 0 := by positivity
  have h3 : ((n:ℝ)+2) ≠ 0 := by positivity
  rw [show (n:ℝ)+1+1=(n:ℝ)+2 by ring] at h2 ⊢
  field_simp
  <;> ring

theorem logPotential_L1_finite (μ : ProbabilityMeasure ℂ) (R S : ℝ)
    (hμ : ∀ᵐ z ∂(μ : Measure ℂ), ‖z‖ ≤ R) :
    (∫⁻ c, ENNReal.ofReal ‖logPotential μ c‖ ∂energyBallLaw S) ≠ ∞ := by
  let A := fun c : ℂ => ∫⁻ z, logLoss 1 (c-z) ∂(μ : Measure ℂ)
  let C := ENNReal.ofReal (clipDiskBound S R 1)
  let β := energyBallLaw S
  have hA := ae_mono (μ := β) Measure.restrict_le_self
    (potential_clip_loss_pointwise μ 1 R (by norm_num) hμ)
  have hball : ∀ᵐ c ∂β, c ∈ closedBall 0 S := ae_restrict_mem isClosed_closedBall.measurableSet
  have hb : ∀ᵐ c ∂β, ENNReal.ofReal ‖logPotential μ c‖ ≤ C+A c := by
    filter_upwards [hA,hball] with c hca hc
    have hC := ENNReal.ofReal_le_ofReal (clippedPotential_norm_le μ 1 R S (by norm_num) hμ c
      (by simpa only [mem_closedBall,dist_zero_right] using hc))
    have h := ENNReal.ofReal_le_ofReal (norm_add_le
      (logPotential μ c-clippedPotential μ 1 c) (clippedPotential μ 1 c))
    rw [sub_add_cancel,ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
      norm_sub_rev (logPotential μ c) (clippedPotential μ 1 c)] at h
    exact h.trans ((add_le_add hca hC).trans_eq (add_comm _ _))
  have hI : (∫⁻ c, A c ∂β) ≤ ENNReal.ofReal (2*Real.pi*1^2) :=
    (lintegral_mono' Measure.restrict_le_self le_rfl).trans
      (lintegral_logLoss_over_measure μ 1 (by norm_num))
  have hP : (∫⁻ c, C+A c ∂β) ≤ C * β univ+ENNReal.ofReal (2*Real.pi*1^2) := by
    rw [lintegral_add_left measurable_const,lintegral_const]
    exact add_le_add le_rfl hI
  exact ((lintegral_mono_ae hb).trans_lt (hP.trans_lt
    (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _), ENNReal.ofReal_lt_top⟩))).ne

theorem pressure_dist_bound (δ τ S : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hτ : 0 < τ) :
    potentialDist S (fixedDisorderPressure δ) (logPotential blochLaw) ≤
      ENNReal.ofReal (2*Real.pi*τ^2) +
      energyBallLaw S univ*ENNReal.ofReal (Real.log (1+δ/τ)) +
      potentialDist S (fun E => axisMeanPotential (compareSide δ) E δ) (logPotential blochLaw) +
      ENNReal.ofReal (1-fillFraction (compareSide δ)) *
        (∫⁻ c, ENNReal.ofReal ‖logPotential blochLaw c‖ ∂energyBallLaw S) +
      energyBallLaw S univ*ENNReal.ofReal ((1-fillFraction (compareSide δ))*(1-Real.log δ)) := by
  let β := energyBallLaw S
  let P := fixedDisorderPressure δ
  let m := compareSide δ
  let V := logPotential blochLaw
  let A := fun E => axisMeanPotential m E δ
  let s := 1-fillFraction m
  let D := fun c : ℂ => ∫⁻ z, logLoss τ (c-z) ∂(blochLaw : Measure ℂ)
  let C := Real.log (1+δ/τ)
  let F := fun c => ENNReal.ofReal ‖A c-V c‖
  let W := fun c => ENNReal.ofReal ‖V c‖
  let T := s*(1-Real.log δ)
  have hs : 0 ≤ s := sub_nonneg.mpr (fillFraction_bounds _).2.1
  have hL : 0 ≤ 1-Real.log δ := by
    linarith only [Real.log_nonpos hδ.le hδ1]
  have hC : 0 ≤ C := Real.log_nonneg (by have := div_pos hδ hτ; linarith)
  have hT : 0 ≤ T := mul_nonneg hs hL
  have hD := ae_mono (μ := β) Measure.restrict_le_self
    (potential_clip_loss_pointwise blochLaw τ 3 hτ blochLaw_ae_norm_le_three)
  have hBound : ∀ᵐ c ∂β, ENNReal.ofReal ‖P c-V c‖ ≤
      D c+ENNReal.ofReal C+F c+ENNReal.ofReal s*W c+ENNReal.ofReal T := by
    filter_upwards [hD] with c hc
    have hu := pressure_le_bloch_clipped δ τ hδ hτ c
    have hl := pressure_ge_axis_tile δ hδ c m
    change P c ≤ clippedPotential blochLaw τ c+C at hu
    change fillFraction m*A c+s*(Real.log δ-1) ≤ P c at hl
    have hf := fillFraction_bounds m
    have hUpper : P c-V c ≤ ‖clippedPotential blochLaw τ c-V c‖+C := by
      rw [Real.norm_eq_abs]
      have hle := le_abs_self (clippedPotential blochLaw τ c-V c)
      linarith only [hu,hle]
    have hw : fillFraction m*(V c-A c) ≤ ‖A c-V c‖ := by
      rw [Real.norm_eq_abs,abs_sub_comm]
      exact (mul_le_mul_of_nonneg_left (le_abs_self (V c-A c)) hf.1).trans
        ((mul_le_mul_of_nonneg_right hf.2.1 (abs_nonneg _)).trans_eq (one_mul _))
    have hLower : V c-P c ≤ ‖A c-V c‖+s*‖V c‖+T := by
      have hW := mul_le_mul_of_nonneg_left (show V c ≤ ‖V c‖ by rw [Real.norm_eq_abs]; exact le_abs_self _) hs
      have hE : V c - (fillFraction m*A c+s*(Real.log δ-1)) =
          fillFraction m*(V c-A c)+s*V c+T := by unfold s T; ring
      calc
        _ ≤ V c-(fillFraction m*A c+s*(Real.log δ-1)) := sub_le_sub_left hl _
        _ = _ := hE
        _ ≤ _ := add_le_add (add_le_add hw hW) le_rfl
    let R := ‖clippedPotential blochLaw τ c-V c‖+C+‖A c-V c‖+s*‖V c‖+T
    have hU : 0 ≤ ‖clippedPotential blochLaw τ c-V c‖+C :=
      add_nonneg (norm_nonneg _) hC
    have hR : ‖P c-V c‖ ≤ R := by
      rw [Real.norm_eq_abs]
      dsimp only [R]
      refine abs_le.mpr ⟨?_,?_⟩
      · linarith only [hLower,hU]
      · linarith only [hUpper,norm_nonneg (A c-V c),mul_nonneg hs (norm_nonneg (V c)),hT]
    have h := ENNReal.ofReal_le_ofReal hR
    dsimp only [R] at h
    rw [ENNReal.ofReal_add (add_nonneg (add_nonneg hU (norm_nonneg _))
        (mul_nonneg hs (norm_nonneg _))) hT,
      ENNReal.ofReal_add (add_nonneg hU (norm_nonneg _)) (mul_nonneg hs (norm_nonneg _)),
      ENNReal.ofReal_add hU (norm_nonneg _),
      ENNReal.ofReal_add (norm_nonneg _) hC,ENNReal.ofReal_mul hs] at h
    exact h.trans (add_le_add (add_le_add (add_le_add (add_le_add hc le_rfl) le_rfl) le_rfl) le_rfl)
  have hI : (∫⁻ c, D c ∂β) ≤ ENNReal.ofReal (2*Real.pi*τ^2) :=
    (lintegral_mono' Measure.restrict_le_self le_rfl).trans (lintegral_logLoss_over_measure blochLaw τ hτ)
  have hW : Measurable W := ENNReal.measurable_ofReal.comp (measurable_logPotential _).norm
  have hSW : Measurable (fun c => ENNReal.ofReal s * W c) := measurable_const.mul hW
  have hDC : Measurable (fun c => D c+ENNReal.ofReal C) :=
    (measurable_integratedLogLoss blochLaw τ).add measurable_const
  calc
    _ ≤ ∫⁻ c, D c+ENNReal.ofReal C+F c+ENNReal.ofReal s*W c+ENNReal.ofReal T ∂β :=
      lintegral_mono_ae hBound
    _ = (∫⁻ c, D c ∂β)+β univ*ENNReal.ofReal C+(∫⁻ c, F c ∂β)+
        ENNReal.ofReal s*(∫⁻ c, W c ∂β)+β univ*ENNReal.ofReal T := by
      rw [lintegral_add_right _ measurable_const,lintegral_add_right _ hSW,
        lintegral_add_left hDC,
        lintegral_add_right _ measurable_const,lintegral_const_mul _ hW,lintegral_const,lintegral_const]
      ac_rfl
    _ ≤ _ := add_le_add (add_le_add (add_le_add (add_le_add hI le_rfl) le_rfl) le_rfl) le_rfl

theorem pressure_bloch_local_L1 (S : ℝ) :
    Tendsto (fun δ => potentialDist S (fixedDisorderPressure δ) (logPotential blochLaw))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let β := energyBallLaw S
  let I := ∫⁻ c, ENNReal.ofReal ‖logPotential blochLaw c‖ ∂β
  have hI : I ≠ ∞ := logPotential_L1_finite blochLaw 3 S blochLaw_ae_norm_le_three
  have hf : β univ ≠ ∞ := (measure_lt_top β univ).ne
  apply tendsto_order.mpr
  refine ⟨fun a ha => (not_lt_of_ge (show (0:ℝ≥0∞) ≤ a from zero_le) ha).elim, fun e he => ?_⟩
  obtain ⟨τ,hτ,hSmall'⟩ := clip_const_small he
  let M := ENNReal.ofReal (2*Real.pi*τ^2)
  have hSmall : M < e := lt_of_le_of_lt le_self_add hSmall'
  have hl : Tendsto (fun δ : ℝ => Real.log (1+δ/τ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h0 : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0:ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have h1 : Tendsto (fun δ : ℝ => 1+δ/τ) (𝓝[>] (0:ℝ)) (𝓝 1) := by
      simpa only [zero_div,add_zero] using
        (tendsto_const_nhds (x := (1:ℝ))).add (h0.div_const τ)
    simpa only [Function.comp_def,Real.log_one] using (Real.continuousAt_log one_ne_zero).tendsto.comp h1
  have hB := ENNReal.Tendsto.const_mul (ofReal_tendsto_zero hl) (a := β univ) (Or.inr hf)
  have hM := mean_to_bloch_limit S
  have hS := ENNReal.Tendsto.mul_const (ofReal_tendsto_zero fill_shortfall_tendsto) (b := I) (Or.inr hI)
  have hT := ENNReal.Tendsto.const_mul (ofReal_tendsto_zero fill_shortfall_log_tendsto)
    (a := β univ) (Or.inr hf)
  have hSum : Tendsto (fun δ : ℝ => M+β univ*ENNReal.ofReal (Real.log (1+δ/τ))+
      potentialDist S (fun E => axisMeanPotential (compareSide δ) E δ) (logPotential blochLaw)+
      ENNReal.ofReal (1-fillFraction (compareSide δ))*I+
      β univ*ENNReal.ofReal ((1-fillFraction (compareSide δ))*(1-Real.log δ)))
      (𝓝[>] (0:ℝ)) (𝓝 M) := by
    simpa only [mul_zero,zero_mul,add_zero] using
      ((((tendsto_const_nhds (x:=M)).add hB).add hM).add hS).add hT
  filter_upwards [(tendsto_order.mp hSum).2 e hSmall,noise_pos_small_ae] with δ hh hδ
  exact (pressure_dist_bound δ τ S hδ.1 hδ.2.1.le hτ).trans_lt hh

#print axioms pressure_bloch_local_L1

end
end PC2675Zero
