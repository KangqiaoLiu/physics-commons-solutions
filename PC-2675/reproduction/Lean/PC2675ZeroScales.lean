import PC2675AxisMeanCompare
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter MeasureTheory Set Metric
open scoped Topology ENNReal
open PC002675 PC2675Fluctuation

namespace PC2675Zero
noncomputable section

def noiseQuarter (δ : ℝ) : ℝ := δ ^ (1/4 : ℝ)
def compareSide (δ : ℝ) : ℕ := ⌊(noiseQuarter δ)⁻¹⌋₊
def compareRadius (δ : ℝ) : ℝ := (noiseQuarter δ)^2
def fillFraction (n : ℕ) : ℝ := ((n:ℝ)+1)^2/((n:ℝ)+2)^2

theorem noiseQuarter_pos {δ : ℝ} (hδ : 0 < δ) : 0 < noiseQuarter δ :=
  Real.rpow_pos_of_pos hδ _
theorem noiseQuarter_pow_four {δ : ℝ} (hδ : 0 < δ) : (noiseQuarter δ)^4 = δ := by
  unfold noiseQuarter
  rw [← Real.rpow_natCast,← Real.rpow_mul hδ.le]
  norm_num
theorem noiseQuarter_tendsto : Tendsto noiseQuarter (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h := (Real.continuousAt_rpow_const 0 (1/4) (Or.inr (by norm_num))).tendsto
  change Tendsto (fun δ : ℝ => δ ^ (1/4:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 0)
  simpa only [Real.zero_rpow (by norm_num : (1/4:ℝ) ≠ 0)] using
    h.mono_left nhdsWithin_le_nhds

theorem compareSide_tendsto : Tendsto compareSide (𝓝[>] (0:ℝ)) atTop := by
  have h := tendsto_rpow_neg_nhdsGT_zero (show -(1/4:ℝ)<0 by norm_num)
  refine (tendsto_nat_floor_atTop.comp h).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with δ hδ
  simp only [compareSide,Function.comp_def,noiseQuarter,Real.rpow_neg (le_of_lt hδ.out)]

theorem noise_pos_small_ae : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ < 1 ∧ noiseQuarter δ < 1 := by
  have hid : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  filter_upwards [eventually_mem_nhdsWithin, (tendsto_order.mp hid).2 1 zero_lt_one,
    (tendsto_order.mp noiseQuarter_tendsto).2 1 zero_lt_one] with δ ha hb hc
  exact ⟨ha,hb,hc⟩

theorem noise_over_compareRadius {δ : ℝ} (hδ : 0 < δ) : δ / compareRadius δ = compareRadius δ := by
  have hu := noiseQuarter_pos hδ
  apply (div_eq_iff (by unfold compareRadius; positivity)).2
  calc
    δ = (noiseQuarter δ)^4 := (noiseQuarter_pow_four hδ).symm
    _ = _ := by unfold compareRadius; ring

theorem compare_disk_area_tendsto :
    Tendsto (fun δ : ℝ => ((compareSide δ:ℝ)+1)^2*(Real.pi*(compareRadius δ)^2))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let g := fun δ : ℝ => Real.pi*(noiseQuarter δ+(noiseQuarter δ)^2)^2
  have hg : Tendsto g (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hh := (tendsto_const_nhds (x := Real.pi)).mul
      ((noiseQuarter_tendsto.add (noiseQuarter_tendsto.pow 2)).pow 2)
    simpa only [g,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,mul_zero] using hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
  · exact .of_forall (fun δ => by positivity)
  · filter_upwards [noise_pos_small_ae] with δ hδ
    let u := noiseQuarter δ
    have hu : 0 < u := noiseQuarter_pos hδ.1
    have hf : (compareSide δ:ℝ) ≤ u⁻¹ := Nat.floor_le (by positivity)
    have hs : ((compareSide δ:ℝ)+1)*u^2 ≤ u+u^2 := by
      calc
        _ ≤ (u⁻¹+1)*u^2 := by gcongr
        _ = _ := by field_simp [hu.ne'] <;> ring
    have hp : 0 ≤ ((compareSide δ:ℝ)+1)*u^2 := by positivity
    have hf' := pow_le_pow_left₀ hp hs 2
    calc
      _ = Real.pi*(((compareSide δ:ℝ)+1)*u^2)^2 := by dsimp only [compareRadius, u]; ring
      _ ≤ g δ := mul_le_mul_of_nonneg_left hf' Real.pi_nonneg

theorem fillFraction_bounds (n : ℕ) :
    0 ≤ fillFraction n ∧ fillFraction n ≤ 1 ∧ 1-fillFraction n ≤ 2/((n:ℝ)+2) := by
  have hn : 0 < (n:ℝ)+2 := by positivity
  refine ⟨by unfold fillFraction; positivity, ?_, ?_⟩
  · unfold fillFraction
    apply (div_le_iff₀ (sq_pos_of_pos hn)).2
    rw [one_mul]
    exact pow_le_pow_left₀ (by positivity : 0 ≤ (n:ℝ)+1) (by linarith) 2
  · unfold fillFraction
    have he : 2/((n:ℝ)+2) - (1-((n:ℝ)+1)^2/((n:ℝ)+2)^2) = 1/((n:ℝ)+2)^2 := by
      field_simp [hn.ne']; ring
    exact sub_nonneg.mp (by rw [he]; positivity)

theorem fill_shortfall_le_noiseQuarter {δ : ℝ} (hδ : 0 < δ) :
     1-fillFraction (compareSide δ) ≤ 2*noiseQuarter δ := by
  let u := noiseQuarter δ
  have hu : 0 < u := noiseQuarter_pos hδ
  have hF : u⁻¹ < (compareSide δ:ℝ)+1 := Nat.lt_floor_add_one _
  refine (fillFraction_bounds _).2.2.trans ?_
  apply (div_le_iff₀ (by positivity)).2
  have hM := mul_le_mul_of_nonneg_left (show u⁻¹ ≤ (compareSide δ:ℝ)+2 by linarith) hu.le
  rw [mul_inv_cancel₀ hu.ne'] at hM
  linarith only [hM]

theorem fill_shortfall_tendsto :
    Tendsto (fun δ => 1-fillFraction (compareSide δ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h : Tendsto (fun δ => 2*noiseQuarter δ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (2:ℝ))).mul noiseQuarter_tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall (fun δ => sub_nonneg.mpr (fillFraction_bounds _).2.1))
    (noise_pos_small_ae.mono fun δ hδ => fill_shortfall_le_noiseQuarter hδ.1)

theorem fill_shortfall_log_tendsto :
    Tendsto (fun δ => (1-fillFraction (compareSide δ))*(1-Real.log δ))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hLog := tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : 0 < (1/4:ℝ))
  have H : Tendsto (fun δ : ℝ => 2*(noiseQuarter δ-Real.log δ*noiseQuarter δ))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [noiseQuarter,mul_zero,sub_zero] using
      (tendsto_const_nhds (x := (2:ℝ))).mul (noiseQuarter_tendsto.sub hLog)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H ?_ ?_
  · filter_upwards [noise_pos_small_ae] with δ hδ
    exact mul_nonneg (sub_nonneg.mpr (fillFraction_bounds _).2.1)
      (by have hL := Real.log_nonpos hδ.1.le hδ.2.1.le; linarith)
  · filter_upwards [noise_pos_small_ae] with δ hδ
    have hp : 0 ≤ 1-Real.log δ := by have hL := Real.log_nonpos hδ.1.le hδ.2.1.le; linarith
    calc
      _ ≤ 2*noiseQuarter δ*(1-Real.log δ) :=
        mul_le_mul_of_nonneg_right (fill_shortfall_le_noiseQuarter hδ.1) hp
      _ = _ := by ring

theorem ofReal_tendsto_zero {α : Type*} {l : Filter α} {f : α → ℝ}
    (h : Tendsto f l (𝓝 0)) : Tendsto (fun x => ENNReal.ofReal (f x)) l (𝓝 0) := by
  simpa only [Function.comp_def,ENNReal.ofReal_zero] using
    (ENNReal.continuous_ofReal.tendsto (0:ℝ)).comp h

theorem axisCompareBudget_tendsto (S τ : ℝ) :
    Tendsto (fun δ => axisCompareBudget (compareSide δ) S δ (compareRadius δ) τ)
      (𝓝[>] (0:ℝ))
      (𝓝 (ENNReal.ofReal (2*Real.pi*τ^2)+ENNReal.ofReal (2*Real.pi*τ^2))) := by
  have hn : Tendsto (fun δ => compareRadius δ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [compareRadius,zero_pow (by decide : (2:ℕ) ≠ 0)] using noiseQuarter_tendsto.pow 2
  have hl : Tendsto (fun δ => -Real.log (1-δ/compareRadius δ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hOne : Tendsto (fun δ => 1-compareRadius δ) (𝓝[>] (0:ℝ)) (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub hn
    have hh : Tendsto (fun δ => -Real.log (1-compareRadius δ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa only [Function.comp_def,Real.log_one,neg_zero] using
        ((Real.continuousAt_log one_ne_zero).tendsto.comp hOne).neg
    refine hh.congr' ?_
    filter_upwards [noise_pos_small_ae] with δ hδ
    rw [noise_over_compareRadius hδ.1]
  have hJ := ENNReal.Tendsto.const_mul (ofReal_tendsto_zero hl)
    (a := energyBallLaw S univ) (Or.inr (measure_lt_top (energyBallLaw S) univ).ne)
  have hA := ENNReal.Tendsto.mul_const (ofReal_tendsto_zero compare_disk_area_tendsto)
    (b := ENNReal.ofReal (2*clipDiskBound S 4 τ)) (Or.inr ENNReal.ofReal_ne_top)
  simpa only [axisCompareBudget,mul_zero,zero_mul,zero_add] using
    ((hJ.add hA).add (tendsto_const_nhds (x := ENNReal.ofReal (2*Real.pi*τ^2)))).add
      (tendsto_const_nhds (x := ENNReal.ofReal (2*Real.pi*τ^2)))

theorem compare_mean_to_clean_limit (S : ℝ) :
    Tendsto (fun δ => potentialDist S (fun E => axisMeanPotential (compareSide δ) E δ)
        (logPotential (cleanGridLaw (compareSide δ)))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun a ha => (not_lt_of_ge (show (0:ℝ≥0∞) ≤ a from zero_le) ha).elim, fun e he => ?_⟩
  obtain ⟨τ,hτ,hε⟩ := clip_const_small he
  have h := (tendsto_order.mp (axisCompareBudget_tendsto S τ)).2 e hε
  filter_upwards [h,noise_pos_small_ae] with δ hA hδ
  have hη : 0 < compareRadius δ := sq_pos_of_pos (noiseQuarter_pos hδ.1)
  have hdiv : δ/compareRadius δ < 1 := by
    rw [noise_over_compareRadius hδ.1,compareRadius]
    nlinarith only [hδ.2.2, noiseQuarter_pos hδ.1,
      mul_pos (sub_pos.mpr hδ.2.2) (show 0 < noiseQuarter δ+1 by linarith [noiseQuarter_pos hδ.1])]
  exact (axisMeanPotential_dist_le _ S δ _ τ hδ.1 hδ.2.1.le hη hdiv hτ).trans_lt hA

theorem mean_to_bloch_limit (S : ℝ) :
    Tendsto (fun δ => potentialDist S (fun E => axisMeanPotential (compareSide δ) E δ)
      (logPotential blochLaw)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hQ := (logPotential_L1_tendsto_of_weak cleanGridLaw_tendsto 3 S
    cleanGridLaw_ae_norm_le_three blochLaw_ae_norm_le_three).comp compareSide_tendsto
  have hSum : Tendsto (fun δ => potentialDist S (fun E => axisMeanPotential (compareSide δ) E δ)
      (logPotential (cleanGridLaw (compareSide δ))) +
      potentialDist S (logPotential (cleanGridLaw (compareSide δ))) (logPotential blochLaw))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by simpa only [zero_add,Function.comp_def] using
        (compare_mean_to_clean_limit S).add hQ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum
    (.of_forall fun _ => zero_le) (.of_forall fun δ => ?_)
  apply potentialDist_triangle S _ (measurable_logPotential _)
  simpa only [axisMeanPotential_eq_integral] using
    (measurable_axisSamplePotential (compareSide δ) δ).stronglyMeasurable.integral_prod_right'.measurable

#print axioms mean_to_bloch_limit
#print axioms fill_shortfall_log_tendsto

end
end PC2675Zero
