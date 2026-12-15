import PC2675FrozenWeak

open Filter MeasureTheory Set Metric
open scoped Topology ENNReal

namespace PC2675Fluctuation
noncomputable section

def potentialDist (S : ℝ) (f g : ℂ → ℝ) : ℝ≥0∞ :=
  ∫⁻ c, ENNReal.ofReal ‖f c-g c‖ ∂energyBallLaw S

theorem potentialDist_symm (S : ℝ) (f g : ℂ → ℝ) :
    potentialDist S f g = potentialDist S g f := by
  unfold potentialDist
  simp only [norm_sub_rev]

theorem potentialDist_triangle (S : ℝ) {f g h : ℂ → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    potentialDist S f h ≤ potentialDist S f g + potentialDist S g h := by
  unfold potentialDist
  have hm : Measurable (fun c => ENNReal.ofReal ‖f c-g c‖) := ENNReal.measurable_ofReal.comp (hf.sub hg).norm
  rw [← lintegral_add_left hm]
  apply lintegral_mono
  intro c
  change ENNReal.ofReal ‖f c-h c‖ ≤ ENNReal.ofReal ‖f c-g c‖ + ENNReal.ofReal ‖g c-h c‖
  rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = ‖(f c-g c)+(g c-h c)‖ := by rw [sub_add_sub_cancel]
    _ ≤ _ := norm_add_le _ _

theorem potentialDist_congr {S : ℝ} {f g f' g' : ℂ → ℝ}
    (hf : f =ᵐ[volume] f') (hg : g =ᵐ[volume] g') :
    potentialDist S f g = potentialDist S f' g' := by
  refine lintegral_congr_ae ?_
  have hfr : f =ᵐ[energyBallLaw S] f' := ae_mono Measure.restrict_le_self hf
  have hgr : g =ᵐ[energyBallLaw S] g' := ae_mono Measure.restrict_le_self hg
  filter_upwards [hfr,hgr] with c hc hc'
  rw [hc,hc']

theorem ae_eq_of_potentialDist_zero {f g : ℂ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ S : ℕ, potentialDist S f g = 0) : f =ᵐ[volume] g := by
  have hm : Measurable (fun c => ENNReal.ofReal ‖f c-g c‖) :=
    ENNReal.measurable_ofReal.comp (hf.sub hg).norm
  have hB (S : ℕ) : f =ᵐ[energyBallLaw (S:ℝ)] g := by
    filter_upwards [(lintegral_eq_zero_iff hm).1 (h S)] with c hc
    change ENNReal.ofReal ‖f c-g c‖ = 0 at hc
    rwa [ENNReal.ofReal_eq_zero,norm_le_zero_iff,sub_eq_zero] at hc
  have hA : ∀ᵐ c ∂(volume : Measure ℂ), ∀ S : ℕ, c ∈ closedBall 0 (S:ℝ) → f c=g c :=
    ae_all_iff.2 (fun S => (ae_restrict_iff' isClosed_closedBall.measurableSet).1 (hB S))
  filter_upwards [hA] with c hc
  obtain ⟨S,hS⟩ := exists_nat_ge ‖c‖
  exact hc S (by simpa only [mem_closedBall,dist_zero_right] using hS)

theorem clip_const_small {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ τ > (0:ℝ), ENNReal.ofReal (2*Real.pi*τ^2)+ENNReal.ofReal (2*Real.pi*τ^2) < ε := by
  let τn := fun n : ℕ => 1/((n:ℝ)+1)
  have hτn : Tendsto τn atTop (𝓝 (0:ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hR := (tendsto_const_nhds (x := 2*Real.pi)).mul (hτn.pow 2)
  have hA' := (ENNReal.continuous_ofReal.tendsto _).comp hR
  have hA : Tendsto (fun n => ENNReal.ofReal (2*Real.pi*(τn n)^2)) atTop (𝓝 (0:ℝ≥0∞)) := by
    simpa only [Function.comp_def, zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,ENNReal.ofReal_zero] using hA'
  have hB : Tendsto (fun n => ENNReal.ofReal (2*Real.pi*(τn n)^2) +
      ENNReal.ofReal (2*Real.pi*(τn n)^2)) atTop (𝓝 0) := by simpa only [add_zero] using hA.add hA
  obtain ⟨n,hn⟩ := ((tendsto_order.mp hB).2 ε hε).exists
  exact ⟨τn n, by dsimp [τn]; positivity,hn⟩

theorem logPotential_L1_tendsto_of_weak {m : ℕ → ProbabilityMeasure ℂ} {μ : ProbabilityMeasure ℂ}
    (h : Tendsto m atTop (𝓝 μ)) (R S : ℝ)
    (hM : ∀ n, ∀ᵐ z ∂(m n : Measure ℂ), ‖z‖ ≤ R)
    (hμ : ∀ᵐ z ∂(μ : Measure ℂ), ‖z‖ ≤ R) :
    Tendsto (fun n => potentialDist S (logPotential (m n)) (logPotential μ)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun a ha => (not_lt_of_ge (show (0:ℝ≥0∞) ≤ a from zero_le) ha).elim, fun e he => ?_⟩
  obtain ⟨τ,hτ,hSmall⟩ := clip_const_small he
  let D := ENNReal.ofReal (2*Real.pi*τ^2)
  let eN := fun n => potentialDist S (clippedPotential (m n) τ) (clippedPotential μ τ)
  have hD : Tendsto eN atTop (𝓝 0) := clippedPotential_L1_tendsto h R S τ hτ hM hμ
  have hS : Tendsto (fun n => D + eN n + D) atTop (𝓝 (D+D)) := by
    simpa only [add_zero] using (tendsto_const_nhds.add hD).add (tendsto_const_nhds (x:=D))
  filter_upwards [(tendsto_order.mp hS).2 e hSmall] with n hn
  exact (logPotential_L1_le_clipped R S τ hτ hM hμ n).trans_lt hn

/-- Uniformly tight compact spectral measures are pinned by local L¹
convergence of their potentials, without extracting an a.e.-convergent energy
subsequence. -/
theorem weak_tendsto_of_logPotential_L1 (m : ℕ → ProbabilityMeasure ℂ) (μ : ProbabilityMeasure ℂ)
    (R : ℝ) (hM : ∀ n, ∀ᵐ z ∂(m n : Measure ℂ), ‖z‖ ≤ R)
    (hμ : ∀ᵐ z ∂(μ : Measure ℂ), ‖z‖ ≤ R)
    (hL : ∀ S : ℕ, Tendsto (fun n => potentialDist S (logPotential (m n)) (logPotential μ))
      atTop (𝓝 0)) :
    Tendsto m atTop (𝓝 μ) := by
  have hS := ballProbabilities_compact R
  have hm (n : ℕ) := (mem_ballProbabilities_iff (m n) R).2 (hM n)
  refine hS.tendsto_nhds_of_unique_mapClusterPt (.of_forall hm) ?_
  intro ν hν hCl
  have hN := (mem_ballProbabilities_iff ν R).1 hν
  obtain ⟨φ,hφ,hCon⟩ := hCl.tendsto_subseq
  have hEq : logPotential ν =ᵐ[(volume : Measure ℂ)] logPotential μ := by
    refine ae_eq_of_potentialDist_zero (measurable_logPotential ν) (measurable_logPotential μ) (fun S => ?_)
    let A := fun n => potentialDist S (logPotential (m (φ n))) (logPotential ν)
    let B := fun n => potentialDist S (logPotential (m (φ n))) (logPotential μ)
    have hA : Tendsto A atTop (𝓝 0) := logPotential_L1_tendsto_of_weak hCon R S
      (fun n => hM (φ n)) hN
    have hB : Tendsto B atTop (𝓝 0) := (hL S).comp hφ.tendsto_atTop
    have hZ : Tendsto (fun n => A n+B n) atTop (𝓝 0) := by simpa only [zero_add] using hA.add hB
    refine le_antisymm (ge_of_tendsto hZ (.of_forall (fun n => ?_))) zero_le
    have hTri := potentialDist_triangle S (f := logPotential ν)
      (g := logPotential (m (φ n))) (h := logPotential μ)
      (measurable_logPotential ν) (measurable_logPotential (m (φ n)))
    rwa [potentialDist_symm S (logPotential ν) (logPotential (m (φ n)))] at hTri
  exact ProbabilityMeasure.toMeasure_injective
    (measure_eq_of_logPotential_ae_eq ν μ R hN hμ hEq)

#print axioms weak_tendsto_of_logPotential_L1

end
end PC2675Fluctuation

