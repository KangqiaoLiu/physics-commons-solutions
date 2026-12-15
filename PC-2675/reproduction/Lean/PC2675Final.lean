import PC2675ZeroPressure
import PC2675FrozenBlochSupport
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace PC002675

open PC2675Zero PC2675Fluctuation

noncomputable def frozenDisorderLaw (δ : ℝ) : ProbabilityMeasure ℂ :=
  if hδ : 0 < δ then Classical.choose (frozen_exists_fixed_spectral_limit δ hδ) else blochLaw

theorem frozenDisorderLaw_spec (δ : ℝ) (hδ : 0 < δ) :
      (∀ᵐ z ∂(frozenDisorderLaw δ : Measure ℂ), ‖z‖ ≤ 5+δ) ∧
      fixedDisorderPressure δ =ᵐ[volume] logPotential (frozenDisorderLaw δ) ∧
      ∀ a b : ℕ, 0 < a → 0 < b →
        ∀ᵐ ω ∂disorderLaw,
          Tendsto (fun L : ℕ => spectralMeasure (finiteHamiltonian a b L δ ω)) atTop
            (𝓝 (frozenDisorderLaw δ)) := by
  unfold frozenDisorderLaw
  rw [dite_eq_left hδ]
  exact Classical.choose_spec (frozen_exists_fixed_spectral_limit δ hδ)

theorem frozenDisorderLaw_tendsto_bloch :
    Tendsto frozenDisorderLaw (𝓝[>] (0:ℝ)) (𝓝 blochLaw) := by
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro x hx
  let m : ℕ → ProbabilityMeasure ℂ := fun n =>
    if 0 < x n ∧ x n ≤ 1 then frozenDisorderLaw (x n) else blochLaw
  have hS (n : ℕ) : ∀ᵐ z ∂(m n : Measure ℂ), ‖z‖ ≤ 6 := by
    by_cases hh : 0 < x n ∧ x n ≤ 1
    · simp only [m,ite_eq_left hh]
      exact ((frozenDisorderLaw_spec _ hh.1).1).mono (fun z hz => hz.trans (by linarith only [hh.2]))
    · simp only [m,ite_eq_right hh]
      exact blochLaw_ae_norm_le_three.mono (fun _ hz => hz.trans (by norm_num))
  have hB : ∀ᵐ z ∂(blochLaw : Measure ℂ), ‖z‖ ≤ 6 :=
    blochLaw_ae_norm_le_three.mono (fun _ hz => hz.trans (by norm_num))
  have hp : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ ≤ 1 :=
    noise_pos_small_ae.mono (fun _ hh => ⟨hh.1,hh.2.1.le⟩)
  have hE : ∀ᶠ n in atTop, 0 < x n ∧ x n ≤ 1 := hx.eventually hp
  have hL (S : ℕ) : Tendsto
      (fun n => potentialDist S (logPotential (m n)) (logPotential blochLaw)) atTop (𝓝 0) := by
    refine ((pressure_bloch_local_L1 S).comp hx).congr' ?_
    filter_upwards [hE] with n hn
    simp only [Function.comp_def,m,ite_eq_left hn]
    exact potentialDist_congr (frozenDisorderLaw_spec _ hn.1).2.1 Filter.EventuallyEq.rfl
  refine (weak_tendsto_of_logPotential_L1 m blochLaw 6 hS hB hL).congr' ?_
  filter_upwards [hE] with n hn
  simp only [m,ite_eq_left hn,Function.comp_def]

end PC002675

open PC002675 in
theorem rhombus_disorder_amoeba_exact (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ∃ (limit : ℝ → ProbabilityMeasure ℂ) (zeroLimit : ProbabilityMeasure ℂ),
      (∀ δ > 0, ∀ᵐ ω ∂disorderLaw,
        Tendsto (fun L : ℕ => spectralMeasure (finiteHamiltonian a b L δ ω))
          atTop (𝓝 (limit δ))) ∧
      Tendsto limit (𝓝[>] (0 : ℝ)) (𝓝 zeroLimit) ∧
      (zeroLimit : Measure ℂ).support = amoebaSpectrum := by
  exact ⟨frozenDisorderLaw,PC2675Zero.blochLaw,fun δ hδ =>
    (frozenDisorderLaw_spec δ hδ).2.2 a b ha hb,
    frozenDisorderLaw_tendsto_bloch,frozen_amoeba_eq_blochLaw_support.symm⟩

#print axioms rhombus_disorder_amoeba_exact
