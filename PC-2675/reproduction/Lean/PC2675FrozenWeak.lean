import PC2675PotentialIdentify
import PC2675SpectralSupport
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace PC2675Fluctuation
noncomputable section

def ballProbabilities (R : ℝ) : Set (ProbabilityMeasure ℂ) :=
  {μ | μ (closedBall (0:ℂ) R)ᶜ = 0}

theorem ballProbabilities_compact (R : ℝ) : IsCompact (ballProbabilities R) := by
  have h := isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
    (K := fun _ : ℕ => closedBall (0:ℂ) R) (u := fun _ => 0)
    tendsto_const_nhds (fun _ => isCompact_closedBall _ _) (Or.inr (monotone_const))
  simpa only [ballProbabilities, nonpos_iff_eq_zero, forall_const] using h

theorem mem_ballProbabilities_iff (μ : ProbabilityMeasure ℂ) (R : ℝ) :
    μ ∈ ballProbabilities R ↔ ∀ᵐ z ∂(μ : Measure ℂ), ‖z‖ ≤ R := by
  change μ (closedBall (0:ℂ) R)ᶜ = 0 ↔ _
  rw [ProbabilityMeasure.null_iff_toMeasure_null, ae_iff]
  have hEq : (closedBall (0:ℂ) R)ᶜ = {z : ℂ | ¬ ‖z‖ ≤ R} := by
    ext z
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, mem_ofPred_eq]
  rw [hEq]

/-- The compact-support version of the logarithmic-potential method:
pointwise a.e. convergence of logarithmic potentials uniquely fixes weak convergence. -/
theorem weak_convergence_of_logPotential_ae_limit (m : ℕ → ProbabilityMeasure ℂ)
    (R : ℝ) (hM : ∀ n, ∀ᵐ z ∂(m n : Measure ℂ), ‖z‖ ≤ R)
    {F : ℂ → ℝ} (hF : Measurable F)
    (ha : ∀ᵐ c ∂(volume : Measure ℂ), Tendsto (fun n => logPotential (m n) c)
      atTop (𝓝 (F c))) :
    ∃ μ : ProbabilityMeasure ℂ, (∀ᵐ z ∂(μ : Measure ℂ), ‖z‖ ≤ R) ∧
      (F =ᵐ[volume] logPotential μ) ∧ Tendsto m atTop (𝓝 μ) := by
  have hS := ballProbabilities_compact R
  have hm (n : ℕ) := (mem_ballProbabilities_iff (m n) R).2 (hM n)
  obtain ⟨μ,hμ,φ,hφ,hL⟩ := hS.tendsto_subseq hm
  have hp := (mem_ballProbabilities_iff μ R).1 hμ
  have haSub (ψ : ℕ → ℕ) (hψ : StrictMono ψ) :
      ∀ᵐ c ∂(volume : Measure ℂ), Tendsto (fun n => logPotential (m (ψ n)) c)
        atTop (𝓝 (F c)) := ha.mono (fun c hc => hc.comp hψ.tendsto_atTop)
  have hμF := logPotential_identify_weak_limit hL R (fun n => hM (φ n)) hp hF (haSub φ hφ)
  refine ⟨μ,hp,hμF, hS.tendsto_nhds_of_unique_mapClusterPt (.of_forall hm) ?_⟩
  intro ν hν hCl
  obtain ⟨ψ,hψ,hLν⟩ := hCl.tendsto_subseq
  have hνp := (mem_ballProbabilities_iff ν R).1 hν
  have hνF := logPotential_identify_weak_limit hLν R (fun n => hM (ψ n)) hνp hF (haSub ψ hψ)
  exact ProbabilityMeasure.toMeasure_injective
    (measure_eq_of_logPotential_ae_eq ν μ R hνp hp (hνF.symm.trans hμF))

#print axioms weak_convergence_of_logPotential_ae_limit

end
end PC2675Fluctuation

namespace PC002675
open PC2675Fluctuation
noncomputable section

theorem frozen_ae_exists_spectral_limit (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᵐ ω ∂disorderLaw, ∃ μ : ProbabilityMeasure ℂ, (∀ᵐ z ∂(μ : Measure ℂ), ‖z‖ ≤ 5+δ) ∧
    fixedDisorderPressure δ =ᵐ[volume] logPotential μ ∧
      Tendsto (fun L : ℕ => spectralMeasure (finiteHamiltonian a b L δ ω)) atTop (𝓝 μ) := by
  filter_upwards [frozen_spectral_measures_bounded a b δ hδ,
    frozen_spectral_logPotential_ae_ae_limit a b ha hb δ hδ] with ω hω hP
  exact weak_convergence_of_logPotential_ae_limit _ (5+δ) hω (fixedDisorderPressure_measurable δ hδ) hP

/-- First official limit, retaining exactly the same field, all positive a,b, and a
deterministic limit independent of rhombus shape. The limit δ↓0 is separate. -/
theorem frozen_exists_fixed_spectral_limit (δ : ℝ) (hδ : 0 < δ) :
    ∃ μ : ProbabilityMeasure ℂ,
      (∀ᵐ z ∂(μ : Measure ℂ), ‖z‖ ≤ 5+δ) ∧
      fixedDisorderPressure δ =ᵐ[volume] logPotential μ ∧
      ∀ a b : ℕ, 0 < a → 0 < b →
        ∀ᵐ ω ∂disorderLaw,
          Tendsto (fun L : ℕ => spectralMeasure (finiteHamiltonian a b L δ ω)) atTop (𝓝 μ) := by
  obtain ⟨ω,μ,hμ,hF,_⟩ := (frozen_ae_exists_spectral_limit 1 1 Nat.zero_lt_one Nat.zero_lt_one δ hδ).exists
  refine ⟨μ,hμ,hF,?_⟩
  intro a b ha hb
  filter_upwards [frozen_ae_exists_spectral_limit a b ha hb δ hδ] with ω hω
  obtain ⟨ν,hν,hνF,hνT⟩ := hω
  have hEq : ν=μ := ProbabilityMeasure.toMeasure_injective
    (measure_eq_of_logPotential_ae_eq ν μ (5+δ) hν hμ (hνF.symm.trans hF))
  simpa only [hEq] using hνT

#print axioms frozen_exists_fixed_spectral_limit

end
end PC002675
