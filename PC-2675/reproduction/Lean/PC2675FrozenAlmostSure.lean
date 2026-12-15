import PC2675FrozenVariance
import PC2675CutMean
import PC2675Borel

open MeasureTheory Filter ProbabilityTheory Matrix Set
open scoped Topology
open PC2675Averaging PC2675Fluctuation PC2675Pressure

namespace PC002675
noncomputable section

def fixedDisorderPressure (δ : ℝ) (E : ℂ) : ℝ :=
  sSup (Set.range (squareTiles E δ)) + (Real.log δ-1)

theorem frozen_potential_mean_limit (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (δ : ℝ) (hδ : 0 < δ) (E : ℂ) :
    Tendsto (fun L : ℕ => ∫ ω, frozenLogPotential a b L E δ ω ∂disorderLaw)
      atTop (𝓝 (fixedDisorderPressure δ E)) := by
  apply (frozen_expected_logDet_tendsto a b ha hb E δ hδ).congr
  intro L
  simp only [frozenLogPotential, frozenLog, integral_const_mul, div_eq_mul_inv]
  rw [mul_comm]

/-- For each fixed positive disorder and each fixed spectral parameter, on the original
infinite-field law the normalized logarithm converges almost surely to the deterministic
pressure from the independently verified tiling argument. -/
theorem frozen_potential_ae_limit (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (δ : ℝ) (hδ : 0 < δ) (E : ℂ) :
    ∀ᵐ ω ∂disorderLaw, Tendsto (fun L : ℕ => frozenLogPotential a b L E δ ω)
      atTop (𝓝 (fixedDisorderPressure δ E)) := by
  have hc := centered_ae_tendsto_of_quadratic_variance disorderLaw
    (fun L => frozenLogPotential a b L E δ) (4*scalarRootSquareBound)
    (fun L => frozen_potential_memLp a b L E δ hδ)
    (fun L => frozen_potential_variance a b L ha hb E δ hδ)
  filter_upwards [hc] with ω hω
  have h := hω.add (frozen_potential_mean_limit a b ha hb δ hδ E)
  simp only [zero_add] at h
  exact h.congr (fun L => sub_add_cancel _ _)

theorem measurable_frozenHamiltonian (a b L : ℕ) (δ : ℝ) :
    Measurable (finiteHamiltonian a b L δ) := by
  apply measurable_pi_iff.2
  intro i
  apply measurable_pi_iff.2
  intro j
  by_cases h : i=j
  · subst j
    simp only [finiteHamiltonian, Matrix.add_apply, Matrix.of_apply, Matrix.diagonal_apply_eq]
    exact measurable_const.add (Complex.continuous_ofReal.measurable.comp
      (measurable_const.mul (measurable_pi_apply i.val)))
  · simp only [finiteHamiltonian, Matrix.add_apply, Matrix.of_apply, Matrix.diagonal_apply_ne _ h, add_zero]
    exact measurable_const

theorem frozen_potential_joint_measurable (a b L : ℕ) (δ : ℝ) :
    Measurable (fun p : Disorder × ℂ => frozenLogPotential a b L p.2 δ p.1) := by
  have hH : Measurable (fun p : Disorder × ℂ => finiteHamiltonian a b L δ p.1) :=
    (measurable_frozenHamiltonian a b L δ).comp measurable_fst
  have hshift : Measurable (fun p : Disorder × ℂ =>
    p.2 • (1 : Matrix (VolumeSite a b L) (VolumeSite a b L) ℂ)) :=
    measurable_snd.smul measurable_const
  have hM : Measurable (fun p : Disorder × ℂ => finiteHamiltonian a b L δ p.1 -
      p.2 • (1 : Matrix (VolumeSite a b L) (VolumeSite a b L) ℂ)) := by
    refine measurable_pi_iff.2 (fun i => measurable_pi_iff.2 (fun j => ?_))
    have hA := (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hH)
    have hB := (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hshift)
    exact hA.sub hB
  have hDet := continuous_id.matrix_det.measurable.comp hM
  exact measurable_const.mul (Real.measurable_log.comp hDet.norm)

theorem fixedDisorderPressure_measurable (δ : ℝ) (hδ : 0 < δ) :
    Measurable (fixedDisorderPressure δ) := by
  apply measurable_of_tendsto_metrizable (f := fun L E =>
    ∫ ω, frozenLogPotential 1 1 L E δ ω ∂disorderLaw)
  · intro L
    have hm := (frozen_potential_joint_measurable 1 1 L δ).comp
      (measurable_swap : Measurable (Prod.swap : ℂ × Disorder → Disorder × ℂ))
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  · exact tendsto_pi_nhds.mpr (fun E => frozen_potential_mean_limit 1 1
      Nat.zero_lt_one Nat.zero_lt_one δ hδ E)

/-- Quantifier order needed for the spectral limit: for almost every realization,
convergence holds for Lebesgue-almost every complex energy simultaneously. -/
theorem frozen_potential_ae_ae_limit (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᵐ ω ∂disorderLaw, ∀ᵐ E ∂(volume : Measure ℂ),
      Tendsto (fun L : ℕ => frozenLogPotential a b L E δ ω)
        atTop (𝓝 (fixedDisorderPressure δ E)) := by
  let pLim := fixedDisorderPressure δ
  let X := fun L (p : ℂ × Disorder) => frozenLogPotential a b L p.1 δ p.2 - pLim p.1
  have hm : ∀ L, Measurable (X L) := fun L =>
    (((frozen_potential_joint_measurable a b L δ).comp measurable_swap).sub
      ((fixedDisorderPressure_measurable δ hδ).comp measurable_fst))
  have hs : MeasurableSet {p : ℂ × Disorder | Tendsto (fun L => X L p) atTop (𝓝 0)} :=
    measurableSet_tendsto (𝓝 (0:ℝ)) hm
  have hf : ∀ᵐ E ∂(volume : Measure ℂ), ∀ᵐ ω ∂disorderLaw,
      Tendsto (fun L => X L (E,ω)) atTop (𝓝 0) :=
    ae_of_all _ (fun E => (frozen_potential_ae_limit a b ha hb δ hδ E).mono (fun ω h => by
      simpa only [X, pLim, sub_self] using h.sub (tendsto_const_nhds (x := pLim E))))
  have hswap := (Measure.ae_ae_comm hs).1 hf
  filter_upwards [hswap] with ω hω
  filter_upwards [hω] with E hE
  have h := hE.add (tendsto_const_nhds (x := pLim E))
  simpa only [X, zero_add, sub_add_cancel, pLim] using h

#print axioms frozen_potential_ae_limit
#print axioms frozen_potential_ae_ae_limit

end
end PC002675
