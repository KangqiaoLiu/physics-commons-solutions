import PC2675FrozenAlmostSure
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

open Filter MeasureTheory Matrix Polynomial
open scoped ENNReal Topology

namespace PC2675Fluctuation
noncomputable section

def logPotential (μ : Measure ℂ) (E : ℂ) : ℝ := ∫ z, Real.log ‖E-z‖ ∂μ

theorem integral_multiset_dirac (s : Multiset ℂ) (f : ℂ → ℝ) :
    Integrable f ((s.map Measure.dirac).sum : Measure ℂ) ∧
    (∫ z, f z ∂((s.map Measure.dirac).sum : Measure ℂ)) = (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have hz : Integrable f (Measure.dirac z) := integrable_dirac (by simp)
    simp only [Multiset.map_cons, Multiset.sum_cons]
    refine ⟨hz.add_measure ih.1, ?_⟩
    rw [integral_add_measure hz ih.1, integral_dirac, ih.2]

theorem norm_multiset_prod_eq (s : Multiset ℂ) : ‖s.prod‖ = (s.map (fun z => ‖z‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih => simp only [Multiset.prod_cons, Multiset.map_cons, norm_mul, ih]

theorem norm_det_sub_smul_eq_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (E : ℂ) :
    ‖(A-E • 1).det‖ = ‖A.charpoly.eval E‖ := by
  rw [Matrix.eval_charpoly]
  have hRel : Matrix.scalar ι E-A = -(A - E • 1) := by
    ext i j
    by_cases h : i=j
    · subst j
      simp [Matrix.scalar, Matrix.one_apply]
    · simp [Matrix.scalar, Matrix.one_apply,h]
  rw [hRel, Matrix.det_neg, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

/-- Identification with logarithmic potential of the exact *algebraic-multiplicity*
spectral measure, not with an eigenvector overlap distribution. -/
theorem spectralMeasure_logPotential {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℂ) (E : ℂ) (hA : (A - E • 1).det ≠ 0) :
    logPotential ((PC002675.spectralMeasure A : ProbabilityMeasure ℂ) : Measure ℂ) E =
      ((Fintype.card ι:ℝ)⁻¹)*Real.log ‖(A-E • 1).det‖ := by
  let S := A.charpoly.roots
  have hp := (IsAlgClosed.splits A.charpoly).eval_eq_prod_roots_of_monic A.charpoly_monic E
  have hEval : A.charpoly.eval E ≠ 0 := by
    intro he
    have hn := norm_det_sub_smul_eq_eval A E
    rw [he,norm_zero,norm_eq_zero] at hn
    exact hA hn
  have hS : ∀ z ∈ S, E-z ≠ 0 := by
    intro z hz he
    rw [sub_eq_zero.mp he] at hEval
    exact hEval (isRoot_of_mem_roots hz).eq_zero
  have hProd : ‖A.charpoly.eval E‖ = (S.map (fun z => ‖E-z‖)).prod := by
    rw [hp, norm_multiset_prod_eq, Multiset.map_map]
    rfl
  have hl : Real.log ‖A.charpoly.eval E‖ = (S.map (fun z => Real.log ‖E-z‖)).sum := by
    rw [hProd]
    have he := Real.log_multiset_prod (s := S.map (fun z => ‖E-z‖)) (by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hx
      exact norm_ne_zero_iff.mpr (hS z hz))
    simpa only [Multiset.map_map, Function.comp_apply] using he
  change (∫ z, Real.log ‖E-z‖ ∂((Fintype.card ι : ℝ≥0∞)⁻¹ • (S.map Measure.dirac).sum)) = _
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul, (integral_multiset_dirac S (fun z => Real.log ‖E-z‖)).2, ← hl,
    norm_det_sub_smul_eq_eval]

#print axioms spectralMeasure_logPotential

end
end PC2675Fluctuation

namespace PC002675
open PC2675Fluctuation
noncomputable section

theorem frozen_logdet_ne_zero_ae_ae (a b : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᵐ ω ∂disorderLaw, ∀ᵐ E ∂(volume : Measure ℂ),
      ∀ L : ℕ, (finiteHamiltonian a b L δ ω - E • 1).det ≠ 0 := by
  have hEach (L : ℕ) : ∀ᵐ ω ∂disorderLaw, ∀ᵐ E ∂(volume : Measure ℂ),
      (finiteHamiltonian a b L δ ω - E • 1).det ≠ 0 := by
    let D := fun p : ℂ × Disorder => (finiteHamiltonian a b L δ p.2-p.1 • 1).det
    have hM : Measurable (fun p : ℂ × Disorder =>
        finiteHamiltonian a b L δ p.2-p.1 • (1 : Matrix (VolumeSite a b L) (VolumeSite a b L) ℂ)) := by
      have hH := (measurable_frozenHamiltonian a b L δ).comp
        (measurable_snd : Measurable (Prod.snd : ℂ×Disorder → Disorder))
      have hshift : Measurable (fun p : ℂ × Disorder => p.1 •
          (1 : Matrix (VolumeSite a b L) (VolumeSite a b L) ℂ)) :=
        measurable_fst.smul measurable_const
      refine measurable_pi_iff.2 (fun i => measurable_pi_iff.2 (fun j => ?_))
      exact ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hH)).sub
        ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hshift))
    have hm : Measurable D := continuous_id.matrix_det.measurable.comp hM
    have hs : MeasurableSet {p | D p ≠ 0} := (hm (measurableSet_singleton 0)).compl
    apply (Measure.ae_ae_comm hs).1
    exact ae_of_all _ (fun E => (frozenFiniteLogDet a b L E δ hδ).1)
  filter_upwards [ae_all_iff.2 hEach] with ω hω
  exact ae_all_iff.2 hω

/-- On the same joint full-measure set, log potentials of the actual empirical
spectral measures converge. It still takes a uniqueness/compactness argument to
conclude weak convergence of the spectral measures. -/
theorem frozen_spectral_logPotential_ae_ae_limit (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᵐ ω ∂disorderLaw, ∀ᵐ E ∂(volume : Measure ℂ),
      Tendsto (fun L : ℕ =>
        logPotential ((spectralMeasure (finiteHamiltonian a b L δ ω) :
          ProbabilityMeasure ℂ) : Measure ℂ) E)
        atTop (𝓝 (fixedDisorderPressure δ E)) := by
  filter_upwards [frozen_potential_ae_ae_limit a b ha hb δ hδ, frozen_logdet_ne_zero_ae_ae a b δ hδ]
    with ω h₁ h₂
  filter_upwards [h₁,h₂] with E hp hd
  apply hp.congr
  intro L
  rw [spectralMeasure_logPotential _ _ (hd L)]
  simp only [frozenLogPotential, frozenLog, VolumeSite, Fintype.card_coe]

#print axioms frozen_spectral_logPotential_ae_ae_limit

end
end PC002675
