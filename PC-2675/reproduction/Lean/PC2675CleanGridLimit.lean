import PC2675GridRiemann
import PC2675AxisLogCompare
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

open Filter MeasureTheory Set Matrix Polynomial
open scoped Topology ENNReal CompactlySupported
open PC002675 PC2675Fluctuation

namespace PC2675Zero
noncomputable section

theorem angularLebesgue_eq_unitOpen_prod : angularLebesgue = unitOpenVolume.prod unitOpenVolume := by
  rw [unitOpenVolume, restrict_Ico_eq_restrict_Icc, Measure.prod_restrict,
    ← Measure.volume_eq_prod, angularLebesgue, angularUnitBox]

theorem oneDimensionalSineGrid_integral (n : ℕ) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ x, f x ∂(oneDimensionalSineGrid n : Measure ℝ)) =
      (∑ j : Fin (n+1), f (sineGridPoint n j))/((n:ℝ)+1) := by
  change (∫ x, f x ∂unitOpenVolume.map (sineGridQuantile n)) = _
  rw [integral_map (sineGridQuantile_measurable n).aemeasurable hf.aestronglyMeasurable]
  exact integral_quantile_eq_grid_sum n f

def mappedSineGrid (n : ℕ) : ProbabilityMeasure ℂ :=
  ((oneDimensionalSineGrid n).prod (oneDimensionalSineGrid n)).map blochPush

theorem mappedSineGrid_tendsto : Tendsto mappedSineGrid atTop (𝓝 blochLaw) := by
  let m := fun n => (oneDimensionalSineGrid n).prod (oneDimensionalSineGrid n)
  let p := unitOpenProbability.prod unitOpenProbability
  have hp : Tendsto m atTop (𝓝 p) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
      (oneDimensionalSineGrid_tendsto.prodMk_nhds oneDimensionalSineGrid_tendsto)
  have hpush := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous m p hp continuous_blochPush
  have hEq : p.map blochPush = blochLaw := by
    apply ProbabilityMeasure.toMeasure_injective
    change (unitOpenVolume.prod unitOpenVolume).map blochPush = angularLebesgue.map blochPush
    rw [angularLebesgue_eq_unitOpen_prod]
  rwa [hEq] at hpush

theorem mappedSineGrid_integral (n : ℕ) {f : ℂ → ℝ} (hf : Continuous f) (B : ℝ)
    (hB : ∀ z, ‖f z‖ ≤ B) :
    (∫ z, f z ∂(mappedSineGrid n : Measure ℂ)) =
      (∑ p : Grid (n+1), f (gridMode p))/((n:ℝ)+1)^2 := by
  let ν := (oneDimensionalSineGrid n : Measure ℝ)
  let F : ℝ × ℝ → ℝ := f ∘ blochPush
  have hF : Continuous F := hf.comp continuous_blochPush
  have hIF : Integrable F (ν.prod ν) :=
    Integrable.of_bound hF.measurable.aestronglyMeasurable B (ae_of_all _ fun p => hB (blochPush p))
  change (∫ z, f z ∂(ν.prod ν).map blochPush) = _
  rw [integral_map continuous_blochPush.measurable.aemeasurable hf.measurable.aestronglyMeasurable]
  change (∫ p, F p ∂ν.prod ν) = _
  rw [integral_prod F hIF]
  have hInner (x : ℝ) : (∫ y, F (x,y) ∂ν) =
      (∑ j : Fin (n+1), F (x,sineGridPoint n j))/((n:ℝ)+1) :=
    oneDimensionalSineGrid_integral n ((hF.comp (continuous_const.prodMk continuous_id)).measurable)
  simp_rw [hInner]
  rw [integral_div, integral_finsetSum Finset.univ (fun j _ => ?_)]
  · have hOuter (j : Fin (n+1)) : (∫ x, F (x,sineGridPoint n j) ∂ν) =
        (∑ i : Fin (n+1), F (sineGridPoint n i,sineGridPoint n j))/((n:ℝ)+1) :=
      oneDimensionalSineGrid_integral n ((hF.comp (continuous_id.prodMk continuous_const)).measurable)
    simp_rw [hOuter, ← Finset.sum_div, div_div, ← pow_two]
    congr 1
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply congrArg f
    simpa only [sineGridPoint,Nat.cast_succ,add_assoc,one_add_one_eq_two] using
      (gridMode_as_blochPush (i,j)).symm
  · exact Integrable.of_bound ((hF.comp (continuous_id.prodMk continuous_const)).measurable).aestronglyMeasurable B
      (ae_of_all _ fun x => hB (blochPush (x,sineGridPoint n j)))

theorem diagonal_roots_multiset {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ℂ) :
    (diagonal u).charpoly.roots = (Finset.univ : Finset ι).val.map u := by
  rw [Matrix.charpoly_diagonal]
  have h := Polynomial.roots_multiset_prod_X_sub_C ((Finset.univ : Finset ι).val.map u)
  simpa only [Finset.prod, Multiset.map_map, Function.comp_def] using h

def cleanGridLaw (n : ℕ) : ProbabilityMeasure ℂ :=
  spectralMeasure (diagonal (gridMode (n := n+1)))

theorem cleanGridLaw_integral (n : ℕ) (f : ℂ → ℝ) :
    (∫ z, f z ∂(cleanGridLaw n : Measure ℂ)) =
      (∑ p : Grid (n+1), f (gridMode p))/((n:ℝ)+1)^2 := by
  change (∫ z, f z ∂((Fintype.card (Grid (n+1)):ℝ≥0∞)⁻¹ •
      (((diagonal (gridMode (n:=n+1))).charpoly.roots.map Measure.dirac).sum))) = _
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    (integral_multiset_dirac _ _).2, diagonal_roots_multiset, Multiset.map_map]
  simp only [Grid, Fintype.card_prod,Fintype.card_fin,Nat.cast_succ,Nat.cast_mul,pow_two,Finset.sum,
    div_eq_mul_inv, mul_comm, Function.comp_apply]

theorem cleanGridLaw_eq_mapped (n : ℕ) : cleanGridLaw n = mappedSineGrid n := by
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  obtain ⟨B,hB⟩ := f.continuous.bounded_above_of_compact_support f.hasCompactSupport
  exact (cleanGridLaw_integral n (fun z => f z)).trans
    (mappedSineGrid_integral n (f := fun z => f z) f.continuous B hB).symm

theorem cleanGridLaw_tendsto : Tendsto cleanGridLaw atTop (𝓝 blochLaw) :=
  mappedSineGrid_tendsto.congr (fun n => (cleanGridLaw_eq_mapped n).symm)

theorem norm_gridMode_le_three {n : ℕ} (p : Grid n) : ‖gridMode p‖ ≤ 3 := by
  rw [gridMode_as_blochPush]
  unfold blochPush
  apply (norm_add_le _ _).trans
  have hTwo : ‖(2:ℂ)‖ = (2:ℝ) := by simpa using Complex.norm_natCast 2
  simp only [norm_mul, hTwo, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, one_mul]
  linarith only [Real.abs_cos_le_one (Real.pi*(((p.1.val:ℝ)+1)/((n:ℝ)+1))),
    Real.abs_cos_le_one (Real.pi*(((p.2.val:ℝ)+1)/((n:ℝ)+1)))]

theorem cleanGridLaw_ae_norm_le_three (n : ℕ) :
    ∀ᵐ z ∂(cleanGridLaw n : Measure ℂ), ‖z‖ ≤ 3 := by
  let A := diagonal (gridMode (n:=n+1))
  change (∀ᵐ z ∂(spectralMeasure A : Measure ℂ), ‖z‖ ≤ 3)
  rw [ae_iff]
  apply spectralMeasure_no_mass_of_roots_avoided A _ (measurableSet_le continuous_norm.measurable measurable_const).compl
  intro z hz
  rw [show A.charpoly.roots=(Finset.univ : Finset (Grid (n+1))).val.map gridMode from diagonal_roots_multiset _] at hz
  obtain ⟨p,_,rfl⟩ := Multiset.mem_map.mp hz
  change ¬ ¬ ‖gridMode p‖ ≤ 3
  exact not_not.mpr (norm_gridMode_le_three p)

theorem blochLaw_ae_norm_le_three : ∀ᵐ z ∂(blochLaw : Measure ℂ), ‖z‖ ≤ 3 := by
  change ∀ᵐ z ∂angularLebesgue.map blochPush, ‖z‖ ≤ 3
  have hMeas : MeasurableSet {z : ℂ | ‖z‖ ≤ (3:ℝ)} :=
    measurableSet_le continuous_norm.measurable measurable_const
  refine (ae_map_iff continuous_blochPush.measurable.aemeasurable hMeas).2 (ae_of_all _ (fun p => ?_))
  unfold blochPush
  apply (norm_add_le _ _).trans
  have hTwo : ‖(2:ℂ)‖ = (2:ℝ) := by simpa using Complex.norm_natCast 2
  simp only [norm_mul, hTwo, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_I, one_mul]
  linarith only [Real.abs_cos_le_one (Real.pi*p.1),Real.abs_cos_le_one (Real.pi*p.2)]

#print axioms cleanGridLaw_tendsto

end
end PC2675Zero
