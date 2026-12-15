import PC2675FrozenFinite
import PC2675PackingLimit
import Mathlib.LinearAlgebra.Matrix.Block

open Filter MeasureTheory Matrix
open PC2675Averaging PC2675Deletion

namespace PC002675
noncomputable section

/-- The actual open matrix on an arbitrary physical finite set, at energy E.
The diagonal term is the real onsite disorder minus the complex spectral parameter. -/
def sitePencil (S : Finset Site) (E : ℂ) (δ : ℝ) (ω : Disorder) : Matrix S S ℂ :=
  Matrix.of fun p q => hopping p.val q.val +
    if p = q then ((δ*ω p.val : ℝ) : ℂ) - E else 0

theorem sitePencil_eq_frozen (a b L : ℕ) (E : ℂ) (δ : ℝ) (ω : Disorder) :
    sitePencil (domain a b L) E δ ω = finiteHamiltonian a b L δ ω - E • 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [sitePencil, finiteHamiltonian, ← add_sub_assoc]
  · simp [sitePencil, finiteHamiltonian, h, Matrix.diagonal_apply_ne, Matrix.one_apply]

def siteOrderedClean {S : Finset Site} {n : ℕ} (e : Fin n ≃ S) (E : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => hopping (e i).val (e j).val + if i = j then -E else 0

def siteSample {S : Finset Site} {n : ℕ} (e : Fin n ≃ S) (ω : Disorder) (i : Fin n) : ℝ :=
  ω (e i).val

theorem measPres_siteSample {S : Finset Site} {n : ℕ} (e : Fin n ≃ S) :
    MeasurePreserving (siteSample e) disorderLaw (productOnsites n) := by
  let f : Fin n → Site := fun i => (e i).val
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  refine ⟨measurable_pi_iff.2 (fun i => measurable_pi_apply (f i)), ?_⟩
  change (Measure.infinitePi (fun _ : Site => unitUniform)).map (fun ω i => ω (f i)) =
    Measure.pi (fun _ : Fin n => uniformReal)
  rw [Measure.map_infinitePi_infinitePi_of_inj hf, Measure.infinitePi_eq_pi]
  rfl

theorem siteNoise_det_eq {S : Finset Site} {n : ℕ} (e : Fin n ≃ S)
    (E : ℂ) (δ : ℝ) (ω : Disorder) :
    (noiseMatrix (siteOrderedClean e E) δ (siteSample e ω)).det =
      (sitePencil S E δ ω).det := by
  have hM : noiseMatrix (siteOrderedClean e E) δ (siteSample e ω) =
      (sitePencil S E δ ω).submatrix e e := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [noiseMatrix, siteOrderedClean, siteSample, sitePencil, Matrix.submatrix_apply,
        sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
    · have h : e i ≠ e j := fun h => hij (e.injective h)
      simp [noiseMatrix, siteOrderedClean, siteSample, sitePencil,
        Matrix.submatrix_apply, Matrix.diagonal_apply_ne, hij, h]
  exact (congrArg Matrix.det hM).trans (Matrix.det_submatrix_equiv_self e _)

def siteLog (S : Finset Site) (E : ℂ) (δ : ℝ) (ω : Disorder) : ℝ :=
  Real.log ‖(sitePencil S E δ ω).det‖

theorem sitePencil_finite_basic (S : Finset Site) (E : ℂ) (δ : ℝ) (hδ : 0 < δ) :
    (∀ᵐ ω ∂disorderLaw, (sitePencil S E δ ω).det ≠ 0) ∧
      Integrable (siteLog S E δ) disorderLaw := by
  let e : Fin (Fintype.card (↥S)) ≃ S := (Fintype.equivFin (↥S)).symm
  obtain ⟨hn,hi⟩ := noise_finite_basic _ (siteOrderedClean e E) δ hδ
  have hm := measPres_siteSample e
  refine ⟨?_, ?_⟩
  · have hN : ∀ᵐ ω ∂disorderLaw,
        (noiseMatrix (siteOrderedClean e E) δ (siteSample e ω)).det ≠ 0 :=
      hm.quasiMeasurePreserving.ae hn
    filter_upwards [hN] with ω hω
    rw [← siteNoise_det_eq e E δ ω]
    exact hω
  · have hI : Integrable (fun ω => logNoiseDet (siteOrderedClean e E) δ (siteSample e ω))
        disorderLaw := hm.integrable_comp_of_integrable hi
    exact hI.congr (ae_of_all _ fun ω =>
      congrArg (fun z : ℂ => Real.log ‖z‖) (siteNoise_det_eq e E δ ω))

def siteExpected (S : Finset Site) (E : ℂ) (δ : ℝ) : ℝ :=
  ∫ ω, siteLog S E δ ω ∂disorderLaw

theorem siteExpected_ordered {S : Finset Site} {n : ℕ} (e : Fin n ≃ S) (E : ℂ) (δ : ℝ) :
    siteExpected S E δ = ∫ v, logNoiseDet (siteOrderedClean e E) δ v ∂productOnsites n := by
  have hm := measPres_siteSample e
  calc
    siteExpected S E δ = ∫ ω, logNoiseDet (siteOrderedClean e E) δ (siteSample e ω) ∂disorderLaw :=
      integral_congr_ae (ae_of_all _ fun ω =>
        congrArg (fun z : ℂ => Real.log ‖z‖) (siteNoise_det_eq e E δ ω).symm)
    _ = _ := by
      rw [← hm.map_eq]
      exact (integral_map hm.measurable.aemeasurable
        (measurable_logNoiseDet (siteOrderedClean e E) δ).aestronglyMeasurable).symm

/-- There is no independence step: direct-sum factorization is pointwise on the same field. -/
theorem sitePencil_union_det (S T : Finset Site) (E : ℂ) (δ : ℝ) (ω : Disorder)
    (hsep : PC2675Pressure.IsSeparated hopping S T) :
    (sitePencil (S ∪ T) E δ ω).det =
    (sitePencil S E δ ω).det * (sitePencil T E δ ω).det := by
  let e := Equiv.Finset.union S T hsep.1
  have hm : (sitePencil (S ∪ T) E δ ω).submatrix e e =
      Matrix.fromBlocks (sitePencil S E δ ω) 0 0 (sitePencil T E δ ω) := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · have he : e (Sum.inl i) = e (Sum.inl j) ↔ i=j :=
        ⟨fun h => Sum.inl.inj (e.injective h), fun h => by rw [h]⟩
      simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁,
        sitePencil, Matrix.of_apply, he]
      rfl
    · have he : e (Sum.inl i) ≠ e (Sum.inr j) := by
        intro h
        cases e.injective h
      simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
        sitePencil, Matrix.of_apply, ite_eq_right he, add_zero]
      simpa only [e, Equiv.Finset.union_inl, Equiv.Finset.union_inr] using
        (hsep.2 i.val i.property j.val j.property).1
    · have he : e (Sum.inr i) ≠ e (Sum.inl j) := by
        intro h
        cases e.injective h
      simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
        sitePencil, Matrix.of_apply, ite_eq_right he, add_zero]
      simpa only [e, Equiv.Finset.union_inl, Equiv.Finset.union_inr] using
        (hsep.2 j.val j.property i.val i.property).2
    · have he : e (Sum.inr i) = e (Sum.inr j) ↔ i=j :=
        ⟨fun h => Sum.inr.inj (e.injective h), fun h => by rw [h]⟩
      simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂,
        sitePencil, Matrix.of_apply, he]
      rfl
  rw [← Matrix.det_submatrix_equiv_self e (sitePencil (S ∪ T) E δ ω), hm,
    Matrix.det_fromBlocks_zero₂₁]

theorem siteExpected_union (S T : Finset Site) (E : ℂ) (δ : ℝ) (hδ : 0 < δ)
    (hsep : PC2675Pressure.IsSeparated hopping S T) :
    siteExpected (S ∪ T) E δ = siteExpected S E δ + siteExpected T E δ := by
  obtain ⟨hs,hS⟩ := sitePencil_finite_basic S E δ hδ
  obtain ⟨ht,hT⟩ := sitePencil_finite_basic T E δ hδ
  have hAE : siteLog (S ∪ T) E δ =ᵐ[disorderLaw] (fun ω => siteLog S E δ ω + siteLog T E δ ω) := by
    filter_upwards [hs,ht] with ω hnS hnT
    simp only [siteLog, sitePencil_union_det S T E δ ω hsep, norm_mul,
      Real.log_mul (norm_ne_zero_iff.mpr hnS) (norm_ne_zero_iff.mpr hnT)]
  exact (integral_congr_ae hAE).trans (integral_add hS hT)

def sitePressure (S : Finset Site) (E : ℂ) (δ : ℝ) : ℝ :=
  siteExpected S E δ - (S.card : ℝ) * (Real.log δ-1)

theorem sitePressure_union (S T : Finset Site) (E : ℂ) (δ : ℝ) (hδ : 0 < δ)
    (hsep : PC2675Pressure.IsSeparated hopping S T) :
    sitePressure (S ∪ T) E δ = sitePressure S E δ + sitePressure T E δ := by
  simp only [sitePressure, siteExpected_union S T E δ hδ hsep,
    Finset.card_union_of_disjoint hsep.1, Nat.cast_add]
  ring

#print axioms sitePencil_eq_frozen
#print axioms sitePencil_finite_basic
#print axioms siteExpected_ordered
#print axioms sitePencil_union_det
#print axioms siteExpected_union
#print axioms sitePressure_union

end
end PC002675
