import Challenge
import PC2675FiniteProduct
import Mathlib.Probability.Independence.InfinitePi

open MeasureTheory Matrix Filter
open PC2675Averaging PC2675Deletion

namespace PC002675

noncomputable section

/-- Indexing used only to apply the finite-dimensional induction. The physical volume,
boundary and the infinite iid disorder field remain the official definitions. -/
def volumeIndex (a b L : ℕ) :
    Fin (Fintype.card (VolumeSite a b L)) ≃ VolumeSite a b L :=
  (Fintype.equivFin _).symm

def volumeNoise (a b L : ℕ) (ω : Disorder) :
    Fin (Fintype.card (VolumeSite a b L)) → ℝ :=
  fun k => ω (volumeIndex a b L k).val

theorem measPres_volumeNoise (a b L : ℕ) :
    MeasurePreserving (volumeNoise a b L) disorderLaw
      (productOnsites (Fintype.card (VolumeSite a b L))) := by
  let f : Fin (Fintype.card (VolumeSite a b L)) → Site :=
    fun k => (volumeIndex a b L k).val
  have hf : Function.Injective f :=
    Subtype.val_injective.comp (volumeIndex a b L).injective
  refine ⟨measurable_pi_iff.2 (fun k => measurable_pi_apply (f k)), ?_⟩
  change (Measure.infinitePi (fun _ : Site => unitUniform)).map (fun ω k => ω (f k)) =
    Measure.pi (fun _ : Fin (Fintype.card (VolumeSite a b L)) => uniformReal)
  rw [Measure.map_infinitePi_infinitePi_of_inj hf, Measure.infinitePi_eq_pi]
  rfl

def orderedCleanShift (a b L : ℕ) (E : ℂ) :
    Matrix (Fin (Fintype.card (VolumeSite a b L))) (Fin (Fintype.card (VolumeSite a b L))) ℂ :=
  (Matrix.of (fun (p q : VolumeSite a b L) => hopping p.val q.val) -
    E • (1 : Matrix (VolumeSite a b L) (VolumeSite a b L) ℂ)).submatrix
      (volumeIndex a b L) (volumeIndex a b L)

theorem orderedNoise_det_eq_frozen (a b L : ℕ) (E : ℂ) (δ : ℝ) (ω : Disorder) :
    (noiseMatrix (orderedCleanShift a b L E) δ (volumeNoise a b L ω)).det =
      (finiteHamiltonian a b L δ ω - E • 1).det := by
  let e := volumeIndex a b L
  have hmatrix : noiseMatrix (orderedCleanShift a b L E) δ (volumeNoise a b L ω) =
      (finiteHamiltonian a b L δ ω - E • 1).submatrix e e := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [e, noiseMatrix, orderedCleanShift, finiteHamiltonian, volumeNoise,
        Matrix.submatrix_apply, Matrix.one_apply, sub_add_eq_add_sub]
    · have h' : e i ≠ e j := fun hij => h (e.injective hij)
      simp [e, noiseMatrix, orderedCleanShift, finiteHamiltonian, volumeNoise,
        Matrix.submatrix_apply, Matrix.one_apply, Matrix.diagonal_apply_ne, h, h']
  exact (congrArg Matrix.det hmatrix).trans
    (Matrix.det_submatrix_equiv_self e (finiteHamiltonian a b L δ ω - E • 1))

/-- Finite-amplitude logarithmic integrability and a.s. nonvanishing under the exact frozen
infinite-field law. This is one ingredient of, not a substitute for, the limit theorem. -/
theorem frozenFiniteLogDet (a b L : ℕ) (E : ℂ) (δ : ℝ) (hδ : 0 < δ) :
    (∀ᵐ ω ∂disorderLaw, (finiteHamiltonian a b L δ ω - E • 1).det ≠ 0) ∧
      Integrable (fun ω => Real.log ‖(finiteHamiltonian a b L δ ω - E • 1).det‖)
        disorderLaw := by
  obtain ⟨hn,hi⟩ := noise_finite_basic _ (orderedCleanShift a b L E) δ hδ
  have hm := measPres_volumeNoise a b L
  refine ⟨?_, ?_⟩
  · have hN : ∀ᵐ ω ∂disorderLaw,
        (noiseMatrix (orderedCleanShift a b L E) δ (volumeNoise a b L ω)).det ≠ 0 :=
      hm.quasiMeasurePreserving.ae hn
    filter_upwards [hN] with ω hω
    rw [← orderedNoise_det_eq_frozen a b L E δ ω]
    exact hω
  · have hI : Integrable (fun ω =>
        Real.log ‖(noiseMatrix (orderedCleanShift a b L E) δ (volumeNoise a b L ω)).det‖)
        disorderLaw := hm.integrable_comp_of_integrable hi
    exact hI.congr (ae_of_all _ fun ω =>
      congrArg (fun z : ℂ => Real.log ‖z‖) (orderedNoise_det_eq_frozen a b L E δ ω))

#print axioms measPres_volumeNoise
#print axioms orderedNoise_det_eq_frozen
#print axioms frozenFiniteLogDet
end
end PC002675
