import PC2675SitePressure

open Filter MeasureTheory Matrix
open PC2675Deletion

namespace PC002675
noncomputable section

/-- Translate in physical coordinates, without any quotient lattice convention. -/
def siteShift (t : Site) : Site ↪ Site where
  toFun p := (p.1+t.1, p.2+t.2)
  inj' := by
    intro p q h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    apply Prod.ext
    · exact add_right_cancel hx
    · exact add_right_cancel hy

def shiftedNoise (t : Site) (ω : Disorder) : Disorder :=
  fun p => ω (siteShift t p)

theorem hopping_siteShift (t p q : Site) :
    hopping (siteShift t p) (siteShift t q) = hopping p q := by
  have hs (p : Site) : siteShift t p = (p.1+t.1, p.2+t.2) := rfl
  simp only [hopping, hs, add_sub_add_right_eq_sub, add_right_cancel_iff]

theorem measPres_shiftedNoise (t : Site) : MeasurePreserving (shiftedNoise t) disorderLaw disorderLaw := by
  refine ⟨measurable_pi_iff.2 fun p => measurable_pi_apply (siteShift t p), ?_⟩
  unfold disorderLaw shiftedNoise
  exact Measure.map_infinitePi_infinitePi_of_inj (siteShift t).injective

theorem sitePencil_shift_det (S : Finset Site) (E : ℂ) (δ : ℝ) (t : Site) (ω : Disorder) :
    (sitePencil (S.map (siteShift t)) E δ ω).det = (sitePencil S E δ (shiftedNoise t ω)).det := by
  let e := Finset.equivMap (siteShift t) S
  have he (i : S) : (e i).val = siteShift t i.val := rfl
  have hm : (sitePencil (S.map (siteShift t)) E δ ω).submatrix e e =
      sitePencil S E δ (shiftedNoise t ω) := by
    ext i j
    have hij : e i = e j ↔ i=j := e.injective.eq_iff
    simp only [sitePencil, Matrix.submatrix_apply, Matrix.of_apply, he, hij, hopping_siteShift,
      shiftedNoise]
  rw [← Matrix.det_submatrix_equiv_self e (sitePencil (S.map (siteShift t)) E δ ω), hm]

theorem siteExpected_shift (S : Finset Site) (E : ℂ) (δ : ℝ) (t : Site) :
    siteExpected (S.map (siteShift t)) E δ = siteExpected S E δ := by
  have hm := measPres_shiftedNoise t
  have hM : Measurable (siteLog S E δ) := by
    let e : Fin (Fintype.card (↥S)) ≃ S := (Fintype.equivFin (↥S)).symm
    have heq : siteLog S E δ = logNoiseDet (siteOrderedClean e E) δ ∘ siteSample e := by
      funext ω
      exact congrArg (fun z : ℂ => Real.log ‖z‖) (siteNoise_det_eq e E δ ω).symm
    rw [heq]
    exact (measurable_logNoiseDet _ _).comp (measPres_siteSample e).measurable
  calc
    siteExpected (S.map (siteShift t)) E δ = ∫ ω, siteLog S E δ (shiftedNoise t ω) ∂disorderLaw :=
      integral_congr_ae (ae_of_all _ fun ω =>
        congrArg (fun z : ℂ => Real.log ‖z‖) (sitePencil_shift_det S E δ t ω))
    _ = ∫ ω, siteLog S E δ ω ∂Measure.map (shiftedNoise t) disorderLaw :=
      (integral_map (μ := disorderLaw) hm.measurable.aemeasurable hM.aestronglyMeasurable).symm
    _ = siteExpected S E δ := by rw [hm.map_eq]; rfl

theorem sitePressure_shift (S : Finset Site) (E : ℂ) (δ : ℝ) (t : Site) :
    sitePressure (S.map (siteShift t)) E δ = sitePressure S E δ := by
  simp only [sitePressure, siteExpected_shift, Finset.card_map]

#print axioms hopping_siteShift
#print axioms sitePencil_shift_det
#print axioms siteExpected_shift
#print axioms sitePressure_shift

end
end PC002675
