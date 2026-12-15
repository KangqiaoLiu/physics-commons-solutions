import PC2675SitePressure
import Mathlib.Data.Finset.CastCard

open Filter MeasureTheory Matrix
open PC2675Deletion

namespace PC002675

noncomputable section

/-- Deleting a physical site corresponds to deleting its index in any finite enumeration. -/
def deleteSiteOrdering {S : Finset Site} {n : ℕ} (e : Fin (n+1) ≃ S) {x : Site} (hx : x ∈ S) :
    Fin n ≃ (S.erase x : Finset Site) := by
  let i := e.symm ⟨x,hx⟩
  let f : Fin n → ↑(S.erase x) := fun j => ⟨(e (i.succAbove j)).val, by
    refine Finset.mem_erase.mpr ⟨?_, (e (i.succAbove j)).property⟩
    intro h
    have hm : e (i.succAbove j) = e i := by
      apply Subtype.ext
      simpa [i] using h
    exact i.succAbove_ne j (e.injective hm)⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro j k h
    have hv : (e (i.succAbove j)).val = (e (i.succAbove k)).val :=
      congrArg (fun q : (S.erase x : Finset Site) => q.val) h
    exact Fin.succAbove_right_injective (p := i) (e.injective (Subtype.ext hv))
  · intro q
    let p : S := ⟨q.val, (Finset.mem_erase.mp q.property).2⟩
    have hn : e.symm p ≠ i := by
      intro h
      have he : p = (⟨x,hx⟩ : S) := (e.symm.injective h)
      exact (Finset.mem_erase.mp q.property).1 (congrArg Subtype.val he)
    obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq hn
    refine ⟨j, Subtype.ext ?_⟩
    change (e (i.succAbove j)).val = q.val
    rw [hj, e.apply_symm_apply]

theorem siteOrderedClean_erase {S : Finset Site} {n : ℕ} (e : Fin (n+1) ≃ S)
    {x : Site} (hx : x ∈ S) (E : ℂ) :
    let i := e.symm ⟨x,hx⟩
    (siteOrderedClean e E).submatrix i.succAbove i.succAbove =
      siteOrderedClean (deleteSiteOrdering e hx) E := by
  let i := e.symm ⟨x,hx⟩
  ext j k
  simp only [siteOrderedClean, Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove_right_inj]
  rfl

theorem siteExpected_erase_lower (S : Finset Site) (E : ℂ) (δ : ℝ) (hδ : 0 < δ)
    {x : Site} (hx : x ∈ S) :
    siteExpected (S.erase x) E δ + Real.log δ - 1 ≤ siteExpected S E δ := by
  have hNz : Fintype.card (↥S) ≠ 0 := by
    rw [Fintype.card_coe]
    exact (Finset.card_pos.mpr ⟨x,hx⟩).ne'
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hNz
  let e : Fin (n+1) ≃ S := (Fintype.equivFinOfCardEq hn).symm
  let i := e.symm ⟨x,hx⟩
  have h := noise_expected_delete (siteOrderedClean e E) i δ hδ
  rw [siteExpected_ordered (deleteSiteOrdering e hx), siteExpected_ordered e]
  have hN : (siteOrderedClean e E).submatrix i.succAbove i.succAbove =
      siteOrderedClean (deleteSiteOrdering e hx) E := siteOrderedClean_erase e hx E
  rw [hN] at h
  exact h

theorem sitePressure_erase_le (S : Finset Site) (E : ℂ) (δ : ℝ) (hδ : 0 < δ)
    {x : Site} (hx : x ∈ S) :
    sitePressure (S.erase x) E δ ≤ sitePressure S E δ := by
  have h := siteExpected_erase_lower S E δ hδ hx
  unfold sitePressure
  rw [Finset.cast_card_erase_of_mem hx, sub_mul, one_mul]
  linarith only [h]

theorem sitePressure_empty (E : ℂ) (δ : ℝ) : sitePressure ∅ E δ = 0 := by
  letI : IsEmpty (↥(∅ : Finset Site)) := ⟨fun x => Finset.notMem_empty _ x.property⟩
  simp [sitePressure, siteExpected, siteLog, Matrix.det_isEmpty]

theorem sitePressure_mono (E : ℂ) (δ : ℝ) (hδ : 0 < δ) :
    Monotone fun S : Finset Site => sitePressure S E δ := by
  have h (T : Finset Site) : ∀ S ⊆ T, sitePressure S E δ ≤ sitePressure T E δ := by
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      intro S hs
      by_cases hEq : S = T
      · subst S
        exact le_rfl
      have hx : ∃ x ∈ T, x ∉ S := by
        by_contra! h
        exact hEq (Finset.Subset.antisymm hs h)
      obtain ⟨x,hx,hxn⟩ := hx
      have hsub : S ⊆ T.erase x := by
        intro y hy
        exact Finset.mem_erase.mpr ⟨fun he => hxn (he ▸ hy), hs hy⟩
      exact (ih (T.erase x) (Finset.erase_ssubset hx) S hsub).trans
        (sitePressure_erase_le T E δ hδ hx)
  exact fun _ _ hST => h _ _ hST

/-- Physical instance of the pressure object used by the verified packing theorem. -/
def exactSeparatedPressure (E : ℂ) (δ : ℝ) (hδ : 0 < δ) :
    PC2675Pressure.SeparatedPressure hopping where
  value S := sitePressure S E δ
  empty_eq := sitePressure_empty E δ
  mono := sitePressure_mono E δ hδ
  union_eq h := sitePressure_union _ _ E δ hδ h

#print axioms siteExpected_erase_lower
#print axioms sitePressure_mono
#print axioms exactSeparatedPressure

end
end PC002675
