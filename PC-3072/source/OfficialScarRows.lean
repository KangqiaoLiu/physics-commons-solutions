import OfficialGroundRows
import OfficialRaisingCertificate
import ComplexCertificate

open PC003072 Matrix
open scoped Matrix

namespace PC3072OfficialBridge
open PC3072LocalCertificate
noncomputable section

theorem reindex_mulVec_aux {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (M : Matrix α α ℂ) (v : α → ℂ) :
    Matrix.reindex e e M *ᵥ (v ∘ e.symm) = (M *ᵥ v) ∘ e.symm := by
  funext i
  change ∑ j : β, M (e.symm i) (e.symm j) * v (e.symm j) =
    ∑ j : α, M (e.symm i) j * v j
  exact e.symm.sum_comp (fun j : α => M (e.symm i) j * v j)

theorem reindex_officialRaising :
    Matrix.reindex certIndex certIndex tripleRaising = -(raising.map (Int.castRingHom ℂ)) :=
  by
    apply Matrix.ext
    intro i j
    exact officialRaising_matches i j

theorem raised_ground_satisfies_tests {v : State 3} (hv : v ∈ threeSiteGround) (m : ℕ) :
    tests.map (Int.castRingHom ℂ) *ᵥ
      (((tripleRaising ^ m).toEuclideanLin v).ofLp ∘ certIndex.symm) = 0 := by
  have h := complex_certificate (official_ground_satisfies_certificate hv) m
  change tests.map (Int.castRingHom ℂ) *ᵥ
    ((tripleRaising ^ m *ᵥ v.ofLp) ∘ certIndex.symm) = 0
  rw [← reindex_mulVec_aux]
  have hp : Matrix.reindex certIndex certIndex (tripleRaising ^ m) =
      (Matrix.reindex certIndex certIndex tripleRaising) ^ m :=
    map_pow (Matrix.reindexAlgEquiv ℂ ℂ certIndex) _ _
  rw [hp, reindex_officialRaising, ← neg_one_smul ℂ, smul_pow, Matrix.smul_mulVec,
    Matrix.mulVec_smul, h, smul_zero]

def scarTestLin : State 3 →ₗ[ℂ] (Fin 25 → ℂ) where
  toFun v := tests.map (Int.castRingHom ℂ) *ᵥ (v.ofLp ∘ certIndex.symm)
  map_add' v w := by
    change _ *ᵥ ((v.ofLp ∘ certIndex.symm) + (w.ofLp ∘ certIndex.symm)) = _
    rw [Matrix.mulVec_add]
  map_smul' c v := by
    change _ *ᵥ (c • (v.ofLp ∘ certIndex.symm)) = c • _
    rw [Matrix.mulVec_smul]

/-- Official raised states satisfy every certified local amplitude test. -/
theorem official_scar_satisfies_tests {v : State 3} (hv : v ∈ tripleScarSpace) :
    tests.map (Int.castRingHom ℂ) *ᵥ (v.ofLp ∘ certIndex.symm) = 0 := by
  have hle : tripleScarSpace ≤ LinearMap.ker scarTestLin := by
    unfold tripleScarSpace
    refine iSup_le fun m w hw => ?_
    obtain ⟨g,hg,rfl⟩ := Submodule.mem_map.mp hw
    exact LinearMap.mem_ker.mpr (raised_ground_satisfies_tests hg m)
  exact LinearMap.mem_ker.mp (hle hv)

#print axioms reindex_officialRaising
#print axioms raised_ground_satisfies_tests
#print axioms official_scar_satisfies_tests
end
end PC3072OfficialBridge
