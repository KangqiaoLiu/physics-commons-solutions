import MPSGroundRows
import OfficialScarRows

open PC003072 Matrix
open scoped Matrix
namespace PC3072OfficialBridge
open PC3072IntegerMPS
noncomputable section

def physicalColumn {k : Type*} (M : Matrix (Fin 27) k ℤ) (a : k) : State 3 :=
  WithLp.toLp 2 (fun s => (M (certIndex s) a : ℂ))

theorem physicalColumn_index {k : Type*} (M : Matrix (Fin 27) k ℤ) (a : k) :
    (physicalColumn M a).ofLp ∘ certIndex.symm = fun i => (M i a : ℂ) := by
  funext i
  change (M (certIndex (certIndex.symm i)) a : ℂ) = M i a
  rw [Equiv.apply_symm_apply]

theorem groundColumn_mem (a : Fin 4) : physicalColumn V a ∈ threeSiteGround := by
  apply official_ground_of_all_rows
  rw [physicalColumn_index]
  funext r
  have e := congrArg (fun M : Matrix (Fin 30) (Fin 4) ℤ => (M r a : ℂ)) all_ground_constraints
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul] using e

/-- The collaborator's integer raising matrix is precisely minus the official
one in the certified coordinates. -/
theorem raise_physicalColumn {k : Type*} (A B : Matrix (Fin 27) k ℤ)
    (h : PC3072LocalCertificate.raising * A = B) (a : k) :
    physicalColumn B a = -tripleRaising.toEuclideanLin (physicalColumn A a) := by
  have hvec :
      PC3072LocalCertificate.raising.map (Int.castRingHom ℂ) *ᵥ (fun i => (A i a : ℂ)) =
        fun i => (B i a : ℂ) := by
    funext i
    have e := congrArg (fun M : Matrix (Fin 27) k ℤ => (M i a : ℂ)) h
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul] using e
  apply (WithLp.ofLp_injective 2)
  apply certIndex.symm.surjective.injective_comp_right
  change ((physicalColumn B a).ofLp ∘ certIndex.symm) =
    -((tripleRaising *ᵥ (physicalColumn A a).ofLp) ∘ certIndex.symm)
  rw [physicalColumn_index]
  rw [← reindex_mulVec_aux certIndex, reindex_officialRaising, physicalColumn_index, Matrix.neg_mulVec, neg_neg]
  exact hvec.symm

theorem tripleRaising_preserves_scar {v : State 3} (hv : v ∈ tripleScarSpace) :
    tripleRaising.toEuclideanLin v ∈ tripleScarSpace := by
  have h :
      tripleScarSpace.map tripleRaising.toEuclideanLin ≤ tripleScarSpace := by
    rw [tripleScarSpace, Submodule.map_iSup]
    apply iSup_le
    intro m
    rw [← Submodule.map_comp]
    change _ ≤ ⨆ k : ℕ, threeSiteGround.map (tripleRaising ^ k).toEuclideanLin
    have e : tripleRaising.toEuclideanLin ∘ₗ (tripleRaising ^ m).toEuclideanLin =
        (tripleRaising ^ (m+1)).toEuclideanLin := by
      rw [pow_succ', Matrix.toLpLin_mul]
    rw [e]
    exact le_iSup (fun k : ℕ => threeSiteGround.map (tripleRaising ^ k).toEuclideanLin) (m+1)
  exact h (Submodule.mem_map_of_mem hv)

theorem groundColumn_in_scar (a : Fin 4) : physicalColumn V a ∈ tripleScarSpace := by
  apply Submodule.mem_iSup_of_mem (i := 0)
  exact ⟨physicalColumn V a, groundColumn_mem a, by simp [Matrix.toLpLin_apply]⟩

theorem raiseColumns_mem (a : Fin 4) :
    physicalColumn V1 a ∈ tripleScarSpace ∧ physicalColumn V2 a ∈ tripleScarSpace ∧
      physicalColumn V3 a ∈ tripleScarSpace := by
  have h1 : physicalColumn V1 a ∈ tripleScarSpace := by
    rw [raise_physicalColumn _ _ raise_once]
    exact tripleScarSpace.neg_mem (tripleRaising_preserves_scar (groundColumn_in_scar a))
  have h2 : physicalColumn V2 a ∈ tripleScarSpace := by
    rw [raise_physicalColumn _ _ raise_twice]
    exact tripleScarSpace.neg_mem (tripleRaising_preserves_scar h1)
  have h3 : physicalColumn V3 a ∈ tripleScarSpace := by
    rw [raise_physicalColumn _ _ raise_thrice]
    exact tripleScarSpace.neg_mem (tripleRaising_preserves_scar h2)
  exact ⟨h1,h2,h3⟩

@[simp] theorem physicalColumn_add {k : Type*} (A B : Matrix (Fin 27) k ℤ) (a : k) :
    physicalColumn (A+B) a = physicalColumn A a + physicalColumn B a := by
  apply (WithLp.ofLp_injective 2)
  funext s
  change (((A+B) (certIndex s) a : ℤ) : ℂ) = (A (certIndex s) a : ℂ) + (B (certIndex s) a : ℂ)
  simp

@[simp] theorem physicalColumn_sub {k : Type*} (A B : Matrix (Fin 27) k ℤ) (a : k) :
    physicalColumn (A-B) a = physicalColumn A a - physicalColumn B a := by
  apply (WithLp.ofLp_injective 2)
  funext s
  change (((A-B) (certIndex s) a : ℤ) : ℂ) = (A (certIndex s) a : ℂ) - (B (certIndex s) a : ℂ)
  simp

@[simp] theorem physicalColumn_smul {k : Type*} (c : ℤ) (A : Matrix (Fin 27) k ℤ) (a : k) :
    physicalColumn (c • A) a = (c : ℂ) • physicalColumn A a := by
  apply (WithLp.ofLp_injective 2)
  funext s
  change (((c • A) (certIndex s) a : ℤ) : ℂ) = (c : ℂ) * (A (certIndex s) a : ℂ)
  simp [smul_eq_mul]

/-- Both staggering phases produce actual states in the official three-site
raised ground space, not merely vectors obeying necessary relations. -/
theorem coherent_column_mem (phase : Bool) (a : Fin 4) :
    physicalColumn (W phase) a ∈ tripleScarSpace := by
  have hg := groundColumn_in_scar a
  obtain ⟨h1,h2,h3⟩ := raiseColumns_mem a
  have hn : (48 : ℂ) ≠ 0 := by norm_num
  apply (Submodule.smul_mem_iff tripleScarSpace hn).mp
  cases phase
  · have e := congrArg (fun M : Matrix (Fin 27) (Fin 4) ℤ => physicalColumn M a) even_raised_expansion
    simp only [physicalColumn_add, physicalColumn_sub, physicalColumn_smul, Int.cast_ofNat] at e
    rw [e]
    exact tripleScarSpace.sub_mem (tripleScarSpace.add_mem
      (tripleScarSpace.sub_mem (tripleScarSpace.smul_mem (48 : ℂ) hg)
        (tripleScarSpace.smul_mem (24 : ℂ) h1)) (tripleScarSpace.smul_mem (6 : ℂ) h2)) h3
  · have e := congrArg (fun M : Matrix (Fin 27) (Fin 4) ℤ => physicalColumn M a) odd_raised_expansion
    simp only [physicalColumn_add, physicalColumn_sub, physicalColumn_smul, Int.cast_ofNat] at e
    rw [e]
    exact tripleScarSpace.add_mem (tripleScarSpace.add_mem
      (tripleScarSpace.add_mem (tripleScarSpace.smul_mem (48 : ℂ) hg)
        (tripleScarSpace.smul_mem (24 : ℂ) h1)) (tripleScarSpace.smul_mem (6 : ℂ) h2)) h3

theorem physicalColumn_mul {k l : Type*} [Fintype k]
    (A : Matrix (Fin 27) k ℤ) (B : Matrix k l ℤ) (a : l) :
    physicalColumn (A*B) a = ∑ b : k, (B b a : ℂ) • physicalColumn A b := by
  apply (WithLp.ofLp_injective 2)
  rw [WithLp.ofLp_sum]
  funext s
  change (((A*B) (certIndex s) a : ℤ) : ℂ) =
    (∑ b : k, ((B b a : ℂ) • physicalColumn A b).ofLp) s
  rw [Finset.sum_apply, Matrix.mul_apply, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro b _
  change ((A (certIndex s) b * B b a : ℤ) : ℂ) =
    (B b a : ℂ) * (A (certIndex s) b : ℂ)
  rw [Int.cast_mul, mul_comm]

theorem coherent_combination_mem {k : Type*} (phase : Bool)
    (B : Matrix (Fin 4) k ℤ) (a : k) :
    physicalColumn (W phase * B) a ∈ tripleScarSpace := by
  rw [physicalColumn_mul]
  exact tripleScarSpace.sum_mem fun b _ => tripleScarSpace.smul_mem _ (coherent_column_mem phase b)

theorem high_weight_column_mem (a : Fin 3) : physicalColumn high a ∈ tripleScarSpace := by
  have hn : (8 : ℂ) ≠ 0 := by norm_num
  apply (Submodule.smul_mem_iff tripleScarSpace hn).mp
  rw [← Int.cast_ofNat (R := ℂ) 8, ← physicalColumn_smul, high_weight_expansion, physicalColumn_mul]
  exact tripleScarSpace.sum_mem fun b _ => tripleScarSpace.smul_mem _ (raiseColumns_mem b).1

#print axioms high_weight_column_mem
#print axioms coherent_combination_mem
#print axioms coherent_column_mem
#print axioms groundColumn_mem
#print axioms raise_physicalColumn
#print axioms raiseColumns_mem
end
end PC3072OfficialBridge
