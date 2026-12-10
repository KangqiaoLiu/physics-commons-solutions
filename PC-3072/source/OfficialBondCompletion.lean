import OfficialBondSweep
import BondProjectorRange
import BondReferenceGeometry
import OfficialEndRankOne

open PC003072 Matrix
open scoped Matrix
namespace PC3072OfficialBridge
open PC3072BlockTensor
noncomputable section

/-- All actual embedded projectors underlying the registered bond algebra. -/
inductive BondConstraint (bc : Boundary) (n : ℕ) where
  | bulk (j : Fin n) (fits : blockFits bc j 3)
  | edge (openProof : bc = .openEnds) (htwo : 2 ≤ n) (j : Fin n) (right : Bool)
      (fits : if right then j.val+2 = n else j.val = 0)

def constraintOperator {bc : Boundary} {n : ℕ} :
    BondConstraint bc n → Operator n
  | .bulk j _ => embedBlock j bulkProjector
  | .edge _ _ j right _ => embedBlock j (projector (endAllowed right)ᗮ)

theorem constraint_hermitian {bc : Boundary} {n : ℕ} (q : BondConstraint bc n) :
    (constraintOperator q).IsHermitian := by
  cases q with
  | bulk j h =>
    change (embedBlock j (projector tripleScarSpaceᗮ)).conjTranspose = _
    rw [embedBlock_conjTranspose, (projector_hermitian _).eq]
    rfl
  | edge ho hn j right fits =>
    change (embedBlock j (projector (endAllowed right)ᗮ)).conjTranspose = _
    rw [embedBlock_conjTranspose, (projector_hermitian _).eq]
    rfl

theorem pair_pivotLinked_as_vector {bc : Boundary} {n : ℕ} {s : Config n}
    (hs : pivotLinked bc s) :
    Pi.single s (1 : ℂ) ∈ linkedVectors (bondAlgebra bc n) (Pi.single (allMinus n) 1) := by
  change Matrix.vecMulVec _ _ ∈ _ ∧ Matrix.vecMulVec _ _ ∈ _
  have e (x y : Config n) :
      Matrix.vecMulVec (Pi.single x (1 : ℂ)) (star (Pi.single y 1)) = Matrix.single x y 1 := by
    simpa only [PiLp.ofLp_single] using euclidean_single_pair_eq_matrix_single x y
  rw [e, e]
  exact hs

theorem constraint_range_linked {bc : Boundary} {n : ℕ} (hn : 3 ≤ n)
    (q : BondConstraint bc n) :
    LinearMap.range (constraintOperator q).toEuclideanLin ≤
      linkedStates (bondAlgebra bc n) (Pi.single (allMinus n) 1) := by
  cases q with
  | bulk j fits =>
    change LinearMap.range (embedBlock j (projector tripleScarSpaceᗮ)).toEuclideanLin ≤ _
    let t : Config 3 := allMinus 3
    have ht : EuclideanSpace.single t (1 : ℂ) ∈ tripleScarSpaceᗮ := by
      simpa only [doubleMinus_allMinus, t] using doubleMinus_mem_forbidden false .minus
    apply embedded_projector_range_linked (bondAlgebra bc n) j hn _ t (allMinus n) ht
      (fun x hx y hy => bulk_rank_one_mem j fits x y hx hy)
    intro o
    apply pair_pivotLinked_as_vector
    obtain ⟨p,hp,hi⟩ := triple_contains_ordinary_pair hn j
    refine official_sweep_to_pair bc hn _ p hp ?_
    intro i hi'
    exact allMinus_block_reference j hn o i (hi i hi')
  | edge hbc htwo j right fits =>
    subst bc
    change LinearMap.range (embedBlock j (projector (endAllowed right)ᗮ)).toEuclideanLin ≤ _
    let t : Config 2 := fun _ => .minus
    have ht : EuclideanSpace.single t (1 : ℂ) ∈ (endAllowed right)ᗮ := by
      have e : (![Spin.minus,Spin.minus] : Config 2) = t := by funext i; fin_cases i <;> rfl
      simpa [ket₂,e] using allMinusPair_end_forbidden right
    apply embedded_projector_range_linked (bondAlgebra .openEnds n) j htwo _ t (allMinus n) ht
      (fun x hx y hy => end_rank_one_mem htwo j right fits x y hx hy)
    intro o
    have hj : j.val+2 ≤ n := by cases right <;> simp_all <;> omega
    apply pair_pivotLinked_as_vector
    refine official_sweep_to_pair .openEnds hn _ j.val hj ?_
    intro i hi
    exact allMinus_block_reference j htwo o i (boundary_pair_is_ordinary j hj i hi)

def officialCommonKernel (bc : Boundary) (n : ℕ) : Submodule ℂ (State n) :=
  ⨅ q : BondConstraint bc n, LinearMap.ker (constraintOperator q).toEuclideanLin

/-- The global forbidden sector is covered by exact legal local generators,
so a Hermitian error which kills the entire common kernel belongs to B. -/
theorem official_kill_commonKernel_mem {bc : Boundary} {n : ℕ} (hn : 3 ≤ n)
    (D : Operator n) (hD : D.IsHermitian)
    (hkill : officialCommonKernel bc n ≤ LinearMap.ker D.toEuclideanLin) :
    D ∈ bondAlgebra bc n := by
  classical
  refine hermitian_error_mem_of_linked (bondAlgebra bc n) (Pi.single (allMinus n) 1)
    ?_ (officialCommonKernel bc n) D hD hkill ?_
  · rw [dotProduct_single_one]
    change star ((Pi.single (allMinus n) (1 : ℂ) : Config n → ℂ) (allMinus n)) = 1
    simp
  · exact linked_of_ranges _ _ constraintOperator constraint_hermitian (constraint_range_linked hn)

#print axioms constraint_range_linked
#print axioms official_kill_commonKernel_mem
end
end PC3072OfficialBridge
