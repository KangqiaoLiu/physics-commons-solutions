import OfficialScarRows
import BulkRankOne

open PC003072 Matrix
open scoped Matrix InnerProductSpace

namespace PC3072OfficialBridge
open PC3072LocalCertificate PC3072BlockTensor

def doubleMinusConfig (right : Bool) (s : Spin) : Config 3 :=
  if right then ![s,.minus,.minus] else ![.minus,.minus,s]

def doubleMinusRow (right : Bool) (s : Spin) : Fin 25 :=
  ⟨(if right then 3 else 0) + (spinDigit s).val, by split <;> omega⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem doubleMinus_test_row (r : Bool) (s : Spin) (i : Fin 27) :
    tests (doubleMinusRow r s) i = if i = certIndex (doubleMinusConfig r s) then 1 else 0 := by
  cases r <;> cases s <;> fin_cases i <;> decide

theorem scar_doubleMinus_zero {v : State 3} (hv : v ∈ tripleScarSpace) (r : Bool) (s : Spin) :
    v (doubleMinusConfig r s) = 0 := by
  classical
  have h := congrFun (official_scar_satisfies_tests hv) (doubleMinusRow r s)
  change (∑ i : Fin 27, (tests (doubleMinusRow r s) i : ℂ) * v (certIndex.symm i)) = 0 at h
  simp [doubleMinus_test_row, Int.cast_ite, ite_mul] at h
  exact h

theorem doubleMinus_mem_forbidden (r : Bool) (s : Spin) :
    EuclideanSpace.single (doubleMinusConfig r s) (1 : ℂ) ∈ tripleScarSpaceᗮ := by
  rw [Submodule.mem_orthogonal']
  intro v hv
  simpa [EuclideanSpace.inner_single_left] using scar_doubleMinus_zero hv r s

/-- These are actual official generators, not a model of the algebra. -/
theorem official_doubleMinus_unit {n : ℕ} {bc : Boundary} (j : Fin n)
    (hj : blockFits bc j 3) (r₁ r₂ : Bool) (s t : Spin) :
    embedBlock j (Matrix.vecMulVec
      (EuclideanSpace.single (doubleMinusConfig r₁ s) (1 : ℂ)).ofLp
      (star (EuclideanSpace.single (doubleMinusConfig r₂ t) (1 : ℂ)).ofLp)) ∈
      bondAlgebra bc n :=
  bulk_rank_one_mem j hj _ _ (doubleMinus_mem_forbidden _ _) (doubleMinus_mem_forbidden _ _)

#print axioms scar_doubleMinus_zero
#print axioms official_doubleMinus_unit
end PC3072OfficialBridge
