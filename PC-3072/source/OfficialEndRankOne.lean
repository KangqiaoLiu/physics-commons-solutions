import BulkRankOne

open PC003072 Matrix
open scoped Matrix InnerProductSpace ComplexStarModule

namespace PC3072OfficialBridge
open PC3072BlockTensor
noncomputable section

def endAllowed (right : Bool) : Submodule ℂ (State 2) :=
  Submodule.span ℂ ({
    ket₂ .plus .zero - ket₂ .zero .plus,
    (if right then ket₂ .minus .plus else ket₂ .plus .minus) - ket₂ .zero .zero,
    ket₂ .plus .plus} : Set (State 2))

theorem endProjector_eq (right : Bool) :
    (if right then rightProjector else leftProjector) = projector (endAllowed right)ᗮ := by
  cases right <;> rfl

theorem allMinusPair_end_forbidden (right : Bool) :
    ket₂ .minus .minus ∈ (endAllowed right)ᗮ := by
  apply (Submodule.mem_orthogonal' _ _).mpr
  intro v hv
  unfold endAllowed at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · simp [ket₂, EuclideanSpace.inner_single_left, PiLp.single_apply,
        Pi.single_apply, Matrix.cons_val_zero]
    · cases right <;> simp [ket₂, EuclideanSpace.inner_single_left, PiLp.single_apply,
        Pi.single_apply, Matrix.cons_val_zero]
    · simp [ket₂, EuclideanSpace.inner_single_left, PiLp.single_apply,
        Pi.single_apply, Matrix.cons_val_zero]
  | zero => simp
  | add x y _ _ hx hy => simp [inner_add_right,hx,hy]
  | smul c x _ hx => simp [inner_smul_right,hx]

theorem end_rank_one_mem {n : ℕ} (hn : 2 ≤ n) (j : Fin n) (right : Bool)
    (hj : if right then j.val+2 = n else j.val = 0)
    (x y : State 2) (hx : x ∈ (endAllowed right)ᗮ) (hy : y ∈ (endAllowed right)ᗮ) :
    embedBlock j (Matrix.vecMulVec x.ofLp (star y.ofLp)) ∈ bondAlgebra .openEnds n := by
  have hsub : compressedAt j (projector (endAllowed right)ᗮ) ⊆ bondAlgebra .openEnds n := by
    intro G hG
    apply Algebra.subset_adjoin
    apply Set.mem_union_right
    simp only [if_pos rfl]
    refine ⟨hn,j,?_⟩
    cases right
    · left
      refine ⟨hj,?_⟩
      rwa [show leftProjector = projector (endAllowed false)ᗮ by rfl]
    · right
      refine ⟨hj,?_⟩
      rwa [show rightProjector = projector (endAllowed true)ᗮ by rfl]
  have e := compression_mem_of_hermitian_mem (bondAlgebra .openEnds n) j
    (projector (endAllowed right)ᗮ) hsub (Matrix.vecMulVec x.ofLp (star y.ofLp))
  rwa [compression_fixes_rank_one _ _ _ hx hy] at e

#print axioms allMinusPair_end_forbidden
#print axioms end_rank_one_mem
end
end PC3072OfficialBridge
