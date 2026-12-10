import BlockTensor

open PC003072 Matrix
open scoped ComplexStarModule
namespace PC3072BlockTensor
noncomputable section

theorem projector_hermitian {k : ℕ} (W : Submodule ℂ (State k)) :
    (projector W).IsHermitian := by
  change (projector W).conjTranspose = projector W
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  simp only [projector, LinearEquiv.apply_symm_apply]
  exact W.starProjection_isSymmetric.adjoint_eq

theorem projector_fixes {k : ℕ} (W : Submodule ℂ (State k)) (v : State k) (hv : v ∈ W) :
    (projector W).mulVec v.ofLp = v.ofLp := by
  have h : (projector W).toEuclideanLin v = v := by
    simp only [projector, LinearEquiv.apply_symm_apply]
    exact W.starProjection_eq_self_iff.mpr hv
  exact congrArg WithLp.ofLp h

/-- A projector sandwich fixes the rank-one operator between two vectors in
the projected space. -/
theorem compression_fixes_rank_one {k : ℕ} (W : Submodule ℂ (State k))
    (v w : State k) (hv : v ∈ W) (hw : w ∈ W) :
    projector W * Matrix.vecMulVec v.ofLp (star w.ofLp) * projector W =
      Matrix.vecMulVec v.ofLp (star w.ofLp) := by
  have hrow : star w.ofLp ᵥ* projector W = star w.ofLp := by
    have hh := Matrix.star_mulVec (projector W) w.ofLp
    rw [projector_fixes W w hw, (projector_hermitian W).eq] at hh
    exact hh.symm
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, projector_fixes W v hv, hrow]

theorem embed_add_aux {n k : ℕ} (j : Fin n) (M N : Operator k) :
    embedBlock j (M + N) = embedBlock j M + embedBlock j N := by
  classical
  ext a b
  simp only [embedBlock, Matrix.add_apply]
  split_ifs <;> simp

theorem embed_smul_aux {n k : ℕ} (j : Fin n) (c : ℂ) (M : Operator k) :
    embedBlock j (c • M) = c • embedBlock j M := by
  classical
  ext a b
  simp only [embedBlock, Matrix.smul_apply]
  split_ifs <;> simp

theorem compression_mem_of_hermitian_mem
    {n k : ℕ} (A : Subalgebra ℂ (Operator n)) (j : Fin n) (P : Operator k)
    (hg : compressedAt j P ⊆ A) (h : Operator k) :
    embedBlock j (P * h * P) ∈ A := by
  let u : Operator k := (ℜ h : Operator k)
  let v : Operator k := (ℑ h : Operator k)
  have hu : u.IsHermitian := (ℜ h).prop
  have hv : v.IsHermitian := (ℑ h).prop
  have hsplit : u + Complex.I • v = h := realPart_add_I_smul_imaginaryPart h
  have huA : embedBlock j (P * u * P) ∈ A := hg ⟨u, hu, rfl⟩
  have hvA : embedBlock j (P * v * P) ∈ A := hg ⟨v, hv, rfl⟩
  have hs :
      embedBlock j (P * h * P) =
        embedBlock j (P * u * P) + Complex.I • embedBlock j (P * v * P) := by
    rw [← hsplit, mul_add, add_mul, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, embed_add_aux, embed_smul_aux]
  rw [hs]
  exact A.add_mem huA (Subalgebra.smul_mem A hvA _)

/-- Under the actual registered definitions, a rank-one operator between
any two states orthogonal to the three-site scar space belongs to B. -/
theorem bulk_rank_one_mem {n : ℕ} {bc : Boundary} (j : Fin n) (hj : blockFits bc j 3)
    (v w : State 3) (hv : v ∈ tripleScarSpaceᗮ) (hw : w ∈ tripleScarSpaceᗮ) :
    embedBlock j (Matrix.vecMulVec v.ofLp (star w.ofLp)) ∈ bondAlgebra bc n := by
  have h := compression_mem_of_hermitian_mem (bondAlgebra bc n) j bulkProjector
    (fun _ hG => Algebra.subset_adjoin (Set.mem_union_left _ ⟨j, hj, hG⟩))
    (Matrix.vecMulVec v.ofLp (star w.ofLp))
  rwa [bulkProjector, compression_fixes_rank_one _ _ _ hv hw] at h

#print axioms bulk_rank_one_mem
end
end PC3072BlockTensor

