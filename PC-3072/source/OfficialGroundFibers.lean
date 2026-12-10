import BulkRankOne
import ProjectionKernels

open PC003072 Matrix
open scoped Matrix Kronecker ComplexOrder

namespace PC3072OfficialBridge
open PC3072BlockTensor
noncomputable section

theorem projector_mul_self_aux {k : ℕ} (W : Submodule ℂ (State k)) :
    projector W * projector W = projector W := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul_same]
  simp only [projector, LinearEquiv.apply_symm_apply]
  exact congrArg ContinuousLinearMap.toLinearMap W.isIdempotentElem_starProjection

theorem embed_projector_psd {n k : ℕ} (j : Fin n) (hk : k ≤ n)
    (W : Submodule ℂ (State k)) : (embedBlock j (projector W)).PosSemidef := by
  apply AKLTSingleLiftAux.projection_psd
  · change (embedBlock j (projector W)).conjTranspose = embedBlock j (projector W)
    rw [embedBlock_conjTranspose, (projector_hermitian W).eq]
  · rw [← embedBlock_mul j hk, projector_mul_self_aux]

theorem ground_bond_vanish {v : State 3} (hv : v ∈ threeSiteGround) :
    embedBlock (0 : Fin 3) (projector spinTwoSpace) *ᵥ v.ofLp = 0 ∧
    embedBlock (1 : Fin 3) (projector spinTwoSpace) *ᵥ v.ofLp = 0 := by
  have he := LinearMap.mem_ker.mp hv
  exact AKLTSingleLiftAux.kernel_add_psd _ _
    (embed_projector_psd (0 : Fin 3) (by decide) spinTwoSpace)
    (embed_projector_psd (1 : Fin 3) (by decide) spinTwoSpace) _
    (congrArg WithLp.ofLp he)

/-- Observable fiber when the configuration outside the ordered interval is fixed. -/
def fiber {n k : ℕ} (j : Fin n) (hk : k ≤ n)
    (v : Config n → ℂ) (w : Outside (k := k) j → Spin) : Config k → ℂ :=
  fun a => v ((coord j hk).symm (a,w))

theorem embedBlock_mulVec_fiber {n k : ℕ} (j : Fin n) (hk : k ≤ n) (M : Operator k)
    (v : Config n → ℂ) (w : Outside (k := k) j → Spin) (a : Config k) :
    fiber j hk (embedBlock j M *ᵥ v) w a = (M *ᵥ fiber j hk v w) a := by
  classical
  let e := coord j hk
  let I : Matrix (Outside (k := k) j → Spin) (Outside (k := k) j → Spin) ℂ := 1
  have h (bc : Config k × (Outside (k := k) j → Spin)) :
      embedBlock j M (e.symm (a,w)) (e.symm bc) = M a bc.1 * I w bc.2 := by
    exact congrFun (congrFun (reindex_embedBlock j hk M) (a,w)) bc
  change ∑ c : Config n, embedBlock j M (e.symm (a,w)) c * v c = _
  rw [← e.symm.sum_comp (fun c => embedBlock j M (e.symm (a,w)) c * v c)]
  simp_rw [h]
  rw [Fintype.sum_prod_type]
  change ∑ b : Config k, ∑ c, M a b * I w c * v (e.symm (b,c)) = _
  simp only [I, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  simp [Matrix.mulVec, dotProduct, fiber, e]

theorem ground_fiber_is_killed {v : State 3} (hv : v ∈ threeSiteGround)
    (j : Fin 3) (hj : j = 0 ∨ j = 1) (w : Outside (k := 2) j → Spin) :
    projector spinTwoSpace *ᵥ fiber j (by decide) v.ofLp w = 0 := by
  have hz : embedBlock j (projector spinTwoSpace) *ᵥ v.ofLp = 0 := by
    rcases hj with rfl | rfl
    · exact (ground_bond_vanish hv).1
    · exact (ground_bond_vanish hv).2
  funext a
  rw [← embedBlock_mulVec_fiber, hz]
  rfl

#print axioms ground_bond_vanish
#print axioms embedBlock_mulVec_fiber
#print axioms ground_fiber_is_killed
end
end PC3072OfficialBridge
