import BondFiberGate
import BondLinkedSpan

open PC003072 Matrix
open scoped Matrix
namespace PC3072OfficialBridge
open PC3072BlockTensor

/-- All columns in the range of an embedded projector are linked if its
local rank-one operators are available and each reference exterior is linked. -/
theorem embedded_projector_range_linked {n k : ℕ}
    (B : Subalgebra ℂ (Operator n)) (j : Fin n) (hk : k ≤ n)
    (W : Submodule ℂ (State k)) (t : Config k) (r : Config n)
    (ht : EuclideanSpace.single t (1 : ℂ) ∈ W)
    (hgate : ∀ x ∈ W, ∀ y ∈ W,
      embedBlock j (Matrix.vecMulVec (WithLp.ofLp x) (star (WithLp.ofLp y))) ∈ B)
    (hpivot : ∀ o : Outside (k := k) j → Spin,
      Pi.single ((coord j hk).symm (t,o)) (1 : ℂ) ∈ linkedVectors B (Pi.single r 1)) :
    LinearMap.range (embedBlock j (projector W)).toEuclideanLin ≤
      linkedStates B (Pi.single r 1) := by
  intro v hv
  obtain ⟨u,rfl⟩ := LinearMap.mem_range.mp hv
  change embedBlock j (projector W) *ᵥ u.ofLp ∈ linkedVectors B (Pi.single r 1)
  let f := embedBlock j (projector W) *ᵥ u.ofLp
  have hF (o : Outside (k := k) j → Spin) :
      WithLp.toLp 2 (fiber j hk f o) ∈ W := by
    have h : fiber j hk f o = projector W *ᵥ fiber j hk u.ofLp o := by
      funext a
      exact embedBlock_mulVec_fiber j hk _ _ _ a
    rw [h]
    have hh : (projector W).toEuclideanLin (WithLp.toLp 2 (fiber j hk u.ofLp o)) ∈ W := by
      simpa only [projector, LinearEquiv.apply_symm_apply, ContinuousLinearMap.coe_coe] using
        W.starProjection_apply_mem (WithLp.toLp 2 (fiber j hk u.ofLp o))
    exact hh
  change f ∈ linkedVectors B (Pi.single r 1)
  rw [← sum_fixedExterior_fibers j hk f]
  apply Submodule.sum_mem
  intro o _
  have hL := hgate (WithLp.toLp 2 (fiber j hk f o)) (hF o) (EuclideanSpace.single t 1) ht
  have hR := hgate (EuclideanSpace.single t 1) ht (WithLp.toLp 2 (fiber j hk f o)) (hF o)
  have href := hpivot o
  change Matrix.vecMulVec (Pi.single ((coord j hk).symm (t,o)) 1) (star (Pi.single r 1)) ∈ B ∧
    Matrix.vecMulVec (Pi.single r 1) (star (Pi.single ((coord j hk).symm (t,o)) 1)) ∈ B at href
  have hL' : embedBlock j (Matrix.vecMulVec (fiber j hk f o) (star (Pi.single t 1))) ∈ B := by
    simpa only [WithLp.ofLp_toLp, PiLp.ofLp_single] using hL
  have hR' : embedBlock j (Matrix.vecMulVec (Pi.single t 1) (star (fiber j hk f o))) ∈ B := by
    simpa only [WithLp.ofLp_toLp, PiLp.ofLp_single] using hR
  constructor
  · rw [← embed_rankOne_fixedExterior j hk (fiber j hk f o) t o r]
    exact B.mul_mem hL' href.1
  · rw [← fixedExterior_rankOne_embed j hk (fiber j hk f o) t o r]
    exact B.mul_mem href.2 hR'

#print axioms embedded_projector_range_linked
end PC3072OfficialBridge
