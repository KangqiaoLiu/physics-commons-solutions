import OfficialScarRows

open PC003072 Matrix
open scoped Matrix

namespace PC3072OfficialBridge
open PC3072BlockTensor PC3072LocalCertificate

theorem official_bulk_fiber_mem {n : ℕ} (j : Fin n) (hlen : 3 ≤ n)
    (v : Config n → ℂ) (hv : embedBlock j bulkProjector *ᵥ v = 0)
    (o : Outside (k := 3) j → Spin) :
    WithLp.toLp 2 (fiber j hlen v o) ∈ tripleScarSpace := by
  let w : State 3 := WithLp.toLp 2 (fiber j hlen v o)
  have hz : bulkProjector *ᵥ w.ofLp = 0 := by
    funext a
    change (bulkProjector *ᵥ fiber j hlen v o) a = 0
    rw [← embedBlock_mulVec_fiber, hv]
    rfl
  have hproj : tripleScarSpaceᗮ.starProjection w = 0 := by
    have h' : bulkProjector.toEuclideanLin w = 0 := congrArg (WithLp.toLp 2) hz
    simpa only [bulkProjector, projector, LinearEquiv.apply_symm_apply,
      ContinuousLinearMap.coe_coe] using h'
  have hm := (Submodule.starProjection_apply_eq_zero_iff _).mp hproj
  simpa using hm

theorem official_bulk_fiber_tests {n : ℕ} (j : Fin n) (hlen : 3 ≤ n)
    (v : Config n → ℂ) (hv : embedBlock j bulkProjector *ᵥ v = 0)
    (o : Outside (k := 3) j → Spin) :
    tests.map (Int.castRingHom ℂ) *ᵥ (fiber j hlen v o ∘ certIndex.symm) = 0 :=
  official_scar_satisfies_tests (official_bulk_fiber_mem j hlen v hv o)

#print axioms official_bulk_fiber_mem
#print axioms official_bulk_fiber_tests
end PC3072OfficialBridge
