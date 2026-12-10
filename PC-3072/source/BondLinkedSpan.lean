import BondSupportedMatrix
import Mathlib.Analysis.Complex.Basic

open Matrix
open scoped Matrix ComplexStarModule
namespace PC3072OfficialBridge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def linkedVectors (B : Subalgebra ℂ (Matrix ι ι ℂ)) (r : ι → ℂ) :
    Submodule ℂ (ι → ℂ) where
  carrier := {x | Matrix.vecMulVec x (star r) ∈ B ∧ Matrix.vecMulVec r (star x) ∈ B}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨h₁,h₂⟩ ⟨h₃,h₄⟩
    refine ⟨?_, ?_⟩
    · rw [Matrix.add_vecMulVec]
      exact B.add_mem h₁ h₃
    · rw [star_add, Matrix.vecMulVec_add]
      exact B.add_mem h₂ h₄
  smul_mem' := by
    rintro c x ⟨h₁,h₂⟩
    refine ⟨?_, ?_⟩
    · rw [Matrix.smul_vecMulVec]
      exact B.smul_mem h₁ c
    · rw [star_smul, Matrix.vecMulVec_smul]
      exact B.smul_mem h₂ (star c)

def linkedStates (B : Subalgebra ℂ (Matrix ι ι ℂ)) (r : ι → ℂ) :
    Submodule ℂ (EuclideanSpace ℂ ι) :=
  (linkedVectors B r).comap (WithLp.linearEquiv 2 ℂ (ι → ℂ)).toLinearMap

theorem linked_rankOne_mem (B : Subalgebra ℂ (Matrix ι ι ℂ)) (r : ι → ℂ)
    (hr : star r ⬝ᵥ r = 1) {x y : ι → ℂ}
    (hx : x ∈ linkedVectors B r) (hy : y ∈ linkedVectors B r) :
    Matrix.vecMulVec x (star y) ∈ B := by
  change Matrix.vecMulVec x (star r) ∈ B ∧ _ at hx
  change _ ∧ Matrix.vecMulVec r (star y) ∈ B at hy
  rw [← rankOne_pivot_factor x y r hr]
  exact B.mul_mem hx.1 hy.2

theorem linked_of_ranges (B : Subalgebra ℂ (Matrix ι ι ℂ)) (r : ι → ℂ)
    {J : Type*} (Q : J → Matrix ι ι ℂ) (hQ : ∀ j, (Q j).IsHermitian)
    (h : ∀ j, LinearMap.range (Q j).toEuclideanLin ≤ linkedStates B r) :
    (⨅ j, LinearMap.ker (Q j).toEuclideanLin)ᗮ ≤ linkedStates B r := by
  rw [common_kernel_orthogonal Q hQ]
  exact iSup_le h

/-- Final generic algebra implication: a Hermitian error that kills the
common kernel belongs to the algebra once every forbidden state is pivot-linked. -/
theorem hermitian_error_mem_of_linked (B : Subalgebra ℂ (Matrix ι ι ℂ)) (r : ι → ℂ)
    (hr : star r ⬝ᵥ r = 1) (K : Submodule ℂ (EuclideanSpace ℂ ι))
    (D : Matrix ι ι ℂ) (hD : D.IsHermitian)
    (hkill : K ≤ LinearMap.ker D.toEuclideanLin)
    (hlink : Kᗮ ≤ linkedStates B r) : D ∈ B := by
  let U := Kᗮ.map (WithLp.linearEquiv 2 ℂ (ι → ℂ)).toLinearMap
  let E : Matrix ι ι ℂ := Matrix.toEuclideanLin.symm Kᗮ.starProjection.toLinearMap
  have heP : E.toEuclideanLin = Kᗮ.starProjection.toLinearMap :=
    LinearEquiv.apply_symm_apply _ _
  have hE : E.IsHermitian := by
    change E.conjTranspose = E
    apply Matrix.toEuclideanLin.injective
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, heP]
    exact Kᗮ.starProjection_isSymmetric.adjoint_eq
  have hsym : D.toEuclideanLin.IsSymmetric := by
    apply (LinearMap.isSymmetric_iff_isSelfAdjoint D.toEuclideanLin).mpr
    apply LinearMap.isSelfAdjoint_iff'.mpr
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hD.eq]
  have hDr : LinearMap.range D.toEuclideanLin ≤ Kᗮ := by
    have e := Submodule.orthogonal_le hkill
    rwa [← hsym.orthogonal_range, Submodule.orthogonal_orthogonal] at e
  have hDE : D * E = D := by
    apply Matrix.toEuclideanLin.injective
    rw [Matrix.toLpLin_mul_same, heP]
    ext v : 1
    have e := congrArg D.toEuclideanLin (K.starProjection_add_starProjection_orthogonal v)
    have hz : D.toEuclideanLin (K.starProjection v) = 0 :=
      LinearMap.mem_ker.mp (hkill (K.starProjection_apply_mem v))
    rw [map_add, hz, zero_add] at e
    exact e
  have hcol (A : Matrix ι ι ℂ) (i : ι) (ha : A.toEuclideanLin (EuclideanSpace.single i 1) ∈ Kᗮ) :
      (fun j => A j i) ∈ U := by
    apply Submodule.mem_map.mpr
    refine ⟨A.toEuclideanLin (EuclideanSpace.single i 1), ha, ?_⟩
    funext j
    change (A *ᵥ (EuclideanSpace.single i (1 : ℂ)).ofLp) j = A j i
    simp [PiLp.ofLp_single, Matrix.mulVec, dotProduct]
  apply supported_error_mem B U D E hE hDE
  · intro i
    exact hcol D i (hDr (LinearMap.mem_range_self _ _))
  · intro i
    apply hcol E i
    rw [heP]
    exact Kᗮ.starProjection_apply_mem _
  · intro x hx y hy
    obtain ⟨x',hx',rfl⟩ := Submodule.mem_map.mp hx
    obtain ⟨y',hy',rfl⟩ := Submodule.mem_map.mp hy
    exact linked_rankOne_mem B r hr (hlink hx') (hlink hy')

#print axioms linked_of_ranges
#print axioms hermitian_error_mem_of_linked
end PC3072OfficialBridge
