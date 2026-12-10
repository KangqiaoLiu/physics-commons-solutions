import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Data.Matrix.Basis

open Matrix
open scoped Matrix InnerProductSpace

namespace PC3072OfficialBridge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The complementary sector is the sum of the ranges of the Hermitian
constraints, without an assumption of commutation between them. -/
theorem common_kernel_orthogonal {J : Type*} (Q : J → Matrix ι ι ℂ)
    (hQ : ∀ j, (Q j).IsHermitian) :
    (⨅ j, LinearMap.ker (Q j).toEuclideanLin)ᗮ =
      ⨆ j, LinearMap.range (Q j).toEuclideanLin := by
  have h (j : J) : LinearMap.ker (Q j).toEuclideanLin =
      (LinearMap.range (Q j).toEuclideanLin)ᗮ := by
    rw [LinearMap.orthogonal_range, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, (hQ j).eq]
  simp_rw [h]
  rw [Submodule.iInf_orthogonal, Submodule.orthogonal_orthogonal]

/-- Rank-one factors through a common normalized pivot. -/
theorem rankOne_pivot_factor (x y r : ι → ℂ)
    (hr : star r ⬝ᵥ r = 1) :
    Matrix.vecMulVec x (star r) * Matrix.vecMulVec r (star y) =
      Matrix.vecMulVec x (star y) := by
  rw [Matrix.vecMulVec_mul_vecMulVec, hr, one_smul]

/-- Sum of paired columns of a Hermitian right factor. -/
theorem mul_of_hermitian_right (D E : Matrix ι ι ℂ) (hE : E.IsHermitian) :
    D * E = ∑ k : ι, Matrix.vecMulVec (fun i => D i k) (star (fun i => E i k)) := by
  ext i j
  have h (k : ι) : star (E j k) = E k j := by
    exact congrFun (congrFun hE.eq k) j
  simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, h]

/-- Membership needs just rank-one coverage of the forbidden sector and a
right projection which acts as the identity on the error's domain. -/
theorem supported_error_mem (B : Subalgebra ℂ (Matrix ι ι ℂ))
    (U : Submodule ℂ (ι → ℂ)) (D E : Matrix ι ι ℂ)
    (hE : E.IsHermitian) (hDE : D * E = D)
    (hDcol : ∀ j, (fun i => D i j) ∈ U)
    (hEcol : ∀ j, (fun i => E i j) ∈ U)
    (hrank : ∀ x ∈ U, ∀ y ∈ U, Matrix.vecMulVec x (star y) ∈ B) :
    D ∈ B := by
  rw [← hDE, mul_of_hermitian_right D E hE]
  exact Subalgebra.sum_mem _ fun k _ => hrank _ (hDcol k) _ (hEcol k)

#print axioms common_kernel_orthogonal
#print axioms rankOne_pivot_factor
#print axioms supported_error_mem
end PC3072OfficialBridge
