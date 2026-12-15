import PC2675SineOneD
import PC2675DetNorm
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Kronecker

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

namespace PC2675Zero
noncomputable section

def sineVector {n : ℕ} (j : Fin n) (i : Fin n) : ℝ := sineAmplitude j (i.val+1)

theorem sineV_eigen {n : ℕ} (j : Fin n) :
    pathHop n *ᵥ sineVector j = sineEigenvalue j • sineVector j :=
  sine_path_eigenvector j

theorem pathHop_symmetric (n : ℕ) : (pathHop n).IsSymm := by
  ext i j
  simp only [pathHop,transpose_apply,Matrix.of_apply]
  rw [add_comm]

theorem sineV_orthog {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    sineVector i ⬝ᵥ sineVector j = 0 := by
  have h := (pathHop_symmetric n).dotProduct_mulVec_comm (x := sineVector i) (y := sineVector j)
  rw [sineV_eigen j,sineV_eigen i,dotProduct_smul,dotProduct_smul,
    dotProduct_comm (sineVector j) (sineVector i)] at h
  have hne : sineEigenvalue i ≠ sineEigenvalue j := fun he => hij (sineEigenvalue_injective n he)
  by_contra hNon
  exact hne (mul_right_cancel₀ hNon h.symm)

def sineLength {n : ℕ} (j : Fin n) : ℝ := Real.sqrt (sineVector j ⬝ᵥ sineVector j)

theorem sineV_dot_self_nonneg {n : ℕ} (j : Fin n) :
    0 ≤ sineVector j ⬝ᵥ sineVector j :=
  Finset.sum_nonneg (fun i _ => mul_self_nonneg (sineVector j i))

theorem sineLength_pos {n : ℕ} (j : Fin n) : 0 < sineLength j :=
  Real.sqrt_pos.2 (lt_of_le_of_ne (sineV_dot_self_nonneg j)
    (fun h => sine_path_vector_nonzero j (dotProduct_self_eq_zero.mp h.symm)))

theorem sineLength_mul_self {n : ℕ} (j : Fin n) :
    sineLength j*sineLength j = sineVector j ⬝ᵥ sineVector j :=
  Real.mul_self_sqrt (sineV_dot_self_nonneg j)

def sineOrtho (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i j => sineVector j i / sineLength j)

theorem sineOrtho_transpose_mul (n : ℕ) : (sineOrtho n)ᵀ * sineOrtho n = 1 := by
  ext i j
  have h (k : Fin n) :
      (sineVector i k/sineLength i)*(sineVector j k/sineLength j) =
      sineVector i k*sineVector j k/(sineLength i*sineLength j) :=
    div_mul_div_comm _ _ _ _
  simp only [Matrix.mul_apply,transpose_apply,sineOrtho,Matrix.of_apply,h,← Finset.sum_div]
  change (sineVector i ⬝ᵥ sineVector j)/(sineLength i*sineLength j) = (1 : Matrix (Fin n) (Fin n) ℝ) i j
  by_cases hij : i=j
  · subst j
    rw [sineLength_mul_self]
    exact (div_self (ne_of_gt (lt_of_le_of_ne (sineV_dot_self_nonneg i)
      (fun h => sine_path_vector_nonzero i (dotProduct_self_eq_zero.mp h.symm))))).trans
      (Matrix.one_apply_eq _).symm
  · rw [sineV_orthog hij, zero_div, Matrix.one_apply_ne hij]

theorem pathHop_mul_sineOrtho (n : ℕ) :
    pathHop n * sineOrtho n = sineOrtho n * diagonal (fun j => sineEigenvalue j) := by
  ext i j
  rw [Matrix.mul_diagonal]
  simp only [Matrix.mul_apply, sineOrtho, Matrix.of_apply, ← mul_div_assoc, ← Finset.sum_div]
  have h := congrFun (sineV_eigen j) i
  change (pathHop n *ᵥ sineVector j) i = sineEigenvalue j * sineVector j i at h
  change (pathHop n *ᵥ sineVector j) i / sineLength j =
    sineVector j i / sineLength j * sineEigenvalue j
  rw [h]
  ring

def sineUnitary (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := (sineOrtho n).map Complex.ofRealHom

def pathComplex (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := (pathHop n).map Complex.ofRealHom

theorem sineUnitary_star_mul (n : ℕ) : (sineUnitary n)ᴴ * sineUnitary n = 1 := by
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M.map Complex.ofRealHom)
    (sineOrtho_transpose_mul n)
  have hStar : (sineUnitary n)ᴴ = ((sineOrtho n)ᵀ).map Complex.ofRealHom := by
    ext i j
    simp [sineUnitary,Matrix.conjTranspose_apply]
  rw [hStar,sineUnitary]
  simpa only [Matrix.map_mul, Matrix.map_one _ (map_zero Complex.ofRealHom) (map_one Complex.ofRealHom)] using h

theorem sineUnitary_mem_unitary (n : ℕ) : sineUnitary n ∈ unitary (Matrix (Fin n) (Fin n) ℂ) :=
  Unitary.mem_iff.mpr ⟨sineUnitary_star_mul n, mul_eq_one_comm.mp (sineUnitary_star_mul n)⟩

theorem pathComplex_mul_sineUnitary (n : ℕ) :
    pathComplex n * sineUnitary n = sineUnitary n * diagonal (fun j : Fin n => (sineEigenvalue j:ℂ)) := by
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M.map Complex.ofRealHom)
    (pathHop_mul_sineOrtho n)
  have hD : (diagonal (fun j : Fin n => sineEigenvalue j)).map Complex.ofRealHom =
      diagonal (fun j : Fin n => (sineEigenvalue j:ℂ)) := by
    ext i j
    by_cases h : i=j <;> simp [h,Complex.ofRealHom]
  simpa only [pathComplex,sineUnitary,Matrix.map_mul,hD] using h

#print axioms sineUnitary_mem_unitary
#print axioms pathComplex_mul_sineUnitary

end
end PC2675Zero

