import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open Matrix

namespace PC2675Deletion
section Algebra

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Replace one scalar on the diagonal, preserving every off-diagonal entry. -/
def replaceDiagonalEntry (M : Matrix (Fin (n+1)) (Fin (n+1)) R) (i : Fin (n+1)) (x : R) :
    Matrix (Fin (n+1)) (Fin (n+1)) R :=
  M.updateRow i (Function.update (M i) i x)

/-- The coefficient of an on-site variable is exactly the complementary principal minor. -/
theorem det_replaceDiagonalEntry
    (M : Matrix (Fin (n+1)) (Fin (n+1)) R) (i : Fin (n+1)) (x : R) :
    (replaceDiagonalEntry M i x).det =
      (replaceDiagonalEntry M i 0).det + x * (M.submatrix i.succAbove i.succAbove).det := by
  unfold replaceDiagonalEntry
  let e : Fin (n+1) → R := fun j => if j = i then 1 else 0
  have hrow : Function.update (M i) i x = Function.update (M i) i 0 + x • e := by
    funext j
    by_cases h : j = i
    · subst j
      simp [e]
    · simp [e, h]
  rw [hrow, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
  congr 1
  have hminor : (M.updateRow i e).submatrix i.succAbove i.succAbove =
      M.submatrix i.succAbove i.succAbove := by
    ext a b
    simp [Matrix.submatrix_apply, Matrix.updateRow_ne (i.succAbove_ne a)]
  rw [Matrix.det_succ_row (M.updateRow i e) i, Finset.sum_eq_single i]
  · have hev : (-1 : R)^((i:ℕ)+(i:ℕ)) = 1 := by
      rw [← two_mul, pow_mul]
      simp
    simp [hev, e, hminor]
  · intro j _ hj
    simp [e, hj]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

theorem replaceDiagonalEntry_eq_ofFun (M : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (i : Fin (n+1)) (x : R) (u v : Fin (n+1)) :
    replaceDiagonalEntry M i x u v = if u = i ∧ v = i then x else M u v := by
  by_cases hu : u = i
  · subst u
    by_cases hv : v = i <;> simp [replaceDiagonalEntry, hv]
  · simp [replaceDiagonalEntry, hu, Matrix.updateRow_ne hu]

/-- Adding a diagonal vector commutes with deleting the distinguished site. -/
theorem minor_add_diagonal_insert (M : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (i : Fin (n+1)) (x : R) (q : Fin n → R) :
    (M + Matrix.diagonal (i.insertNth x q)).submatrix i.succAbove i.succAbove =
      M.submatrix i.succAbove i.succAbove + Matrix.diagonal q := by
  ext a b
  change M (i.succAbove a) (i.succAbove b) +
    Matrix.diagonal (i.insertNth x q) (i.succAbove a) (i.succAbove b) =
      M (i.succAbove a) (i.succAbove b) + Matrix.diagonal q a b
  by_cases h : a = b
  · subst b
    simp
  · have h' : i.succAbove a ≠ i.succAbove b := fun h' => h (Fin.succAbove_right_injective h')
    simp [Matrix.diagonal_apply_ne, h, h']

/-- On the true diagonal-addition model, varying one noise coordinate has linear coefficient
given by the disordered matrix on the complement, not by the clean complement. -/
theorem det_add_diagonal_insert (M : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (i : Fin (n+1)) (x : R) (q : Fin n → R) :
    (M + Matrix.diagonal (i.insertNth x q)).det =
      (M + Matrix.diagonal (i.insertNth 0 q)).det +
      x * (M.submatrix i.succAbove i.succAbove + Matrix.diagonal q).det := by
  let M₀ := M + Matrix.diagonal (i.insertNth 0 q)
  have hrep (y : R) :
      replaceDiagonalEntry M₀ i (M i i + y) = M + Matrix.diagonal (i.insertNth y q) := by
    ext u v
    rw [replaceDiagonalEntry_eq_ofFun]
    by_cases hu : u = i
    · subst u
      by_cases hv : v = i
      · subst v
        simp
      · simp [hv, Ne.symm hv, M₀, Matrix.diagonal_apply_ne]
    · by_cases huv : u = v
      · subst v
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hu
        simp [M₀, i.succAbove_ne j]
      · simp [hu, huv, M₀, Matrix.diagonal_apply_ne]
  have hminor := minor_add_diagonal_insert M i 0 q
  have h₁ := det_replaceDiagonalEntry M₀ i (M i i + x)
  have h₀ := det_replaceDiagonalEntry M₀ i (M i i + 0)
  rw [hrep, hminor, add_mul] at h₁
  rw [hrep, hminor, add_zero] at h₀
  rw [h₁, h₀, add_assoc]
end Algebra

#print axioms det_replaceDiagonalEntry
#print axioms det_add_diagonal_insert
end PC2675Deletion
