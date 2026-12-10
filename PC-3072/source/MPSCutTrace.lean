import IntegerMPS

open PC3072WordReduction
open scoped Matrix

namespace PC3072IntegerMPS

theorem phaseAfter_add (phase : Bool) (a b : ℕ) :
    phaseAfter (phaseAfter phase a) b = phaseAfter phase (a+b) := by
  induction a generalizing phase with
  | zero => simp [phaseAfter]
  | succ a ih =>
    rw [show a+1+b = (a+b)+1 by omega]
    exact ih (!phase)

theorem phaseAfter_even (phase : Bool) (k : ℕ) : phaseAfter phase (2*k) = phase := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+2 by omega, ← phaseAfter_add, ih]
    cases phase <;> rfl

/-- A trace does not change when the origin and its alternating phase move
together. Even length is used to match the phase after passing the seam. -/
theorem trace_word_cut (phase : Bool) (u v : Word) (h : Even (u ++ v).length) :
    Matrix.trace (wordProduct phase (u ++ v)) =
      Matrix.trace (wordProduct (phaseAfter phase u.length) (v ++ u)) := by
  have hp : phaseAfter (phaseAfter phase u.length) v.length = phase := by
    rw [phaseAfter_add]
    obtain ⟨k,hk⟩ := h
    have e : u.length + v.length = 2*k := by simp at hk; omega
    rw [e, phaseAfter_even]
  rw [wordProduct_append, wordProduct_append, hp, Matrix.trace_mul_comm]

/-- Exterior coefficients for a fixed trace pairing, in the verified row order. -/
def exteriorCoeffs (X : Mat) : Fin 4 → ℤ :=
  ![X 0 0, X 1 0, X 0 1, X 1 1]

theorem trace_pairing (T X : Mat) :
    Matrix.trace (T * X) = ∑ j : Fin 4, flatten T j * exteriorCoeffs X j := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_succ,
    flatten, exteriorCoeffs]
  ring

theorem trace_coherent_fiber (phase : Bool) (X : Mat) (i : Fin 27) :
    Matrix.trace (wordProduct phase (triple i) * X) = (W phase *ᵥ exteriorCoeffs X) i := by
  rw [trace_pairing]
  rfl

#print axioms trace_word_cut
#print axioms trace_coherent_fiber
end PC3072IntegerMPS
