import LocalRowCertificate
import WordReduction
import Mathlib.Tactic

/-! PC-3072: exact integer virtual gauge, triple ground/raised fibers and
    arbitrary-length nonzero representatives. Independent of official definitions.
    The finite arithmetic certificates are verified entrywise by kernel reduction.
    This source has not been compiled in the thread environment. -/
namespace PC3072IntegerMPS
open PC3072WordReduction
open PC3072WordReduction.Letter
open PC3072LocalCertificate (ground raising tests)

abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ

def tensor : Letter → Mat
  | minus => !![0, 0; -1, 0]
  | zero => !![-1, 0; 0, 1]
  | plus => !![0, 2; 0, 0]

/-- true = odd one-based site, false = even one-based site. -/
def coherent (oddSite : Bool) : Letter → Mat
  | minus => tensor minus
  | zero => tensor zero
  | plus => if oddSite then !![0, 2; 1, 0] else !![0, 2; -1, 0]

/-- Ordered product with the staggering toggled at every site. -/
def wordProduct : Bool → List Letter → Mat
  | _, [] => 1
  | phase, a :: w => coherent phase a * wordProduct (!phase) w

/-- The phase of the next site after a prefix of length n. -/
def phaseAfter : Bool → ℕ → Bool
  | phase, 0 => phase
  | phase, n+1 => phaseAfter (!phase) n

/-- The ordered product factors at any cut, with the appropriate next phase. -/
theorem wordProduct_append (phase : Bool) (u v : List Letter) :
    wordProduct phase (u ++ v) =
      wordProduct phase u * wordProduct (phaseAfter phase u.length) v := by
  induction u generalizing phase with
  | nil => simp [wordProduct, phaseAfter]
  | cons a u ih =>
      simp only [List.cons_append, List.length_cons, wordProduct, phaseAfter, ih]
      rw [Matrix.mul_assoc]

/-- Lexicographic order (-,0,+), as in LocalRowCertificate. -/
def digit : ℕ → Letter
  | 0 => minus
  | 1 => zero
  | _ => plus

def triple (i : Fin 27) : List Letter :=
  [digit (i.val / 9), digit ((i.val / 3) % 3), digit (i.val % 3)]

def groundProduct (i : Fin 27) : Mat :=
  tensor (digit (i.val / 9)) * tensor (digit ((i.val / 3) % 3)) *
    tensor (digit (i.val % 3))

/-- Four virtual matrix entries in row-major order. -/
def flatten (T : Mat) (j : Fin 4) : ℤ :=
  T ⟨j.val / 2, by have := j.isLt; omega⟩ ⟨j.val % 2, by omega⟩

def V : Matrix (Fin 27) (Fin 4) ℤ := fun i j => flatten (groundProduct i) j

def W (phase : Bool) : Matrix (Fin 27) (Fin 4) ℤ :=
  fun i j => flatten (wordProduct phase (triple i)) j

def groundAll : Matrix (Fin 30) (Fin 27) ℤ := Matrix.of ![
  ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  ![0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  ![0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
]

def V1 : Matrix (Fin 27) (Fin 4) ℤ := Matrix.of ![
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, -4, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 2, 0],
  ![0, 0, 0, 0],
  ![0, 0, 2, 0],
  ![-4, 0, 0, -4],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 2, 0],
  ![4, 0, 0, -4],
  ![0, 0, -4, 0],
  ![4, 0, 0, 4],
  ![0, -8, 0, 0]
]

def V2 : Matrix (Fin 27) (Fin 4) ℤ := Matrix.of ![
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 16, 0]
]

def V3 : Matrix (Fin 27) (Fin 4) ℤ := Matrix.of ![
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0]
]

def high : Matrix (Fin 27) (Fin 3) ℤ := Matrix.of ![
  ![0, 0, 0],
  ![0, 0, 0],
  ![0, 0, 0],
  ![0, 0, 0],
  ![0, 0, 0],
  ![0, 0, 0],
  ![0, 0, 0],
  ![0, 0, 0],
  ![0, 0, 0],
  ![0, 0, 0],
  ![0, 0, 0],
  ![0, 0, 0],
  ![0, 0, 0],
  ![0, 0, 0],
  ![0, 0, 0],
  ![0, 0, 0],
  ![0, 0, 0],
  ![0, 0, -1],
  ![0, 0, 0],
  ![0, 0, 0],
  ![0, 0, 0],
  ![0, 0, 0],
  ![0, 0, 0],
  ![0, 1, 0],
  ![0, 0, 0],
  ![0, 0, 1],
  ![1, 0, 0]
]

def highCoeff : Matrix (Fin 4) (Fin 3) ℤ := Matrix.of ![
  ![0, 1, 1],
  ![-1, 0, 0],
  ![0, 0, 0],
  ![0, -1, 1]
]

-- Individual entries, rather than one enormous decidable matrix equality.
set_option maxRecDepth 10000
set_option maxHeartbeats 0

theorem all_ground_constraints : groundAll * V = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem independent_ground_constraints : ground * V = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem raise_once : raising * V = V1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem raise_twice : raising * V1 = V2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem raise_thrice : raising * V2 = V3 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Multiply by 48 to clear the denominators of exp(Q/2). -/
theorem odd_raised_expansion :
    (48 : ℤ) • W true = (48 : ℤ) • V + (24 : ℤ) • V1 + (6 : ℤ) • V2 + V3 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Reversing the staggering replaces Q by -Q. -/
theorem even_raised_expansion :
    (48 : ℤ) • W false = (48 : ℤ) • V - (24 : ℤ) • V1 + (6 : ℤ) • V2 - V3 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- All 25 local amplitude relations hold in every virtual component. -/
theorem all_local_constraints (phase : Bool) : tests * W phase = 0 := by
  cases phase <;> ext i j <;> fin_cases i <;> fin_cases j <;> decide

/-- Holds for arbitrary exterior linear combinations of the virtual entries. -/
theorem local_constraints_fiber {k : Type*} [Fintype k] (phase : Bool)
    (exterior : Matrix (Fin 4) k ℤ) : tests * (W phase * exterior) = 0 := by
  rw [← Matrix.mul_assoc, all_local_constraints, Matrix.zero_mul]

/-- Columns: +++, +0+, ++0 - 0++. A scaled certificate of membership in the
    raised ground space. The opposite phase uses the negative coefficients. -/
theorem high_weight_expansion : (8 : ℤ) • high = V1 * highCoeff := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem high_weight_constraints : tests * high = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Zero tensors square to the identity. -/
theorem zero_pair : tensor zero * tensor zero = (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem zero_run (k : ℕ) (phase : Bool) :
    wordProduct phase (List.replicate (2*k) zero) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [show 2*(k+1) = (2*k+1)+1 by omega]
      simp only [List.replicate_succ, wordProduct, coherent, Bool.not_not, ih]
      rw [← Matrix.mul_assoc, zero_pair, one_mul]

/-- The odd-even pair is -2 Z in the integer gauge. -/
theorem plus_pair : coherent true plus * coherent false plus = !![-2, 0; 0, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

def representative (n k : ℕ) : List Letter :=
  List.replicate (2*n+1) plus ++ minus :: List.replicate (2*k) zero

def repValue (n : ℕ) : Mat := !![-2 * (-2 : ℤ)^n, 0; 0, 0]

theorem rep_base (k : ℕ) : wordProduct true (representative 0 k) = repValue 0 := by
  change coherent true plus * (tensor minus * wordProduct true (List.replicate (2*k) zero)) = repValue 0
  rw [zero_run k true, mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Adding two pluses preserves the staggering and multiplies the sole
    nonzero virtual entry by -2. -/
theorem rep_step (n : ℕ) :
    (coherent true plus * coherent false plus) * repValue n = repValue (n+1) := by
  rw [plus_pair]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [repValue, Matrix.mul_apply, Fin.sum_univ_two, pow_succ] <;> ring

/-- Exact product for every n,k, not just finite tested chain lengths. -/
theorem representative_product (n k : ℕ) :
    wordProduct true (representative n k) = repValue n := by
  induction n with
  | zero => exact rep_base k
  | succ n ih =>
      have hword : representative (n+1) k = plus :: plus :: representative n k := by
        unfold representative
        rw [show 2*(n+1)+1 = ((2*n+1)+1)+1 by omega]
        simp only [List.replicate_succ, List.cons_append]
      rw [hword]
      simp only [wordProduct, Bool.not_not, ih]
      rw [← Matrix.mul_assoc]
      exact rep_step n

theorem representative_trace (n k : ℕ) :
    Matrix.trace (wordProduct true (representative n k)) = -2 * (-2 : ℤ)^n := by
  rw [representative_product]
  simp [repValue, Matrix.trace, Matrix.diag, Fin.sum_univ_two]

theorem representative_trace_ne_zero (n k : ℕ) :
    Matrix.trace (wordProduct true (representative n k)) ≠ 0 := by
  rw [representative_trace]
  exact mul_ne_zero (by decide) (pow_ne_zero _ (by decide))

theorem representative_length (n k : ℕ) : (representative n k).length = 2*(n+k+1) := by
  simp [representative]
  omega

/-- Direct parametrization by half-length and tower index. -/
theorem tower_representative_ne_zero (m n : ℕ) (hn : n < m) :
    Matrix.trace (wordProduct true
      (List.replicate (2*n+1) plus ++ minus :: List.replicate (2*m-2*n-2) zero)) ≠ 0 := by
  have h : 2*m-2*n-2 = 2*(m-n-1) := by omega
  rw [h]
  exact representative_trace_ne_zero n (m-n-1)

#print axioms wordProduct_append
#print axioms all_ground_constraints
#print axioms independent_ground_constraints
#print axioms odd_raised_expansion
#print axioms even_raised_expansion
#print axioms all_local_constraints
#print axioms high_weight_expansion
#print axioms representative_trace_ne_zero
#print axioms tower_representative_ne_zero
end PC3072IntegerMPS
