import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases

/-! Exact integer transfer calculation for the separated defects of PC-3072.
The normalization common to all words with the same defect count is omitted. -/
namespace PC3072Transfer

abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ

/-- Signed monomial matrix: (-1)^s Z^p X^q. -/
def M (s p q : Bool) : Mat :=
  (if s then (-1 : ℤ) else 1) •
    if q then (if p then !![0, 1; -1, 0] else !![0, 1; 1, 0])
    else (if p then !![1, 0; 0, -1] else !![1, 0; 0, 1])

theorem mul_m (s p q t u v : Bool) :
    M s p q * M t u v =
      M (xor (xor s t) (q && u)) (xor p u) (xor q v) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    cases s <;> cases p <;> cases q <;> cases t <;> cases u <;> cases v <;> decide

theorem one_m : M false false false = (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem trace_m (s p q : Bool) :
    Matrix.trace (M s p q) = if p || q then 0 else if s then -2 else 2 := by
  cases s <;> cases p <;> cases q <;> decide

/-- Four phases of the defect insertion, in the order of positions 1 through 4. -/
def D (j : ℕ) : Mat :=
  M (decide (j % 4 ≤ 1)) (j % 2 == 1) true

/-- Physical phases as printed in the proof. -/
theorem phase_table :
    D 1 = !![0, -1; 1, 0] ∧ D 2 = !![0, 1; 1, 0] ∧
    D 3 = !![0, 1; -1, 0] ∧ D 4 = !![0, -1; -1, 0] := by decide

theorem sign_toggle (s p q : Bool) : M (!s) p q = - M s p q := by
  ext i j
  fin_cases i <;> fin_cases j <;> cases s <;> cases p <;> cases q <;> decide

theorem shift_two (j : ℕ) : D (j+2) = - D j := by
  unfold D
  have hp : (j+2) % 2 = j % 2 := by omega
  rw [hp, ← sign_toggle]
  have hs : decide ((j + 2) % 4 ≤ 1) = !decide (j % 4 ≤ 1) := by
    by_cases h : j % 4 ≤ 1 <;> simp [h] <;> omega
  rw [hs]

def parity (js : List ℕ) : Bool := js.foldr (fun j p => xor (j % 2 == 1) p) false

def countParity (js : List ℕ) : Bool := js.foldr (fun _ p => xor true p) false

theorem product_shape (js : List ℕ) :
    ∃ s, (js.map D).prod = M s (parity js) (countParity js) := by
  induction js with
  | nil => exact ⟨false, one_m.symm⟩
  | cons j js ih =>
    obtain ⟨s, hs⟩ := ih
    simp only [List.map_cons, List.prod_cons, hs, parity, countParity, List.foldr_cons, D, mul_m]
    exact ⟨_, rfl⟩

/-- The seam matrix can be either I or -Z; its overall sign is irrelevant to
the nonvanishing condition. -/
theorem defect_trace_nonzero (js : List ℕ) (seam : Bool) :
    Matrix.trace ((js.map D).prod * M seam seam false) ≠ 0 ↔
      parity js = seam ∧ countParity js = false := by
  obtain ⟨s, hs⟩ := product_shape js
  rw [hs, mul_m, trace_m]
  cases s <;> cases seam <;> cases parity js <;> cases countParity js <;> decide

/-- Moving one insertion two sites, without moving it past another,
changes the sign of the trace for every fixed surrounding product. -/
theorem replacement_two (left right : Mat) (j : ℕ) :
    Matrix.trace (left * D (j+2) * right) =
      - Matrix.trace (left * D j * right) := by
  rw [shift_two, Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg]

theorem parity_cons (j : ℕ) (xs : List ℕ) :
    parity (j :: xs) = xor (j % 2 == 1) (parity xs) := rfl

theorem parity_replacement_one (left right : List ℕ) (j : ℕ) :
    parity (left ++ (j+1) :: right) = !parity (left ++ j :: right) := by
  induction left with
  | nil =>
    simp only [List.nil_append, parity_cons]
    have hh : ((j + 1) % 2 == 1) = !(j % 2 == 1) := by
      by_cases h : j % 2 = 1
      · have hk : (j+1) % 2 = 0 := by omega
        simp [h, hk]
      · have hk : (j+1) % 2 = 1 := by omega
        simp [h, hk]
    rw [hh]
    cases (j % 2 == 1) <;> cases parity right <;> decide
  | cons x xs ih =>
    simp only [List.cons_append, parity_cons, ih]
    cases (x % 2 == 1) <;> cases parity (xs ++ j :: right) <;> decide

/-- An adjacent move flips the parity that controls nonvanishing. -/
theorem replacement_one_vanishes (left right : List ℕ) (j : ℕ) (seam : Bool)
    (h : Matrix.trace (((left ++ j :: right).map D).prod * M seam seam false) ≠ 0) :
    Matrix.trace (((left ++ (j+1) :: right).map D).prod * M seam seam false) = 0 := by
  have hpar := ((defect_trace_nonzero _ seam).mp h).1
  by_contra hn
  have hpar' := ((defect_trace_nonzero _ seam).mp hn).1
  rw [parity_replacement_one, hpar] at hpar'
  cases seam <;> contradiction

/-- Normalized plus transfer, and prefix after j plus sites. -/
def B (j : ℕ) : Mat := M false (j % 2 == 0) true

def plusPrefix (j : ℕ) : Mat :=
  M (decide (2 ≤ j % 4)) (decide (2 ≤ j % 4)) (j % 2 == 1)

def letter (j : ℕ) (defect : Bool) : Mat :=
  if defect then M true true false else B j

def insertion (j : ℕ) (defect : Bool) : Mat :=
  if defect then D j else 1

theorem prefix_zero : plusPrefix 0 = 1 := one_m

theorem step (j : ℕ) (b : Bool) :
    plusPrefix j * letter (j+1) b = insertion (j+1) b * plusPrefix (j+1) := by
  have h₂ : j % 2 = (j % 4) % 2 := by omega
  have k₂ : (j+1) % 2 = ((j % 4) + 1) % 2 := by omega
  have k₄ : (j+1) % 4 = ((j % 4) + 1) % 4 := by omega
  have cases₄ : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
  cases b <;> simp only [letter, insertion, Bool.false_eq_true, ite_false, ite_true,
    B, D, plusPrefix, one_mul, mul_m, h₂, k₂, k₄] <;>
    rcases cases₄ with h | h | h | h <;> rw [h] <;> rfl

def transferWord (j : ℕ) : List Bool → Mat
  | [] => 1
  | b :: bs => letter (j+1) b * transferWord (j+1) bs

def insertionWord (j : ℕ) : List Bool → Mat
  | [] => 1
  | b :: bs => insertion (j+1) b * insertionWord (j+1) bs

theorem transfer_word (bs : List Bool) (j : ℕ) :
    plusPrefix j * transferWord j bs =
      insertionWord j bs * plusPrefix (j + bs.length) := by
  induction bs generalizing j with
  | nil => simp [transferWord, insertionWord]
  | cons b bs ih =>
    have he : j + (b :: bs).length = j + 1 + bs.length := by simp; omega
    rw [transferWord, insertionWord, he, ← mul_assoc, step, mul_assoc, ih, mul_assoc]

theorem seam (L : ℕ) (h : L % 2 = 0) :
    plusPrefix L = M (decide (L % 4 = 2)) (decide (L % 4 = 2)) false := by
  have hs : (2 ≤ L % 4) ↔ L % 4 = 2 := by omega
  simp [plusPrefix, h, hs]

def positions (j : ℕ) : List Bool → List ℕ
  | [] => []
  | b :: bs => if b then (j+1) :: positions (j+1) bs else positions (j+1) bs

theorem insertion_word_positions (bs : List Bool) (j : ℕ) :
    insertionWord j bs = ((positions j bs).map D).prod := by
  induction bs generalizing j with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [insertion, insertionWord, positions, ih]

/-- Certified nonvanishing test for every normalized periodic plus/zero word
of even length; no size cutoff or random testing enters this lemma. -/
theorem even_word_trace_nonzero (bs : List Bool) (h : bs.length % 2 = 0) :
    Matrix.trace (transferWord 0 bs) ≠ 0 ↔
      parity (positions 0 bs) = decide (bs.length % 4 = 2) ∧
      countParity (positions 0 bs) = false := by
  have hw := transfer_word bs 0
  rw [prefix_zero, one_mul, Nat.zero_add, seam _ h, insertion_word_positions] at hw
  rw [hw, defect_trace_nonzero]

#print axioms phase_table
#print axioms shift_two
#print axioms defect_trace_nonzero
#print axioms replacement_two
#print axioms replacement_one_vanishes
#print axioms transfer_word
#print axioms seam
#print axioms even_word_trace_nonzero

end PC3072Transfer
