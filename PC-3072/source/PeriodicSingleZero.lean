import PeriodicRepresentatives

namespace PC3072WordReduction.PeriodicSeam
open Letter

def singleZero (f : ℕ → Word → ℂ) (n j : ℕ) : ℂ :=
  f j (zero :: List.replicate (n-1) plus)

theorem singleZero_step {n : ℕ} {f : ℕ → Word → ℂ} (C : CyclicCuts n f) (hn : 3 ≤ n)
    (j : ℕ) : singleZero f n j = -singleZero f n (j+2) := by
  let a : Word := [plus,plus]
  let b : Word := zero :: List.replicate (n-3) plus
  have h : (a ++ b).length = n := by simp [a,b]; omega
  have e := (C.zeros j).zpp [] (List.replicate (n-3) plus)
  have hr := C.rotate j a b h
  have hrep : List.replicate (n-1) plus =
      plus :: plus :: List.replicate (n-3) plus := by
    rw [show n - 1 = (n - 3) + 1 + 1 by omega]
    rfl
  unfold singleZero
  rw [hrep]
  calc
    f j (zero :: plus :: plus :: List.replicate (n-3) plus) =
      -f j (a ++ b) := by simpa [a,b] using e
    _ = -f (j+2) (zero :: plus :: plus :: List.replicate (n-3) plus) := by
      rw [hr]
      have htail : List.replicate (n-3) plus ++ [plus,plus] =
          plus :: plus :: List.replicate (n-3) plus := by
        change List.replicate (n-3) plus ++ List.replicate 2 plus = _
        rw [← List.replicate_add]
        rfl
      simp [a,b,htail]

theorem singleZero_iter {n : ℕ} {f : ℕ → Word → ℂ} (C : CyclicCuts n f) (hn : 3 ≤ n)
    (j k : ℕ) :
    singleZero f n (j+2*k) = (-1 : ℂ)^k * singleZero f n j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show j+2*(k+1) = (j+2*k)+2 by omega]
    have e := singleZero_step C hn (j + 2*k)
    rw [ih] at e
    rw [pow_succ]
    linear_combination e

theorem singleZero_vanish_even_half_odd {n : ℕ} {f : ℕ → Word → ℂ}
    (C : CyclicCuts n f) (hn : 3 ≤ n) {k : ℕ} (hlen : n = 2*k) (hk : k%2 = 1)
    (hper : ∀ j, singleZero f n (j+n) = singleZero f n j) (j : ℕ) :
    singleZero f n j = 0 := by
  have e := singleZero_iter C hn j k
  change singleZero f n (j+2*k) = sgn k * singleZero f n j at e
  rw [← hlen, hper, sgn_odd _ hk] at e
  linear_combination e / 2

theorem singleZero_determined_by_parities {n : ℕ} {f : ℕ → Word → ℂ}
    (C : CyclicCuts n f) (hn : 3 ≤ n)
    (h0 : singleZero f n 0 = 0) (h1 : singleZero f n 1 = 0) (j : ℕ) :
    singleZero f n j = 0 := by
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · rw [show j = 0 + 2*(j/2) by omega, singleZero_iter C hn, h0, mul_zero]
  · rw [show j = 1 + 2*(j/2) by omega, singleZero_iter C hn, h1, mul_zero]

#print axioms singleZero_step
#print axioms singleZero_vanish_even_half_odd
#print axioms singleZero_determined_by_parities
end PC3072WordReduction.PeriodicSeam
