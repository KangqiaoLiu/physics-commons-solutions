import PeriodicSeam

namespace PC3072WordReduction
open Letter
namespace PeriodicSeam

/-! PERIODIC_SOLUTION.md §§2.1–2.2. Independent of the official definitions.
The input CyclicCuts is exactly the interface used by PeriodicSeam.
-/

/-- The canonical representative used in the word-reduction proof. -/
def representative (f : ℕ → Word → ℂ) (p z j : ℕ) : ℂ :=
  f j (List.replicate p plus ++ minus :: List.replicate z zero)

private theorem odd_run (k : ℕ) :
    List.replicate (2*k+1) plus = pairs k ++ [plus] := by
  rw [pairs_plus_commute, pairs_replicate] <;> rfl

private theorem zeros_append_one (z : ℕ) :
    List.replicate z zero ++ [zero] = zero :: List.replicate z zero := by
  induction z with
  | zero => rfl
  | succ z ih => simp [List.replicate_succ, ih]

/-- §2.1, with p=2k+1 and z+1 zeros. Move the first zero left
    past the last plus and minus, and then across k plus pairs. -/
theorem odd_positive_step_aux {f : ℕ → Word → ℂ} (k z j : ℕ)
    (C : CyclicCuts (2*k+z+3) f) :
    f j (pairs k ++ [plus,minus,zero] ++ List.replicate z zero) =
      sgn k * f (j+1) (pairs k ++ [plus,minus,zero] ++ List.replicate z zero) := by
  let v : Word := [plus,minus] ++ List.replicate z zero
  have e1 : f j (pairs k ++ [plus,minus,zero] ++ List.replicate z zero) =
      f j (pairs k ++ [zero] ++ v) := by
    simpa [v, List.append_assoc] using
      ((C.oneMinus j).zpm (pairs k) (List.replicate z zero)).symm
  have e2 : f j (pairs k ++ [zero] ++ v) =
      sgn k * f j ([zero] ++ pairs k ++ v) := by
    simpa [List.append_assoc] using transport_left (C.zeros j) k [] v
  have e3 := C.rotate j [zero] (pairs k ++ v) (by simp [v] <;> omega)
  calc
    _ = f j (pairs k ++ [zero] ++ v) := e1
    _ = sgn k * f j ([zero] ++ pairs k ++ v) := e2
    _ = sgn k * f (j+1) (pairs k ++ [plus,minus,zero] ++ List.replicate z zero) := by
      rw [show [zero] ++ pairs k ++ v = [zero] ++ (pairs k ++ v) by simp [List.append_assoc], e3]
      -- Rotating the leading zero to the end restores the canonical word.
      -- The remaining zeros and the moved zero are identical.
      simp [v, List.append_assoc, zeros_append_one]

/-- Move a minus right past k pairs, until it meets a second minus.
    The entire original amplitude vanishes, for arbitrary outside context. -/
theorem minus_pairs_adjacent_vanish {g : Word → ℂ} (R : Rules g)
    (k : ℕ) (u v : Word) :
    g (u ++ [minus] ++ pairs k ++ [minus] ++ v) = 0 := by
  induction k generalizing u with
  | zero => simpa [pairs, List.append_assoc] using R.mm u v
  | succ k ih =>
    have e := R.mpp u (pairs k ++ [minus] ++ v)
    calc
      _ = g ((u ++ [plus,plus]) ++ [minus] ++ pairs k ++ [minus] ++ v) := by
        simpa [pairs, List.append_assoc] using e
      _ = 0 := ih (u ++ [plus,plus])

/-- Before crossing the pairs, the same minus can cross any zero run.
    No extra local constraints beyond Rules are required. -/
theorem minus_zeros_pairs_vanish {g : Word → ℂ} (R : Rules g)
    (z k : ℕ) (u v : Word) :
    g (u ++ [minus] ++ List.replicate z zero ++ pairs k ++ [minus] ++ v) = 0 := by
  induction z generalizing u with
  | zero => simpa using minus_pairs_adjacent_vanish R k u v
  | succ z ih =>
    have e := R.mz u (List.replicate z zero ++ pairs k ++ [minus] ++ v)
    calc
      _ = -g ((u ++ [zero]) ++ [minus] ++ List.replicate z zero ++ pairs k ++ [minus] ++ v) := by
        simpa [List.replicate_succ, List.append_assoc] using e
      _ = 0 := by rw [ih (u ++ [zero]), neg_zero]

/-- §2.2, with p=2k and z+2 zeros. The two-minus word is rotated
    to the second minus, so the remaining moves are ordinary linear
    word moves. This avoids a second seam-transport induction. -/
theorem even_at_least_two_aux {f : ℕ → Word → ℂ} (k z j : ℕ)
    (C : CyclicCuts (2*k+z+3) f) :
    f j (pairs k ++ [minus,zero,zero] ++ List.replicate z zero) = 0 := by
  let v : Word := List.replicate z zero
  let a : Word := pairs k ++ [minus,plus]
  let b : Word := [minus] ++ v
  have hr := C.rotate j a b (by simp [a,b,v] <;> omega)
  have hz : f (j+a.length) (b ++ a) = 0 := by
    simpa [a,b,v,List.append_assoc] using
      minus_zeros_pairs_vanish (C.rules (j+a.length)) z k [] [plus]
  have htwo : f j (a ++ b) = 0 := hr.trans hz
  have htwo' : f j (pairs k ++ [minus,plus,minus] ++ v) = 0 := by
    simpa [a,b,List.append_assoc] using htwo
  have e1 := (C.rules j).mpm (pairs k) v
  rw [htwo'] at e1
  have hm : f j (pairs k ++ [zero,minus,zero] ++ v) = 0 := by
    have h : 2 * f j (pairs k ++ [zero,minus,zero] ++ v) = 0 := e1.symm
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have e2 := (C.rules j).mz (pairs k) (zero :: v)
  calc
    _ = -f j (pairs k ++ [zero,minus,zero] ++ v) := by
      simpa [v,List.append_assoc] using e2
    _ = 0 := by rw [hm, neg_zero]

/-- §2.1 in the original canonical notation. No length parity assumption
    is necessary: hence this holds for every allowed even chain length. -/
theorem odd_plus_positive_zeros_step {N : ℕ} {f : ℕ → Word → ℂ}
    (C : CyclicCuts N f) (p z j : ℕ) (hp : p % 2 = 1) (hz : 0 < z)
    (hN : p+z+1 = N) :
    representative f p z j = sgn (p/2) * representative f p z (j+1) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = 2*k+1 := ⟨p/2, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, z = t+1 := ⟨z-1, by omega⟩
  have hlen : N = 2*k+t+3 := by omega
  have C' : CyclicCuts (2*k+t+3) f := hlen ▸ C
  have hk : (2*k+1)/2 = k := by omega
  rw [hk]
  unfold representative
  rw [odd_run k]
  simpa [List.replicate_succ, List.append_assoc] using
    odd_positive_step_aux k t j C'

/-- The exact cut dependence, not merely vanishing propagation. -/
theorem odd_plus_positive_zeros_determined {N : ℕ} {f : ℕ → Word → ℂ}
    (C : CyclicCuts N f) (p z : ℕ) (hp : p % 2 = 1) (hz : 0 < z)
    (hN : p+z+1 = N) (j : ℕ) :
    representative f p z j = (sgn (p/2))^j * representative f p z 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e := odd_plus_positive_zeros_step C p z j hp hz hN
    calc
      representative f p z (j+1) =
          sgn (p/2) * (sgn (p/2) * representative f p z (j+1)) := by
            rw [← mul_assoc, sgn_sq, one_mul]
      _ = sgn (p/2) * representative f p z j := by rw [← e]
      _ = (sgn (p/2))^(j+1) * representative f p z 0 := by
            rw [ih, pow_succ', mul_assoc]

/-- Form used by the injectivity argument in the periodic kernel proof. -/
theorem odd_plus_positive_zeros_vanish {N : ℕ} {f : ℕ → Word → ℂ}
    (C : CyclicCuts N f) (p z : ℕ) (hp : p % 2 = 1) (hz : 0 < z)
    (hN : p+z+1 = N) (h0 : representative f p z 0 = 0) (j : ℕ) :
    representative f p z j = 0 := by
  rw [odd_plus_positive_zeros_determined C p z hp hz hN j, h0, mul_zero]

/-- §2.2 in the original canonical notation. Includes p=0. -/
theorem even_plus_at_least_two_zeros_vanish {N : ℕ} {f : ℕ → Word → ℂ}
    (C : CyclicCuts N f) (p z j : ℕ) (hp : p % 2 = 0) (hz : 2 ≤ z)
    (hN : p+z+1 = N) : representative f p z j = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = 2*k := ⟨p/2, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, z = t+2 := ⟨z-2, by omega⟩
  have hlen : N = 2*k+t+3 := by omega
  have C' : CyclicCuts (2*k+t+3) f := hlen ▸ C
  unfold representative
  rw [← pairs_replicate k]
  simpa [List.replicate_succ, List.append_assoc] using
    even_at_least_two_aux k t j C'

#print axioms odd_plus_positive_zeros_step
#print axioms odd_plus_positive_zeros_determined
#print axioms odd_plus_positive_zeros_vanish
#print axioms even_plus_at_least_two_zeros_vanish

end PeriodicSeam
end PC3072WordReduction
