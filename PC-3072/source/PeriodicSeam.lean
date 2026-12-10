import WordReduction

namespace PC3072WordReduction
open Letter

/-! Periodic amplitude rewrites for PERIODIC_SOLUTION.md §§2.3–2.4.
The cut coordinate j describes the same labeled configuration, not a
translation symmetry.  This file is independent of Challenge.lean.
The abstract hypotheses are to be derived from actual cyclic amplitudes.
-/

namespace PeriodicSeam

/-- A run of k consecutive pairs of plus letters. -/
def pairs : ℕ → Word
  | 0 => []
  | k+1 => [plus, plus] ++ pairs k

@[simp] theorem pairs_length (k : ℕ) : (pairs k).length = 2*k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [pairs, ih] <;> omega

theorem pairs_succ_right (k : ℕ) :
    pairs (k+1) = pairs k ++ [plus,plus] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change [plus,plus] ++ pairs (k+1) = ([plus,plus] ++ pairs k) ++ [plus,plus]
    rw [ih, List.append_assoc]

theorem pairs_plus_commute (k : ℕ) :
    pairs k ++ [plus] = [plus] ++ pairs k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ([plus,plus] ++ pairs k) ++ [plus] = [plus] ++ ([plus,plus] ++ pairs k)
    simp only [List.append_assoc, ih]
    rfl

theorem pairs_succ_middle (k : ℕ) :
    pairs (k+1) = [plus] ++ pairs k ++ [plus] := by
  simp only [List.append_assoc, pairs_plus_commute]
  rfl

theorem pairs_replicate (k : ℕ) : pairs k = List.replicate (2*k) plus := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega]
    simp [pairs, ih, List.replicate_succ]

def sgn (k : ℕ) : ℂ := (-1 : ℂ)^k

theorem sgn_succ (k : ℕ) : sgn (k+1) = -sgn k := by
  simp [sgn, pow_succ]

theorem sgn_sq (k : ℕ) : sgn k * sgn k = 1 := by
  unfold sgn
  rw [← mul_pow]
  norm_num

theorem sgn_odd (k : ℕ) (h : k % 2 = 1) : sgn k = -1 := by
  have hk : k = 2*(k/2)+1 := by omega
  unfold sgn
  rw [hk, pow_add, pow_mul]
  norm_num

/-- Moving a zero right past k plus pairs contributes exactly (-1)^k. -/
theorem transport_right {g : Word → ℂ} (Z : ZeroRules g) (k : ℕ) (u v : Word) :
    g (u ++ [zero] ++ pairs k ++ v) = sgn k * g (u ++ pairs k ++ [zero] ++ v) := by
  induction k generalizing u with
  | zero => simp [pairs, sgn]
  | succ k ih =>
    calc
      g (u ++ [zero] ++ pairs (k+1) ++ v)
          = g (u ++ [zero,plus,plus] ++ (pairs k ++ v)) := by
              simp [pairs, List.append_assoc]
      _ = -g ((u ++ [plus,plus]) ++ [zero] ++ pairs k ++ v) := by
              simpa [List.append_assoc] using Z.zpp u (pairs k ++ v)
      _ = -(sgn k * g ((u ++ [plus,plus]) ++ pairs k ++ [zero] ++ v)) := by
              rw [ih (u ++ [plus,plus])]
      _ = sgn (k+1) * g (u ++ pairs (k+1) ++ [zero] ++ v) := by
              simp [sgn_succ, pairs, List.append_assoc]

theorem transport_left {g : Word → ℂ} (Z : ZeroRules g) (k : ℕ) (u v : Word) :
    g (u ++ pairs k ++ [zero] ++ v) = sgn k * g (u ++ [zero] ++ pairs k ++ v) := by
  rw [transport_right Z k u v, ← mul_assoc, sgn_sq, one_mul]

/-- Cut compatibility of cyclic amplitudes.  The local rules can be
    stated on all words by extending length-N amplitudes by zero. -/
structure CyclicCuts (N : ℕ) (f : ℕ → Word → ℂ) : Prop where
  rotate (j : ℕ) (a b : Word) (h : (a ++ b).length = N) :
    f j (a ++ b) = f (j + a.length) (b ++ a)
  rules (j : ℕ) : Rules (f j)
  zeros (j : ℕ) : ZeroRules (f j)
  oneMinus (j : ℕ) : OneMinusRules (f j)
  pzz (j : ℕ) (u v : Word) :
    f j (u ++ [plus,zero,zero] ++ v) = f j (u ++ [zero,zero,plus] ++ v)

/-- A rewrite performed in a common rotated cut is a rewrite at the
    original cut.  Equal prefix lengths ensure the cut is identical. -/
theorem seam {N : ℕ} {f : ℕ → Word → ℂ} (C : CyclicCuts N f)
    (j : ℕ) (a b a' b' : Word) (c : ℂ)
    (h : (a ++ b).length = N) (h' : (a' ++ b').length = N)
    (ha : a.length = a'.length)
    (e : f (j+a.length) (b ++ a) = c * f (j+a.length) (b' ++ a')) :
    f j (a ++ b) = c * f j (a' ++ b') := by
  rw [C.rotate j a b h, C.rotate j a' b' h', ← ha]
  exact e

/-- First two seam moves in §2.3, with the initial zero at the cut.
    Total length is 2k+4, k ≥ 0. -/
theorem single_zero_seam_start {f : ℕ → Word → ℂ} (k j : ℕ)
    (C : CyclicCuts (2*k+4) f) :
    f j ([zero,plus] ++ pairs k ++ [plus,minus]) =
      -f j ([plus,zero] ++ pairs k ++ [plus,minus]) := by
  have h := seam C j ([zero,plus] ++ pairs k ++ [plus]) [minus]
    ([plus,zero] ++ pairs k ++ [plus]) [minus] (-1)
    (by simp <;> omega) (by simp <;> omega) (by simp)
  have e (i : ℕ) :
      f i ([minus,zero,plus] ++ pairs k ++ [plus]) =
        (-1 : ℂ) * f i ([minus,plus,zero] ++ pairs k ++ [plus]) := by
    have e1 := (C.rules i).mz [] ([plus] ++ pairs k ++ [plus])
    have e2 := (C.rules i).mpz [] (pairs k ++ [plus])
    calc
      f i ([minus,zero,plus] ++ pairs k ++ [plus])
          = -f i ([zero,minus,plus] ++ pairs k ++ [plus]) := by
            simpa [List.append_assoc] using e1
      _ = (-1 : ℂ) * f i ([minus,plus,zero] ++ pairs k ++ [plus]) := by
            rw [show f i ([zero,minus,plus] ++ pairs k ++ [plus]) =
                 f i ([minus,plus,zero] ++ pairs k ++ [plus]) by
                   simpa [List.append_assoc] using e2.symm]
            simp
  have h' := h (by simpa [List.append_assoc] using e (j + ([zero,plus] ++ pairs k ++ [plus]).length))
  simpa [List.append_assoc] using h'

/-- §2.3: two paths have opposite signs. The length is any even L≥4,
    parametrized as L=2k+4. First take the cut at the single zero. -/
theorem single_minus_single_zero_at_zero {f : ℕ → Word → ℂ} (k j : ℕ)
    (C : CyclicCuts (2*k+4) f) :
    f j ([zero] ++ pairs (k+1) ++ [minus]) = 0 := by
  have hI : f j ([zero] ++ pairs (k+1) ++ [minus]) =
      -sgn k * f j (pairs (k+1) ++ [zero,minus]) := by
    simpa [sgn_succ, List.append_assoc] using
      transport_right (C.zeros j) (k+1) [] [minus]
  have hII : f j ([zero] ++ pairs (k+1) ++ [minus]) =
      sgn k * f j (pairs (k+1) ++ [zero,minus]) := by
    calc
      f j ([zero] ++ pairs (k+1) ++ [minus]) =
          f j ([zero,plus] ++ pairs k ++ [plus,minus]) := by
            rw [pairs_succ_middle] <;> simp [List.append_assoc]
      _ = -f j ([plus,zero] ++ pairs k ++ [plus,minus]) := single_zero_seam_start k j C
      _ = -(sgn k * f j ([plus] ++ pairs k ++ [zero,plus,minus])) := by
            have e := transport_right (C.zeros j) k [plus] [plus,minus]
            rw [show f j ([plus,zero] ++ pairs k ++ [plus,minus]) =
                sgn k * f j ([plus] ++ pairs k ++ [zero,plus,minus]) by
                  simpa [List.append_assoc] using e]
      _ = -(sgn k * f j ([plus] ++ pairs k ++ [plus,minus,zero])) := by
            have e := (C.oneMinus j).zpm ([plus] ++ pairs k) []
            simp only [List.append_nil] at e
            rw [e]
      _ = sgn k * f j (pairs (k+1) ++ [zero,minus]) := by
            have e := (C.rules j).mz ([plus] ++ pairs k ++ [plus]) []
            have e' : f j ([plus] ++ pairs k ++ [plus,minus,zero]) =
                 -f j (pairs (k+1) ++ [zero,minus]) := by
              rw [pairs_succ_middle]
              simpa [List.append_assoc] using e
            rw [e'] <;> ring
  have h : 2 * f j ([zero] ++ pairs (k+1) ++ [minus]) = 0 := by
    linear_combination hI + hII
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

/-- §2.3 in the canonical cut +^(2k+2) - 0. -/
theorem even_plus_one_zero_vanish {f : ℕ → Word → ℂ} (k j : ℕ)
    (C : CyclicCuts (2*k+4) f) :
    f j (pairs (k+1) ++ [minus,zero]) = 0 := by
  have e := C.rotate j (pairs (k+1) ++ [minus]) [zero] (by simp <;> omega)
  rw [show pairs (k+1) ++ [minus,zero] = (pairs (k+1) ++ [minus]) ++ [zero] by simp [List.append_assoc], e]
  simpa [List.append_assoc] using single_minus_single_zero_at_zero k
    (j + (pairs (k+1) ++ [minus]).length) C

/-- Last seam move of the adjacent-zero cycle in §2.4. -/
theorem adjacent_zero_seam {f : ℕ → Word → ℂ} (k j : ℕ)
    (C : CyclicCuts (2*k+4) f) :
    f j ([zero] ++ pairs (k+1) ++ [zero]) =
      f j (pairs (k+1) ++ [zero,zero]) := by
  have e := seam C j ([zero,plus] ++ pairs k) [plus,zero]
    ([plus,plus] ++ pairs k) [zero,zero] 1
    (by simp <;> omega) (by simp <;> omega) (by simp)
    (by simpa [List.append_assoc] using C.pzz (j+([zero,plus] ++ pairs k).length) [] ([plus] ++ pairs k))
  calc
    f j ([zero] ++ pairs (k+1) ++ [zero]) =
        f j (([zero,plus] ++ pairs k) ++ [plus,zero]) := by
          rw [pairs_succ_middle] <;> simp [List.append_assoc]
    _ = f j (pairs (k+1) ++ [zero,zero]) := by simpa [pairs, List.append_assoc] using e

/-- §2.4, L ≡ 0 (mod 4). The adjacent-zero configuration vanishes.
    k+1 counts the pairs, hence must be odd. -/
theorem adjacent_zero_vanish {f : ℕ → Word → ℂ} (k j : ℕ)
    (C : CyclicCuts (2*k+4) f) (hk : (k+1)%2 = 1) :
    f j (pairs (k+1) ++ [zero,zero]) = 0 := by
  have e : f j (pairs (k+1) ++ [zero,zero]) =
      sgn (k+1) * f j ([zero] ++ pairs (k+1) ++ [zero]) := by
    simpa [List.append_assoc] using transport_left (C.zeros j) (k+1) [] [zero]
  rw [adjacent_zero_seam k j C, sgn_odd (k+1) hk, neg_one_mul] at e
  have h : 2 * f j (pairs (k+1) ++ [zero,zero]) = 0 := by linear_combination e
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

/-- The two final moves of the gapped-zero cycle in §2.4. -/
theorem gapped_zero_seam {f : ℕ → Word → ℂ} (k j : ℕ)
    (C : CyclicCuts (2*k+6) f) :
    f j ([plus,zero] ++ pairs (k+1) ++ [plus,zero]) =
      f j ([plus] ++ pairs (k+1) ++ [zero,plus,zero]) := by
  have e1 : f j ([plus,zero] ++ pairs k ++ [plus,plus,plus,zero]) =
      -f j ([plus,zero] ++ pairs k ++ [plus,zero,plus,plus]) := by
    have e := (C.zeros j).zpp ([plus,zero] ++ pairs k ++ [plus]) []
    simp only [List.append_nil] at e
    have e' : f j ([plus,zero] ++ pairs k ++ [plus,zero,plus,plus]) =
      -f j ([plus,zero] ++ pairs k ++ [plus,plus,plus,zero]) := by
        simpa [List.append_assoc] using e
    rw [e'] <;> simp
  have e2 := seam C j ([plus,zero] ++ pairs k ++ [plus,zero,plus]) [plus]
    ([plus,plus] ++ pairs k ++ [plus,zero,plus]) [zero] (-1)
    (by simp <;> omega) (by simp <;> omega) (by simp)
    (by
      have e := (C.zeros (j+([plus,zero] ++ pairs k ++ [plus,zero,plus]).length)).zpp [] (pairs k ++ [plus,zero,plus])
      have e' : f (j+([plus,zero] ++ pairs k ++ [plus,zero,plus]).length)
          ([zero,plus,plus] ++ pairs k ++ [plus,zero,plus]) =
          -f (j+([plus,zero] ++ pairs k ++ [plus,zero,plus]).length)
          ([plus,plus,zero] ++ pairs k ++ [plus,zero,plus]) := by
            simpa [List.append_assoc] using e
      have e'' : f (j+([plus,zero] ++ pairs k ++ [plus,zero,plus]).length)
          ([plus,plus,zero] ++ pairs k ++ [plus,zero,plus]) =
          (-1 : ℂ) * f (j+([plus,zero] ++ pairs k ++ [plus,zero,plus]).length)
          ([zero,plus,plus] ++ pairs k ++ [plus,zero,plus]) := by
            rw [e'] <;> simp
      simpa [List.append_assoc] using e'')
  calc
    f j ([plus,zero] ++ pairs (k+1) ++ [plus,zero]) =
        f j ([plus,zero] ++ pairs k ++ [plus,plus,plus,zero]) := by
          rw [pairs_succ_right] <;> simp [List.append_assoc]
    _ = -f j ([plus,zero] ++ pairs k ++ [plus,zero,plus,plus]) := e1
    _ = f j ([plus] ++ pairs (k+1) ++ [zero,plus,zero]) := by
          rw [pairs_succ_middle]
          have e' : f j ([plus,zero] ++ pairs k ++ [plus,zero,plus,plus]) =
              -f j ([plus,plus] ++ pairs k ++ [plus,zero,plus,zero]) := by
                simpa [List.append_assoc] using e2
          rw [e'] <;> simp [List.append_assoc]

/-- §2.4, L ≡ 2 (mod 4), L≥6. The gapped-zero configuration vanishes. -/
theorem gapped_zero_vanish {f : ℕ → Word → ℂ} (k j : ℕ)
    (C : CyclicCuts (2*k+6) f) (hk : (k+1)%2 = 1) :
    f j ([plus] ++ pairs (k+1) ++ [zero,plus,zero]) = 0 := by
  have e : f j ([plus] ++ pairs (k+1) ++ [zero,plus,zero]) =
      sgn (k+1) * f j ([plus,zero] ++ pairs (k+1) ++ [plus,zero]) := by
    simpa [List.append_assoc] using transport_left (C.zeros j) (k+1) [plus] [plus,zero]
  rw [gapped_zero_seam k j C, sgn_odd (k+1) hk, neg_one_mul] at e
  have h : 2 * f j ([plus] ++ pairs (k+1) ++ [zero,plus,zero]) = 0 := by linear_combination e
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

/-- The top single-minus representative at cut j has weight L-2. -/
def top (f : ℕ → Word → ℂ) (k j : ℕ) : ℂ :=
  f j ([plus] ++ pairs k ++ [minus])

/-- Rotate one plus away from the front of the canonical representative. -/
theorem top_rotate_one {f : ℕ → Word → ℂ} (k j : ℕ)
    (C : CyclicCuts (2*k+2) f) :
    top f k j = f (j+1) (pairs k ++ [minus,plus]) := by
  unfold top
  simpa [List.append_assoc] using C.rotate j [plus] (pairs k ++ [minus]) (by simp <;> omega)

/-- The two-step shift is independent of the chain-length congruence. -/
theorem top_shift_two {f : ℕ → Word → ℂ} (k j : ℕ)
    (C : CyclicCuts (2*k+4) f) :
    top f (k+1) j = top f (k+1) (j+2) := by
  have e := C.rotate j [plus,plus] ([plus] ++ pairs k ++ [minus]) (by simp <;> omega)
  calc
    top f (k+1) j = f (j+2) ([plus] ++ pairs k ++ [minus,plus,plus]) := by
      simpa [top, pairs, List.append_assoc] using e
    _ = top f (k+1) (j+2) := by
      unfold top
      rw [pairs_succ_right]
      simpa [List.append_assoc] using (C.rules (j+2)).mpp ([plus] ++ pairs k) []

/-- L ≡ 0 (mod 4): the two opposite-parity representatives sum to zero. -/
theorem top_next_neg {f : ℕ → Word → ℂ} (k j : ℕ)
    (C : CyclicCuts (2*k+4) f) (hk : (k+1)%2 = 1) :
    top f (k+1) (j+1) = -top f (k+1) j := by
  have C' : CyclicCuts (2*(k+1)+2) f := by
    simpa only [show 2*(k+1)+2 = 2*k+4 by omega] using C
  have e := (C.zeros (j+1)).zz (pairs (k+1)) []
  have z := adjacent_zero_vanish k (j+1) C hk
  have rot := top_rotate_one (k+1) j C'
  have h : f (j+1) (pairs (k+1) ++ [plus,minus]) + top f (k+1) j = 0 := by
    simp only [List.append_nil, z, mul_zero, add_zero] at e
    rw [rot]
    exact e
  have h' : top f (k+1) (j+1) + top f (k+1) j = 0 := by
    have hc : [plus] ++ pairs (k+1) ++ [minus] = pairs (k+1) ++ [plus,minus] := by
      rw [← pairs_plus_commute] <;> simp [List.append_assoc]
    simpa only [top, hc] using h
  linear_combination h'

/-- L ≡ 2 (mod 4): the two opposite-parity representatives are equal. -/
theorem top_next_pos {f : ℕ → Word → ℂ} (k j : ℕ)
    (C : CyclicCuts (2*k+6) f) (hk : (k+1)%2 = 1) :
    top f (k+2) (j+1) = top f (k+2) j := by
  have C' : CyclicCuts (2*(k+2)+2) f := by
    simpa only [show 2*(k+2)+2 = 2*k+6 by omega] using C
  have e := (C.zeros (j+1)).zpz ([plus] ++ pairs (k+1)) []
  have z := gapped_zero_vanish k (j+1) C hk
  have rot := top_rotate_one (k+2) j C'
  have a : f (j+1) (([plus] ++ pairs (k+1)) ++ [plus,plus,minus]) =
      top f (k+2) (j+1) := by
    unfold top
    rw [pairs_succ_right (k+1)]
    simp [List.append_assoc]
  have b : f (j+1) (([plus] ++ pairs (k+1)) ++ [plus,minus,plus]) = top f (k+2) j := by
    rw [rot, pairs_succ_middle (k+1)]
    simp [List.append_assoc]
  simp only [List.append_nil, z, mul_zero, zero_add, a, b] at e
  exact sub_eq_zero.mp e

/-- One top representative is sufficient in either length congruence.
    The length L=2*k+4 ranges over all even L≥4. -/
theorem top_determined {f : ℕ → Word → ℂ} (k : ℕ)
    (C : CyclicCuts (2*k+4) f) (h : top f (k+1) 0 = 0) (j : ℕ) :
    top f (k+1) j = 0 := by
  induction j with
  | zero => exact h
  | succ j ih =>
    by_cases hk : (k+1)%2 = 1
    · rw [top_next_neg k j C hk, ih, neg_zero]
    · obtain _ | t := k
      · omega
      · have ht : (t+1)%2 = 1 := by omega
        have C' : CyclicCuts (2*t+6) f := by
          simpa only [show 2*(t+1)+4 = 2*t+6 by omega] using C
        rw [top_next_pos t j C' ht, ih]

#print axioms even_plus_one_zero_vanish
#print axioms adjacent_zero_vanish
#print axioms gapped_zero_vanish
#print axioms top_shift_two
#print axioms top_next_neg
#print axioms top_next_pos
#print axioms top_determined

end PeriodicSeam
end PC3072WordReduction
