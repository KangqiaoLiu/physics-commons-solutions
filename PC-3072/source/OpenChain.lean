import WordReduction

/-! PC-3072, PROOF.md §2. The word arguments below use exactly the
existing WordReduction conventions. For a physical chain of length N, extend
its amplitudes by zero on words of any other length. The boundary span and
bulk rewrite assumptions are the interfaces to the official projectors.
The proof has no right-boundary, parity, or translation-invariance assumption.
This source has not yet been compiled in the collaboration thread. -/
namespace PC3072WordReduction
open Letter
namespace OpenChain

/-- The three literal left-end allowed vectors, in the normalized physical
spin basis. Nonzero overall normalization of each column is immaterial. -/
def leftA : Letter → Letter → ℂ
  | plus, zero => 1
  | zero, plus => -1
  | _, _ => 0

def leftB : Letter → Letter → ℂ
  | plus, minus => 1
  | zero, zero => -1
  | _, _ => 0

def leftC : Letter → Letter → ℂ
  | plus, plus => 1
  | _, _ => 0

/-- Necessary left-boundary equations, for each fixed unchanged suffix. -/
structure LeftBoundary (f : Word → ℂ) : Prop where
  minusFirst (a : Letter) (v : Word) : f (minus :: a :: v) = 0
  zeroMinus (v : Word) : f (zero :: minus :: v) = 0
  plusMinus (v : Word) : f (plus :: minus :: v) = - f (zero :: zero :: v)

/-- Derive the left equations directly from the literal allowed span.
For an out-of-length word the three scalars can all be taken to be zero. -/
theorem leftBoundary_of_span {f : Word → ℂ}
    (span : ∀ v : Word, ∃ a b c : ℂ, ∀ x y : Letter,
      f (x :: y :: v) = a * leftA x y + b * leftB x y + c * leftC x y) :
    LeftBoundary f := by
  constructor
  · intro x v
    obtain ⟨a,b,c,h⟩ := span v
    cases x <;> simp [h, leftA, leftB, leftC]
  · intro v
    obtain ⟨a,b,c,h⟩ := span v
    simp [h, leftA, leftB, leftC]
  · intro v
    obtain ⟨a,b,c,h⟩ := span v
    simp [h, leftA, leftB, leftC]

/-- Fixed-length version for the official amplitude function extended by zero.
Only physical suffixes of length N-2 need to satisfy the boundary span. -/
theorem leftBoundary_of_fixed_span {f : Word → ℂ} (N : ℕ)
    (outside : ∀ w : Word, w.length ≠ N → f w = 0)
    (span : ∀ v : Word, v.length + 2 = N →
      ∃ a b c : ℂ, ∀ x y : Letter,
        f (x :: y :: v) = a * leftA x y + b * leftB x y + c * leftC x y) :
    LeftBoundary f := by
  apply leftBoundary_of_span
  intro v
  by_cases h : v.length + 2 = N
  · exact span v h
  · refine ⟨0,0,0,?_⟩
    intro x y
    have hn : (x :: y :: v).length ≠ N := by simpa [Nat.add_assoc] using h
    simp [outside _ hn]

/-- In the normalized spin basis the *bulk* coefficient is 2, whereas
the left-end allowed vector has relative coefficient -1. -/
theorem left_m0_cancel (x y z : ℂ) (hleft : x = -z)
    (hforbid : y = 0) (hbulk : x + y + 2*z = 0) : x = 0 ∧ z = 0 := by
  have hz : z = 0 := by linear_combination hbulk - hleft - hforbid
  exact ⟨by rw [hleft, hz, neg_zero], hz⟩

/-- Both +- and 00 at the left end vanish, by the bulk two-site equation
embedded in the first triple. It is essential that its coefficient is 2. -/
theorem left_pm_zz {f : Word → ℂ} (B : LeftBoundary f)
    (Z : ZeroRules f) (v : Word) :
    f (plus :: minus :: v) = 0 ∧ f (zero :: zero :: v) = 0 := by
  apply left_m0_cancel _ _ _ (B.plusMinus v) (B.minusFirst plus v)
  simpa using Z.zz [] v

/-- Every minus at either of the first two physical positions is killed. -/
theorem left_second_minus {f : Word → ℂ} (B : LeftBoundary f)
    (Z : ZeroRules f) (a : Letter) (v : Word) : f (a :: minus :: v) = 0 := by
  cases a with
  | plus => exact (left_pm_zz B Z v).1
  | zero => exact B.zeroMinus v
  | minus => exact B.minusFirst minus v

/-- Induction on the distance of a marked minus from the left boundary.
The prefix is stored in reverse order to expose the previous two letters.
Every rewrite has exactly the same physical length. The marked minus
need not be the first minus: if an earlier minus is found, mark that one. -/
private theorem minus_rev_aux {f : Word → ℂ} (B : LeftBoundary f)
    (R : Rules f) (Z : ZeroRules f) (S : OneMinusRules f) (n : ℕ) :
    ∀ u v : Word, u.length = n → 2 ≤ (u.reverse ++ minus :: v).length →
      f (u.reverse ++ minus :: v) = 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u v hu hl
    cases u with
    | nil =>
      cases v with
      | nil => simp at hl
      | cons a t => simpa using B.minusFirst a t
    | cons a t =>
      cases a with
      | minus =>
        simpa [List.reverse_cons, List.append_assoc] using R.mm t.reverse v
      | zero =>
        have hlt : t.length < n := by simp at hu; omega
        have hlen : 2 ≤ (t.reverse ++ minus :: zero :: v).length := by
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hl
        have h := ih t.length hlt t (zero :: v) rfl hlen
        have h' : f (t.reverse ++ [minus,zero] ++ v) = 0 := by
          simpa [List.append_assoc] using h
        have e := R.mz t.reverse v
        rw [h'] at e
        have hz := neg_eq_zero.mp e.symm
        simpa [List.reverse_cons, List.append_assoc] using hz
      | plus =>
        cases t with
        | nil => simpa using left_second_minus B Z plus v
        | cons b s =>
          cases b with
          | minus =>
            have hlt : s.length < n := by simp at hu; omega
            have hlen : 2 ≤ (s.reverse ++ minus :: plus :: minus :: v).length := by
              simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hl
            have h := ih s.length hlt s (plus :: minus :: v) rfl hlen
            simpa [List.reverse_cons, List.append_assoc] using h
          | plus =>
            have hlt : s.length < n := by simp at hu; omega
            have hlen : 2 ≤ (s.reverse ++ minus :: plus :: plus :: v).length := by
              simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hl
            have h := ih s.length hlt s (plus :: plus :: v) rfl hlen
            have h' : f (s.reverse ++ [minus,plus,plus] ++ v) = 0 := by
              simpa [List.append_assoc] using h
            have e := R.mpp s.reverse v
            rw [h'] at e
            simpa [List.reverse_cons, List.append_assoc] using e.symm
          | zero =>
            have hlt : (plus :: s).length < n := by simp at hu ⊢; omega
            have hlen : 2 ≤ ((plus :: s).reverse ++ minus :: zero :: v).length := by
              simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hl
            have h := ih (plus :: s).length hlt (plus :: s) (zero :: v) rfl hlen
            have h' : f (s.reverse ++ [plus,minus,zero] ++ v) = 0 := by
              simpa [List.reverse_cons, List.append_assoc] using h
            have e := S.zpm s.reverse v
            rw [h'] at e
            simpa [List.reverse_cons, List.append_assoc] using e

/-- All words containing a minus have zero amplitude, not just one-minus
words. The theorem needs only the actual length of the word to be ≥ 2. -/
theorem minus_vanish {f : Word → ℂ} (B : LeftBoundary f) (R : Rules f)
    (Z : ZeroRules f) (S : OneMinusRules f) (w : Word)
    (hl : 2 ≤ w.length) (hm : minus ∈ w) : f w = 0 := by
  obtain ⟨u,v,_,rfl⟩ := first_minus w hm
  have hlen : 2 ≤ (u.reverse.reverse ++ minus :: v).length := by simpa using hl
  simpa using minus_rev_aux B R Z S u.reverse.length u.reverse v rfl hlen

/-- Two or more zeros are killed after all minus words are killed.
Reuse the already-developed arbitrary-gap lemma from WordReduction. -/
theorem many_zero_vanish {f : Word → ℂ} (B : LeftBoundary f) (R : Rules f)
    (Z : ZeroRules f) (S : OneMinusRules f) (N : ℕ) (hN : 2 ≤ N)
    (w : Word) (hlen : w.length = N) (hn : negs w = 0)
    (h : 2 ≤ w.count zero) : f w = 0 := by
  have one : ∀ a : Word, a.length = N → negs a = 1 → f a = 0 := by
    intro a ha hc
    have hm : minus ∈ a := List.count_pos_iff.mp (by unfold negs at hc; omega)
    exact minus_vanish B R Z S a (by omega) hm
  have hz : zero ∈ w := List.count_pos_iff.mp (by omega)
  obtain ⟨u,t,hu,rfl⟩ := first_zero w hz
  have he : u.count zero = 0 := List.count_eq_zero_of_not_mem hu
  have ht : zero ∈ t := List.count_pos_iff.mp (by simp only [List.count_append, List.count_cons_self, he, zero_add] at h; omega)
  obtain ⟨g,v,hg,rfl⟩ := first_zero t ht
  have hgm : minus ∉ g := by
    apply List.count_eq_zero.mp
    change negs g = 0
    simp at hn
    omega
  rw [all_plus g hgm hg] at hn hlen ⊢
  exact eliminate_two_zero Z N one g.length u v hlen hn

/-- Main support theorem: every disallowed physical configuration vanishes.
This is a fixed-length statement for every N ≥ 2 (in the actual bulk
embedding the physical chain has N ≥ 3). -/
theorem open_bad_word_zero {f : Word → ℂ} (B : LeftBoundary f) (R : Rules f)
    (Z : ZeroRules f) (S : OneMinusRules f) (N : ℕ) (hN : 2 ≤ N)
    (w : Word) (hlen : w.length = N)
    (hbad : minus ∈ w ∨ 2 ≤ w.count zero) : f w = 0 := by
  by_cases hm : minus ∈ w
  · exact minus_vanish B R Z S w (by omega) hm
  · have hn : negs w = 0 := List.count_eq_zero_of_not_mem hm
    exact many_zero_vanish B R Z S N hN w hlen hn (hbad.resolve_left hm)

/-- Nonzero coefficients have only plus letters, except possibly one zero. -/
theorem open_support {f : Word → ℂ} (B : LeftBoundary f) (R : Rules f)
    (Z : ZeroRules f) (S : OneMinusRules f) (N : ℕ) (hN : 2 ≤ N)
    (w : Word) (hlen : w.length = N) (hne : f w ≠ 0) :
    minus ∉ w ∧ w.count zero ≤ 1 := by
  constructor
  · intro hm
    exact hne (open_bad_word_zero B R Z S N hN w hlen (Or.inl hm))
  · by_contra h
    exact hne (open_bad_word_zero B R Z S N hN w hlen (Or.inr (by omega)))

/-- Explicit two-class form of the support statement. No claim about the
number of independent single-zero amplitudes is required or made. -/
theorem open_support_cases {f : Word → ℂ} (B : LeftBoundary f) (R : Rules f)
    (Z : ZeroRules f) (S : OneMinusRules f) (N : ℕ) (hN : 2 ≤ N)
    (w : Word) (hlen : w.length = N) (hne : f w ≠ 0) :
    w = List.replicate N plus ∨
      ∃ i j : ℕ, i+j+1 = N ∧
        w = List.replicate i plus ++ zero :: List.replicate j plus := by
  obtain ⟨hm,hz⟩ := open_support B R Z S N hN w hlen hne
  by_cases hz' : zero ∈ w
  · obtain ⟨u,v,hu,rfl⟩ := first_zero w hz'
    have huc : u.count zero = 0 := List.count_eq_zero_of_not_mem hu
    have hvc : v.count zero = 0 := by simp [huc] at hz; omega
    have hvz : zero ∉ v := List.count_eq_zero.mp hvc
    have hum : minus ∉ u := by
      intro h
      exact hm (by simp [h])
    have hvm : minus ∉ v := by
      intro h
      exact hm (by simp [h])
    refine Or.inr ⟨u.length, v.length, ?_, ?_⟩
    · simp at hlen; omega
    · rw [← all_plus u hum hu, ← all_plus v hvm hvz]
  · exact Or.inl (by simpa [hlen] using all_plus w hm hz')

#print axioms leftBoundary_of_span
#print axioms leftBoundary_of_fixed_span
#print axioms left_m0_cancel
#print axioms minus_vanish
#print axioms many_zero_vanish
#print axioms open_bad_word_zero
#print axioms open_support
#print axioms open_support_cases
end OpenChain
end PC3072WordReduction
