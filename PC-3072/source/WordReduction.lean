import Mathlib.Data.List.Count
import Mathlib.Tactic
import Mathlib.Basic.Complex.Basic

namespace PC3072WordReduction

inductive Letter
  | plus | zero | minus
  deriving DecidableEq

open Letter

abbrev Word := List Letter
def negs (w : Word) := w.count minus

@[simp] theorem negs_append (u v : Word) : negs (u ++ v) = negs u + negs v := by
  simp [negs]

@[simp] theorem negs_nil : negs [] = 0 := rfl
@[simp] theorem negs_p (w : Word) : negs (plus :: w) = negs w := by simp [negs]
@[simp] theorem negs_z (w : Word) : negs (zero :: w) = negs w := by simp [negs]
@[simp] theorem negs_m (w : Word) : negs (minus :: w) = negs w + 1 := by simp [negs]

/-- The five exact amplitude constraints used to remove a pair of consecutive
minus letters in the minus subsequence. Context handles all unaffected sites. -/
structure Rules (f : Word → ℂ) : Prop where
  mm (u v : Word) : f (u ++ [minus, minus] ++ v) = 0
  mz (u v : Word) : f (u ++ [minus, zero] ++ v) = -f (u ++ [zero, minus] ++ v)
  mpp (u v : Word) : f (u ++ [minus, plus, plus] ++ v) = f (u ++ [plus, plus, minus] ++ v)
  mpz (u v : Word) : f (u ++ [minus, plus, zero] ++ v) = f (u ++ [zero, minus, plus] ++ v)
  mpm (u v : Word) : f (u ++ [minus, plus, minus] ++ v) = 2 * f (u ++ [zero, minus, zero] ++ v)

/-- No normal-form confluence is required: known smaller-minus amplitudes
suffice to determine all amplitudes with a second minus. -/
theorem eliminate_gap {f : Word → ℂ} (R : Rules f) (N q : ℕ)
    (lower : ∀ w : Word, w.length = N → negs w < q → f w = 0)
    (g u v : Word) (hg : minus ∉ g)
    (hlen : (u ++ (minus :: g ++ minus :: v)).length = N)
    (hc : negs (u ++ (minus :: g ++ minus :: v)) = q) :
    f (u ++ (minus :: g ++ minus :: v)) = 0 := by
  generalize hgn : g.length = n
  induction n using Nat.strongRecOn generalizing g u v with
  | ind n ih =>
    cases g with
    | nil => simpa using R.mm u v
    | cons a tail =>
      cases a with
      | minus => simp at hg
      | zero =>
        have e := R.mz u (tail ++ minus :: v)
        simp only [List.append_assoc, List.cons_append, List.nil_append] at e
        simp only [List.cons_append]
        rw [e, show u ++ zero :: minus :: (tail ++ minus :: v) =
          (u ++ [zero]) ++ (minus :: tail ++ minus :: v) by simp]
        rw [ih tail.length (by simp at hgn; omega) tail (u ++ [zero]) v (by simpa using hg) _ _ rfl]
        · simp
        · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hlen
        · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hc
      | plus =>
        cases tail with
        | nil =>
          have e := R.mpm u v
          simp only [List.append_assoc, List.cons_append, List.nil_append] at e
          rw [show u ++ (minus :: [plus] ++ minus :: v) = u ++ minus :: plus :: minus :: v by rfl, e]
          rw [lower]
          · simp
          · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hlen
          · simp at hc ⊢
            omega
        | cons b s =>
          cases b with
          | minus => simp at hg
          | plus =>
            have e := R.mpp u (s ++ minus :: v)
            simp only [List.append_assoc, List.cons_append, List.nil_append] at e
            simp only [List.cons_append]
            rw [e, show u ++ plus :: plus :: minus :: (s ++ minus :: v) =
              (u ++ [plus, plus]) ++ (minus :: s ++ minus :: v) by simp]
            apply ih s.length (by simp at hgn; omega) s (u ++ [plus, plus]) v (by simpa using hg) _ _ rfl
            · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hlen
            · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hc
          | zero =>
            have e := R.mpz u (s ++ minus :: v)
            simp only [List.append_assoc, List.cons_append, List.nil_append] at e
            simp only [List.cons_append]
            rw [e, show u ++ zero :: minus :: plus :: (s ++ minus :: v) =
              (u ++ [zero]) ++ (minus :: (plus :: s) ++ minus :: v) by simp]
            apply ih (plus :: s).length (by simp at hgn ⊢; omega) (plus :: s) (u ++ [zero]) v (by simpa using hg) _ _ rfl
            · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hlen
            · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hc

theorem first_minus (w : Word) (h : minus ∈ w) :
    ∃ u v : Word, minus ∉ u ∧ w = u ++ minus :: v := by
  induction w with
  | nil => simp at h
  | cons a t ih =>
    by_cases ha : a = minus
    · subst a
      exact ⟨[], t, by simp, rfl⟩
    · have ht : minus ∈ t := by simpa [Ne.symm ha] using h
      obtain ⟨u, v, hu, e⟩ := ih ht
      exact ⟨a :: u, v, by simp [Ne.symm ha, hu], by simp [e]⟩

theorem two_minus_gap (w : Word) (h : 2 ≤ negs w) :
    ∃ u g v : Word, minus ∉ g ∧ w = u ++ (minus :: g ++ minus :: v) := by
  have hw : minus ∈ w := List.count_pos_iff.mp (by unfold negs at h; omega)
  obtain ⟨u, t, hu, rfl⟩ := first_minus w hw
  have hz : negs u = 0 := List.count_eq_zero_of_not_mem hu
  have ht : minus ∈ t := List.count_pos_iff.mp (by simp [hz] at h; unfold negs at h; omega)
  obtain ⟨g, v, hg, rfl⟩ := first_minus t ht
  exact ⟨u, g, v, hg, by simp⟩

/-- At each fixed length it suffices to prove zero amplitudes on configurations
with no more than one minus. This conclusion is valid for either boundary. -/
theorem determined_by_at_most_one_minus {f : Word → ℂ} (R : Rules f) (N : ℕ)
    (base : ∀ w : Word, w.length = N → negs w ≤ 1 → f w = 0) :
    ∀ w : Word, w.length = N → f w = 0 := by
  intro w hlen
  generalize h : negs w = k
  induction k using Nat.strongRecOn generalizing w with
  | ind k ih =>
    by_cases hk : k ≤ 1
    · exact base w hlen (h ▸ hk)
    · obtain ⟨u, g, v, hg, rfl⟩ := two_minus_gap w (by omega)
      exact eliminate_gap R N k (fun a ha hb => ih (negs a) hb a ha rfl) g u v hg hlen h

structure ZeroRules (f : Word → ℂ) : Prop where
  zpp (u v : Word) : f (u ++ [zero, plus, plus] ++ v) = -f (u ++ [plus, plus, zero] ++ v)
  zz (u v : Word) : f (u ++ [plus, minus] ++ v) + f (u ++ [minus, plus] ++ v) +
    2 * f (u ++ [zero, zero] ++ v) = 0
  zpz (u v : Word) : 2 * f (u ++ [zero, plus, zero] ++ v) +
    f (u ++ [plus, plus, minus] ++ v) - f (u ++ [plus, minus, plus] ++ v) = 0

/-- With all one-minus amplitudes zero, two zero letters separated by
any plus-only gap force the original amplitude to vanish. -/
theorem eliminate_two_zero {f : Word → ℂ} (R : ZeroRules f) (N : ℕ)
    (one : ∀ w : Word, w.length = N → negs w = 1 → f w = 0)
    (k : ℕ) (u v : Word)
    (hlen : (u ++ (zero :: List.replicate k plus ++ zero :: v)).length = N)
    (hc : negs (u ++ (zero :: List.replicate k plus ++ zero :: v)) = 0) :
    f (u ++ (zero :: List.replicate k plus ++ zero :: v)) = 0 := by
  induction k using Nat.strongRecOn generalizing u v with
  | ind k ih =>
    obtain _ | k := k
    · have hlem (a b : Letter) (h : negs [a,b] = 1) : f (u ++ [a,b] ++ v) = 0 := by
        apply one
        · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hlen
        · rw [negs_append, negs_append, h]
          simp at hc
          omega
      have e := R.zz u v
      simp only [hlem plus minus (by simp), hlem minus plus (by simp), zero_add] at e
      have hz := (mul_eq_zero.mp e).resolve_left (by norm_num)
      simpa using hz
    obtain _ | k := k
    · have hlem (a b c : Letter) (h : negs [a,b,c] = 1) : f (u ++ [a,b,c] ++ v) = 0 := by
        apply one
        · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hlen
        · rw [negs_append, negs_append, h]
          simp at hc
          omega
      have e := R.zpz u v
      rw [hlem plus plus minus (by simp), hlem plus minus plus (by simp),
        add_zero, sub_zero] at e
      have hz := (mul_eq_zero.mp e).resolve_left (by norm_num)
      simpa using hz
    · have e := R.zpp u (List.replicate k plus ++ zero :: v)
      simp only [List.append_assoc, List.cons_append, List.nil_append] at e
      simp only [List.replicate_succ, List.cons_append]
      rw [e, show u ++ plus :: plus :: zero :: (List.replicate k plus ++ zero :: v) =
        (u ++ [plus,plus]) ++ (zero :: List.replicate k plus ++ zero :: v) by simp]
      rw [ih k (by omega) (u ++ [plus,plus]) v]
      · simp
      · simpa [List.replicate_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hlen
      · simpa [List.replicate_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hc

theorem first_zero (w : Word) (h : zero ∈ w) :
    ∃ u v : Word, zero ∉ u ∧ w = u ++ zero :: v := by
  induction w with
  | nil => simp at h
  | cons a t ih =>
    by_cases ha : a = zero
    · subst a
      exact ⟨[], t, by simp, rfl⟩
    · obtain ⟨u, v, hu, e⟩ := ih (by simpa [Ne.symm ha] using h)
      exact ⟨a :: u, v, by simp [Ne.symm ha, hu], by simp [e]⟩

theorem all_plus (g : Word) (hm : minus ∉ g) (hz : zero ∉ g) :
    g = List.replicate g.length plus := by
  induction g with
  | nil => rfl
  | cons a t ih =>
    cases a with
    | minus => simp at hm
    | zero => simp at hz
    | plus => simpa [List.replicate_succ] using congrArg (List.cons plus) (ih (by simpa using hm) (by simpa using hz))

/-- The only free evaluations needed after these local rewrites are on words
with exactly one minus, or with no minus and at most one zero. -/
theorem determined_by_one_minus_and_single_zero {f : Word → ℂ}
    (R : Rules f) (Z : ZeroRules f) (N : ℕ)
    (one : ∀ w : Word, w.length = N → negs w = 1 → f w = 0)
    (low : ∀ w : Word, w.length = N → negs w = 0 → w.count zero ≤ 1 → f w = 0) :
    ∀ w : Word, w.length = N → f w = 0 := by
  apply determined_by_at_most_one_minus R N
  intro w hl hm
  by_cases e : negs w = 1
  · exact one w hl e
  have hn : negs w = 0 := by omega
  by_cases h : w.count zero ≤ 1
  · exact low w hl hn h
  have hz : zero ∈ w := List.count_pos_iff.mp (by omega)
  obtain ⟨u,t,hu,rfl⟩ := first_zero w hz
  have he : u.count zero = 0 := List.count_eq_zero_of_not_mem hu
  have ht : zero ∈ t := List.count_pos_iff.mp (by simp [he] at h; omega)
  obtain ⟨g,v,hg,rfl⟩ := first_zero t ht
  have hgm : minus ∉ g := by
    apply List.count_eq_zero.mp
    change negs g = 0
    simp at hn
    omega
  rw [all_plus g hgm hg] at hn hl ⊢
  exact eliminate_two_zero Z N one g.length u v hl hn

structure OneMinusRules (f : Word → ℂ) : Prop where
  zpm (u v : Word) : f (u ++ [zero, plus, minus] ++ v) =
    f (u ++ [plus, minus, zero] ++ v)

theorem one_minus_push_zero {f : Word → ℂ} (R : Rules f) (Z : ZeroRules f)
    (S : OneMinusRules f) (k : ℕ) (u v : Word) :
    f (u ++ (zero :: List.replicate k plus ++ minus :: v)) = 0 ↔
    f (u ++ List.replicate k plus ++ minus :: zero :: v) = 0 := by
  induction k using Nat.strongRecOn generalizing u with
  | ind k ih =>
    obtain _ | k := k
    · simpa using (show f (u ++ [zero,minus] ++ v) = 0 ↔
          f (u ++ [minus,zero] ++ v) = 0 by rw [R.mz u v, neg_eq_zero])
    obtain _ | k := k
    · simpa using (show f (u ++ [zero,plus,minus] ++ v) = 0 ↔
          f (u ++ [plus,minus,zero] ++ v) = 0 by rw [S.zpm u v])
    · have e := Z.zpp u (List.replicate k plus ++ minus :: v)
      simp only [List.append_assoc, List.cons_append, List.nil_append] at e
      simp only [List.replicate_succ, List.cons_append]
      rw [e, neg_eq_zero]
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        ih k (by omega) (u ++ [plus,plus])

theorem last_zero (w : Word) (h : zero ∈ w) :
    ∃ u v : Word, zero ∉ v ∧ w = u ++ zero :: v := by
  obtain ⟨u,v,hu,he⟩ := first_zero w.reverse (by simpa using h)
  refine ⟨v.reverse, u.reverse, by simpa, ?_⟩
  simpa [List.reverse_append] using congrArg List.reverse he

/-- All exactly-one-minus words are determined by those whose prefix before
the minus is plus-only. The suffix keeps its length and its zero count. -/
theorem one_minus_left_sort {f : Word → ℂ} (R : Rules f) (Z : ZeroRules f)
    (S : OneMinusRules f) (N : ℕ)
    (base : ∀ k : ℕ, ∀ v : Word, minus ∉ v →
      (List.replicate k plus ++ minus :: v).length = N →
      f (List.replicate k plus ++ minus :: v) = 0)
    (u v : Word) (hu : minus ∉ u) (hv : minus ∉ v)
    (hl : (u ++ minus :: v).length = N) : f (u ++ minus :: v) = 0 := by
  generalize he : u.count zero = k
  induction k using Nat.strongRecOn generalizing u v with
  | ind k ih =>
    by_cases hz : zero ∈ u
    · obtain ⟨a,b,hb,rfl⟩ := last_zero u hz
      have ham : minus ∉ a := by
        intro ha'
        exact hu (by simp [ha'])
      have hbm : minus ∉ b := by
        intro hb'
        exact hu (by simp [hb'])
      have eb := all_plus b hbm hb
      rw [eb, List.append_assoc, List.cons_append]
      apply (one_minus_push_zero R Z S b.length a v).mpr
      have he' : a.count zero < k := by
        have hh : b.count zero = 0 := List.count_eq_zero_of_not_mem hb
        simp [hh] at he
        omega
      have hn : minus ∉ a ++ List.replicate b.length plus := by
        simp [ham, List.mem_replicate]
      have hv' : minus ∉ zero :: v := by simp [hv]
      have hc' : (a ++ List.replicate b.length plus).count zero = a.count zero := by
        rw [List.count_append, add_eq_left]
        exact List.count_eq_zero_of_not_mem (by simp [List.mem_replicate])
      apply ih (a.count zero) he' (a ++ List.replicate b.length plus) (zero :: v) hn hv' _ hc'
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hl
    · rw [all_plus u hu hz]
      apply base _ v hv
      simpa using hl

#print axioms one_minus_left_sort
#print axioms determined_by_one_minus_and_single_zero
#print axioms eliminate_two_zero
#print axioms determined_by_at_most_one_minus
#print axioms eliminate_gap
end PC3072WordReduction
