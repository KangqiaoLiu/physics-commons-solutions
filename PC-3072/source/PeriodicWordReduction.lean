import WordReduction

namespace PC3072WordReduction
open Letter

/-!
Development patch for WordReduction.lean.  This is a source-level draft;
it has not been compiled in the collaboration thread's environment.
No additional axioms or unfinished proof placeholders are used.
-/

/-- A one-minus word whose suffix is already all zero is determined by
    words `+^p - 0^z`. Unlike one_minus_left_sort, the base here has only
    two natural-number parameters. On a ring cut immediately after the
    unique minus, the initial zero suffix is empty. -/
theorem one_minus_left_sort_zeros {f : Word → ℂ}
    (R : Rules f) (Z : ZeroRules f) (S : OneMinusRules f) (N : ℕ)
    (base : ∀ p z : ℕ,
      (List.replicate p plus ++ minus :: List.replicate z zero).length = N →
      f (List.replicate p plus ++ minus :: List.replicate z zero) = 0)
    (u : Word) (z : ℕ) (hu : minus ∉ u)
    (hl : (u ++ minus :: List.replicate z zero).length = N) :
    f (u ++ minus :: List.replicate z zero) = 0 := by
  generalize he : u.count zero = k
  induction k using Nat.strongRecOn generalizing u z with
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
      apply (one_minus_push_zero R Z S b.length a (List.replicate z zero)).mpr
      have he' : a.count zero < k := by
        have hh : b.count zero = 0 := List.count_eq_zero_of_not_mem hb
        simp [hh] at he
        omega
      have hn : minus ∉ a ++ List.replicate b.length plus := by
        simp [ham, List.mem_replicate]
      have hc' : (a ++ List.replicate b.length plus).count zero = a.count zero := by
        rw [List.count_append, add_eq_left]
        exact List.count_eq_zero_of_not_mem (by simp [List.mem_replicate])
      have hl' : ((a ++ List.replicate b.length plus) ++
          minus :: List.replicate (z+1) zero).length = N := by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hl
      have h := ih (a.count zero) he' (a ++ List.replicate b.length plus)
        (z+1) hn hl' hc'
      simpa only [List.replicate_succ, List.append_assoc] using h
    · rw [all_plus u hu hz]
      apply base
      simpa using hl

#print axioms one_minus_left_sort_zeros
end PC3072WordReduction
