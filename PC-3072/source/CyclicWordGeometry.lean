import Mathlib.Data.List.Rotate
import Mathlib.Tactic

namespace PC3072CyclicGeometry

variable {α : Type*}

/-- Reverse a change of cut on the cyclic word.  Slot zero of the resulting
list is the fixed physical site zero, not a movable origin. -/
def physical (j : ℕ) (w : List α) : List α :=
  w.rotate (w.length - j % w.length)

@[simp] theorem length_physical (j : ℕ) (w : List α) :
    (physical j w).length = w.length := List.length_rotate _ _

theorem physical_rotate (j : ℕ) (w : List α) :
    (physical j w).rotate j = w := by
  cases w with
  | nil => simp [physical]
  | cons a w =>
    have hn : 0 < (a::w).length := by simp
    calc
      (physical j (a::w)).rotate j =
          (physical j (a::w)).rotate (j % (a::w).length) := by
        simpa only [length_physical] using (List.rotate_mod (physical j (a::w)) j).symm
      _ = (a::w).rotate ((a::w).length - j % (a::w).length + j % (a::w).length) :=
        List.rotate_rotate _ _ _
      _ = a::w := by rw [Nat.sub_add_cancel (Nat.mod_lt _ hn).le, List.rotate_length]

theorem rotate_physical (j : ℕ) (w : List α) :
    physical j (w.rotate j) = w := by
  unfold physical
  rw [List.length_rotate, List.rotate_rotate, Nat.add_comm, ← List.rotate_rotate]
  exact physical_rotate j w

/-- Rotating the cut and the word together preserves the same labeled configuration. -/
theorem physical_append_cut (j : ℕ) (a b : List α) :
    physical j (a ++ b) = physical (j + a.length) (b ++ a) := by
  have h : (physical j (a ++ b)).rotate (j + a.length) = b ++ a := by
    rw [← List.rotate_rotate, physical_rotate, List.rotate_append_length_eq]
  rw [← h, rotate_physical]

/-- Recover a physical site from a list whose length is fixed. -/
def readSite {n : ℕ} (j : ℕ) (w : List α) (h : w.length = n) (i : Fin n) : α :=
  (physical j w).get ⟨i.val, by simpa [h] using i.isLt⟩

/-- Ordered offset k at cut j is the physical site (j+k) modulo n. -/
def position {n : ℕ} (j : ℕ) (k : Fin n) : Fin n :=
  ⟨(j + k.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩

theorem readSite_position {n : ℕ} (j : ℕ) (w : List α) (h : w.length = n) (k : Fin n) :
    readSite j w h (position j k) = w.get ⟨k.val, by simpa [h] using k.isLt⟩ := by
  subst n
  have hw := physical_rotate j w
  have hi : k.val < ((physical j w).rotate j).length := by simpa using k.isLt
  have e := List.getElem_rotate (physical j w) j k.val hi
  change (physical j w)[(j + k.val) % w.length]'(by
    rw [length_physical]
    exact Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) = _
  simpa only [hw, length_physical, Nat.add_comm, List.get_eq_getElem] using e.symm

theorem position_surjective {n : ℕ} (j : ℕ) : Function.Surjective (position (n := n) j) := by
  intro i
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hj : j % n < n := Nat.mod_lt _ hn
  by_cases h : j % n ≤ i.val
  · refine ⟨⟨i.val - j % n, by omega⟩, Fin.ext ?_⟩
    change (j + (i.val - j % n)) % n = i.val
    rw [← Nat.mod_add_mod, Nat.add_sub_of_le h, Nat.mod_eq_of_lt i.isLt]
  · refine ⟨⟨i.val + n - j % n, by omega⟩, Fin.ext ?_⟩
    change (j + (i.val + n - j % n)) % n = i.val
    rw [← Nat.mod_add_mod, Nat.add_sub_of_le (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

theorem readSite_front {n : ℕ} (j : ℕ) (a b : List α)
    (h : (a ++ b).length = n) (k : Fin a.length) :
    readSite j (a ++ b) h (position j ⟨k.val, by
      have hk := k.isLt
      simp at h
      omega⟩) = a.get k := by
  rw [readSite_position]
  simp only [List.get_eq_getElem]
  exact List.getElem_append_left k.isLt

theorem readSite_same_exterior {n : ℕ} (j : ℕ) (a a' b : List α)
    (h : (a ++ b).length = n) (h' : (a' ++ b).length = n)
    (i : Fin n) (hi : ∀ k : Fin n, k.val < a.length → i ≠ position j k) :
    readSite j (a ++ b) h i = readSite j (a' ++ b) h' i := by
  obtain ⟨k, rfl⟩ := position_surjective j i
  have hk : a.length ≤ k.val := by
    by_contra! hlt
    exact hi k hlt rfl
  have haa : a.length = a'.length := by simp at h h'; omega
  have hk' : a'.length ≤ k.val := by omega
  rw [readSite_position, readSite_position]
  simp only [List.get_eq_getElem]
  rw [List.getElem_append_right hk, List.getElem_append_right hk']
  congr 1
  omega

theorem readSite_append_cut {n : ℕ} (j : ℕ) (a b : List α)
    (h : (a ++ b).length = n) (h' : (b ++ a).length = n)
    (i : Fin n) :
    readSite j (a ++ b) h i = readSite (j + a.length) (b ++ a) h' i := by
  unfold readSite
  simp only [List.get_eq_getElem]
  congr 1
  exact physical_append_cut j a b

#print axioms readSite_front
#print axioms readSite_same_exterior
#print axioms readSite_append_cut
#print axioms physical_append_cut
#print axioms readSite_position
#print axioms position_surjective
end PC3072CyclicGeometry
