import PeriodicSingleZero
import PeriodicWordReduction

namespace PC3072WordReduction.PeriodicSeam
open Letter

theorem top_eq_representative (f : ℕ → Word → ℂ) (k j : ℕ) :
    top f k j = representative f (2*k+1) 0 j := by
  simp [top, representative, pairs_replicate, List.replicate_succ, List.append_assoc]

theorem representative_all_vanish {n : ℕ} {f : ℕ → Word → ℂ}
    (C : CyclicCuts n f) (hn : 4 ≤ n) (heven : Even n)
    (h0 : ∀ p z : ℕ, p % 2 = 1 → p+z+1 = n → representative f p z 0 = 0)
    (p z j : ℕ) (hlen : p+z+1 = n) : representative f p z j = 0 := by
  obtain ⟨half, hhalf⟩ := heven
  have hhn : n = 2*half := by omega
  rcases Nat.mod_two_eq_zero_or_one p with hp | hp
  · by_cases hz : 2 ≤ z
    · exact even_plus_at_least_two_zeros_vanish C p z j hp hz hlen
    have hz1 : z = 1 := by omega
    subst z
    have hh : n = 2*(half-2)+4 := by omega
    have cc : CyclicCuts (2*(half-2)+4) f := hh ▸ C
    have he := even_plus_one_zero_vanish (half-2) j cc
    have pp : 2*(half-2+1) = p := by omega
    simpa [representative, pairs_replicate, pp] using he
  · by_cases hz : 0 < z
    · exact odd_plus_positive_zeros_vanish C p z hp hz hlen (h0 p z hp hlen) j
    have hz0 : z = 0 := by omega
    subst z
    have hh : n = 2*(half-2)+4 := by omega
    have cc : CyclicCuts (2*(half-2)+4) f := hh ▸ C
    have pp : 2*(half-2+1)+1 = p := by omega
    have htop : top f (half-2+1) 0 = 0 := by
      rw [top_eq_representative, pp]
      exact h0 p 0 hp hlen
    have he := top_determined (half-2) cc htop j
    rwa [top_eq_representative, pp] at he

theorem exactly_one_minus_vanish {n : ℕ} {f : ℕ → Word → ℂ}
    (C : CyclicCuts n f)
    (base : ∀ p z j : ℕ, p+z+1 = n → representative f p z j = 0)
    (j : ℕ) (w : Word) (hl : w.length = n) (hc : negs w = 1) : f j w = 0 := by
  have hm : minus ∈ w := List.count_pos_iff.mp (by change 0 < negs w; omega)
  obtain ⟨a,b,ha,rfl⟩ := first_minus w hm
  have hb : minus ∉ b := by
    have hza : negs a = 0 := List.count_eq_zero.mpr ha
    apply List.count_eq_zero.mp
    change negs b = 0
    simp [hza] at hc
    omega
  have hcut := C.rotate j (a ++ [minus]) b (by simpa [List.append_assoc] using hl)
  rw [show a ++ minus :: b = (a ++ [minus]) ++ b by simp, hcut]
  rw [← List.append_assoc]
  let j' := j + (a ++ [minus]).length
  change f j' ((b ++ a) ++ minus :: List.replicate 0 zero) = 0
  apply one_minus_left_sort_zeros (C.rules j') (C.zeros j') (C.oneMinus j') n
  · intro p z hl'
    exact base p z j' (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hl')
  · simp [ha,hb]
  · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hl

theorem zero_minus_at_most_one_zero {n : ℕ} {f : ℕ → Word → ℂ}
    (C : CyclicCuts n f) (j : ℕ)
    (allP : f j (List.replicate n plus) = 0)
    (oneZ : ∀ j', singleZero f n j' = 0)
    (w : Word) (hl : w.length = n) (hm : negs w = 0) (hz : w.count zero ≤ 1) :
    f j w = 0 := by
  have hmn : minus ∉ w := List.count_eq_zero.mp hm
  by_cases h : zero ∈ w
  · obtain ⟨u,t,hu,rfl⟩ := first_zero w h
    have huz : u.count zero = 0 := List.count_eq_zero.mpr hu
    have htz : zero ∉ t := by
      apply List.count_eq_zero.mp
      simp [huz] at hz
      omega
    have hum : minus ∉ u := by
      intro hm'
      exact hmn (by simp [hm'])
    have htm : minus ∉ t := by
      intro hm'
      exact hmn (by simp [hm'])
    have hl' : t.length + u.length = n-1 := by simp at hl; omega
    rw [C.rotate j u (zero :: t) hl]
    conv_lhs =>
      arg 2
      rw [all_plus t htm htz, all_plus u hum hu]
    simpa only [List.cons_append, ← List.replicate_add, hl', singleZero] using oneZ (j+u.length)
  · have he := all_plus w hmn h
    rw [hl] at he
    rw [he, allP]

/-- At a fixed cut, the odd-plus representatives and the all-plus and one-zero
sectors determine the full cyclic amplitude, via vanishing of differences. -/
theorem periodic_determined_from_sectors {n : ℕ} {f : ℕ → Word → ℂ}
    (C : CyclicCuts n f) (hn : 4 ≤ n) (he : Even n)
    (hrep : ∀ p z : ℕ, p % 2 = 1 → p+z+1 = n → representative f p z 0 = 0)
    (j : ℕ) (allP : f j (List.replicate n plus) = 0)
    (oneZ : ∀ j', singleZero f n j' = 0)
    (w : Word) (hl : w.length = n) : f j w = 0 := by
  apply determined_by_one_minus_and_single_zero (C.rules j) (C.zeros j) n _ _ w hl
  · exact exactly_one_minus_vanish C (representative_all_vanish C hn he hrep) j
  · exact zero_minus_at_most_one_zero C j allP oneZ

#print axioms periodic_determined_from_sectors
#print axioms representative_all_vanish
#print axioms exactly_one_minus_vanish
end PC3072WordReduction.PeriodicSeam
