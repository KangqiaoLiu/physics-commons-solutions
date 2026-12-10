import BlockTensor

open PC003072 Matrix
namespace PC3072OfficialBridge
open PC3072BlockTensor

/-- A cyclic interval of three sites always contains two consecutively
labeled sites without crossing the seam, including n=3. -/
theorem triple_contains_ordinary_pair {n : ℕ} (hn : 3 ≤ n) (j : Fin n) :
    ∃ p : ℕ, p+2 ≤ n ∧ ∀ i : Fin n, i.val = p ∨ i.val = p+1 →
      i ∈ Set.range (blockSite (k := 3) j) := by
  have hj := j.isLt
  by_cases h : j.val+2 ≤ n
  · refine ⟨j.val,h,?_⟩
    intro i hi
    rcases hi with e | e
    · refine ⟨0, Fin.ext ?_⟩
      change (j.val+0) % n = i.val
      rw [Nat.add_zero, Nat.mod_eq_of_lt hj, e]
    · refine ⟨1, Fin.ext ?_⟩
      change (j.val+1) % n = i.val
      rw [Nat.mod_eq_of_lt (by omega : j.val+1 < n), e]
  · have hj' : j.val+1 = n := by omega
    refine ⟨0,by omega,?_⟩
    intro i hi
    rcases hi with e | e
    · refine ⟨1,Fin.ext ?_⟩
      change (j.val+1) % n = i.val
      rw [hj', Nat.mod_self, e]
    · refine ⟨2,Fin.ext ?_⟩
      change (j.val+2) % n = i.val
      rw [show j.val+2 = n+1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : 1 < n)]
      omega

/-- Both spins of a nonwrapping length-two interval form such a pair. -/
theorem boundary_pair_is_ordinary {n : ℕ} (j : Fin n) (h : j.val+2 ≤ n) :
    ∀ i : Fin n, i.val = j.val ∨ i.val = j.val+1 →
      i ∈ Set.range (blockSite (k := 2) j) := by
  intro i hi
  rcases hi with e | e
  · refine ⟨0,Fin.ext ?_⟩
    change (j.val+0) % n = i.val
    rw [Nat.add_zero, Nat.mod_eq_of_lt j.isLt, e]
  · refine ⟨1,Fin.ext ?_⟩
    change (j.val+1) % n = i.val
    rw [Nat.mod_eq_of_lt (by omega : j.val+1 < n), e]

theorem allMinus_block_reference {n k : ℕ} (j : Fin n) (hk : k ≤ n)
    (o : Outside (k := k) j → Spin)
    (i : Fin n) (hi : i ∈ Set.range (blockSite (k := k) j)) :
    ((coord j hk).symm (fun _ : Fin k => Spin.minus,o)) i = Spin.minus := by
  obtain ⟨a,rfl⟩ := hi
  have e := congrArg Prod.fst ((coord j hk).apply_symm_apply (fun _ : Fin k => Spin.minus,o))
  exact congrFun e a

#print axioms triple_contains_ordinary_pair
#print axioms boundary_pair_is_ordinary
#print axioms allMinus_block_reference
end PC3072OfficialBridge
