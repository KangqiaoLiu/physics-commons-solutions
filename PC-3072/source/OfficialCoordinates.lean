import Challenge

namespace PC3072OfficialBridge
open PC003072

/-- Certificate digit order is minus, zero, plus. -/
def spinDigit : Spin ≃ Fin 3 where
  toFun s := match s with
    | .minus => 0
    | .zero => 1
    | .plus => 2
  invFun i := if i = 0 then .minus else if i = 1 then .zero else .plus
  left_inv s := by cases s <;> decide
  right_inv i := by fin_cases i <;> decide

/-- Reverse the sites before Mathlib's little-endian coding to match the
certificate's lexicographic order. -/
def certIndex : Config 3 ≃ Fin 27 :=
  (Equiv.arrowCongr (Fin.revPerm : Fin 3 ≃ Fin 3) spinDigit).trans finFunctionFinEquiv

theorem certIndex_val (s : Config 3) :
    (certIndex s).val =
      (spinDigit (s 0)).val * 9 + (spinDigit (s 1)).val * 3 + (spinDigit (s 2)).val := by
  change (finFunctionFinEquiv ((Equiv.arrowCongr Fin.revPerm spinDigit) s)).val = _
  rw [finFunctionFinEquiv_apply, Fin.sum_univ_three]
  change (spinDigit (s 2)).val * 1 + (spinDigit (s 1)).val * 3 +
    (spinDigit (s 0)).val * 9 = _
  omega

/-- The collaborator chose the reverse of the official staggered phase. -/
theorem entry_of_tripleRaising (s t : Config 3) :
    tripleRaising s t =
      ∑ j : Fin 3, (-1 : ℂ) ^ j.val *
        (if s j = .plus ∧ t j = .minus ∧ (∀ i : Fin 3, i ≠ j → s i = t i)
          then 2 else 0) := by
  classical
  unfold tripleRaising
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  have hj (i : Fin 1) : blockSite (k := 1) j i = j := by
    have : i = 0 := Subsingleton.elim _ _
    subst i
    exact Fin.ext (by simp [blockSite, Nat.mod_eq_of_lt j.isLt])
  have hrange : Set.range (blockSite (k := 1) j) = {j} := by
    ext i
    constructor
    · rintro ⟨k, rfl⟩
      simp [hj]
    · intro hi
      have hi' : i = j := by simpa using hi
      exact ⟨0, (hj 0).trans hi'.symm⟩
  congr 1
  unfold embedBlock raiseSquared
  simp only [hrange, Set.mem_singleton_iff, hj]
  by_cases ho : ∀ i : Fin 3, i ≠ j → s i = t i
  · by_cases h : s j = .plus ∧ t j = .minus
    · exact (if_pos ho).trans (by rw [if_pos h, if_pos ⟨h.1, h.2, ho⟩])
    · exact (if_pos ho).trans (by rw [if_neg h, if_neg (fun v => h ⟨v.1, v.2.1⟩)])
  · rw [if_neg ho, if_neg (fun v => ho v.2.2)]

#print axioms certIndex_val
#print axioms entry_of_tripleRaising
end PC3072OfficialBridge
