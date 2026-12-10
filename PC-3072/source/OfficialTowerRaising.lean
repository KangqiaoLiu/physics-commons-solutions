import OfficialTowerModes
import OfficialLocalRaising
import GaugeRaising

open PC003072 Matrix
namespace PC3072OfficialBridge
open PC3072IntegerMPS
noncomputable section

def lowerAt {n : ℕ} (s : Config n) (i : Fin n) : Config n :=
  Function.update s i .minus

theorem onsite_raise_mulVec {n : ℕ} (i : Fin n) (v : Config n → ℂ) (s : Config n) :
    (embedBlock i raiseSquared *ᵥ v) s = if s i = .plus then 2*v (lowerAt s i) else 0 := by
  classical
  rw [Matrix.mulVec, dotProduct]
  by_cases hs : s i = .plus
  · rw [if_pos hs, Finset.sum_eq_single (lowerAt s i)]
    · rw [onsite_raise_entry, if_pos]
      exact ⟨hs, by simp [lowerAt], fun j hj => by simp [lowerAt, Function.update_of_ne hj]⟩
    · intro t _ ht
      rw [onsite_raise_entry, if_neg, zero_mul]
      intro h
      apply ht
      funext j
      by_cases hj : j = i
      · subst j; simpa [lowerAt] using h.2.1
      · rw [lowerAt, Function.update_of_ne hj]
        exact (h.2.2 j hj).symm
    · simp
  · simp [onsite_raise_entry, hs]

theorem staggeredRaise_apply {n : ℕ} (v : Config n → ℂ) (s : Config n) :
    (staggeredRaise n *ᵥ v) s =
       ∑ i : Fin n, if s i = .plus then (2*(-1:ℂ)^i.val)*v (lowerAt s i) else 0 := by
  rw [staggeredRaise, Matrix.sum_mulVec, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [staggeredSite, Matrix.smul_mulVec, Pi.smul_apply, onsite_raise_mulVec]
  split_ifs <;> simp [smul_eq_mul] <;> ring

theorem wordOf_lowerAt {n : ℕ} (s : Config n) (i : Fin n) :
    wordOfConfig (lowerAt s i) = List.ofFn (flipToMinus (letterSpin.symm ∘ s) i) := by
  unfold wordOfConfig
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    simp [lowerAt, flipToMinus,letterSpin]
  · simp [lowerAt, flipToMinus,h, Function.update_of_ne h]

theorem letterCharge_cast (v : Spin) :
    (letterCharge (letterSpin.symm v) : ℂ) = spinZ v := by
  cases v <;> simp [letterSpin, letterCharge, spinZ]

theorem staggeredRaise_coherent {n : ℕ} (s : Config n) :
    (staggeredRaise n *ᵥ coherentTrace) s = -chainCharge s * coherentTrace s := by
  rw [staggeredRaise_apply]
  let f := letterSpin.symm ∘ s
  have h := congrArg (fun a : ℤ => (a : ℂ)) (trace_raising_sum true f)
  push_cast at h
  simp only [gaugeSign, if_true, Int.cast_one, one_mul] at h
  rw [show chainCharge s = (∑ i : Fin n, (letterCharge (f i) : ℂ)) by
    simp [chainCharge, f, letterCharge_cast]]
  change _ = -(∑ i : Fin n, (letterCharge (f i) : ℂ)) *
    (Matrix.trace (wordProduct true (List.ofFn f)) : ℤ)
  rw [← h]
  apply Finset.sum_congr rfl
  intro i _
  simp only [show (f i = PC3072WordReduction.Letter.plus) ↔ s i = .plus by cases hs : s i <;> simp [f, hs, letterSpin]]
  by_cases hs : s i = .plus
  · simp [hs, coherentTrace, wordOf_lowerAt, f]
  · simp [hs]

theorem charge_lowerAt {n : ℕ} (s : Config n) (i : Fin n) (hs : s i = .plus) :
    chainCharge (lowerAt s i) = chainCharge s - 2 := by
  classical
  unfold chainCharge
  let t : Finset (Fin n) := Finset.univ.erase i
  have he : (∑ j ∈ t, spinZ (lowerAt s i j)) = ∑ j ∈ t, spinZ (s j) := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [lowerAt, Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have h₁ := Finset.sum_erase_add
    (s := (Finset.univ : Finset (Fin n))) (f := fun j => spinZ (lowerAt s i j)) (Finset.mem_univ i)
  have h₂ := Finset.sum_erase_add
    (s := (Finset.univ : Finset (Fin n))) (f := fun j => spinZ (s j)) (Finset.mem_univ i)
  change (∑ j ∈ t, spinZ (lowerAt s i j)) + spinZ (lowerAt s i i) = _ at h₁
  rw [he, show lowerAt s i i = .minus by simp [lowerAt]] at h₁
  change (∑ j ∈ t, spinZ (s j)) + spinZ (s i) = _ at h₂
  rw [← h₁, ← h₂, hs]
  simp [spinZ]
  ring

theorem staggeredRaise_tower (n k : ℕ) :
    (staggeredRaise n).mulVecLin (towerMode n k).ofLp =
      (-2*((k+1 : ℕ):ℂ)) • (towerMode n (k+1)).ofLp := by
  ext s : 1
  change (staggeredRaise n *ᵥ weightPart (2*(k:ℂ)) coherentTrace) s =
    (-2*((k+1 : ℕ):ℂ)) * weightPart (2*((k+1 : ℕ):ℂ)) coherentTrace s
  have ht : (staggeredRaise n *ᵥ weightPart (2*(k:ℂ)) coherentTrace) s =
      if chainCharge s = 2*((k+1 : ℕ):ℂ) then (staggeredRaise n *ᵥ coherentTrace) s else 0 := by
    rw [staggeredRaise_apply, staggeredRaise_apply]
    by_cases hsc : chainCharge s = 2*((k+1 : ℕ):ℂ)
    · rw [if_pos hsc]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : s i = .plus
      · have he : chainCharge (lowerAt s i) = 2*(k:ℂ) := by
          rw [charge_lowerAt s i hi, hsc]
          push_cast
          ring
        simp [hi, weightPart, he]
      · simp [hi]
    · rw [if_neg hsc]
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : s i = .plus
      · have he : chainCharge (lowerAt s i) ≠ 2*(k:ℂ) := by
          rw [charge_lowerAt s i hi]
          intro hh
          apply hsc
          push_cast
          linear_combination hh
        simp [hi, weightPart, he]
      · simp [hi]
  rw [ht, weightPart]
  split_ifs with hs
  · rw [staggeredRaise_coherent, hs]
    ring
  · simp

#print axioms staggeredRaise_tower
end
end PC3072OfficialBridge
