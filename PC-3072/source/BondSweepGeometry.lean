import BondGate

open PC003072 Matrix
namespace PC3072OfficialBridge
open PC3072BlockTensor

/-- An interval [a,b) is still all minus; outside it the target word is filled. -/
def sweepFill {n : ℕ} (w : Config n) (a b : ℕ) : Config n :=
  fun i => if i.val < a ∨ b ≤ i.val then w i else .minus

theorem blockSite_nonwrap_val {n k : ℕ} (j : Fin n) (h : j.val+k ≤ n) (i : Fin k) :
    (blockSite j i).val = j.val+i.val := by
  exact Nat.mod_eq_of_lt (by have := i.isLt; omega)

theorem sweepFill_empty_exterior {n : ℕ} (w : Config n) :
    sweepFill w 0 n = fun _ => Spin.minus := by
  funext i
  simp [sweepFill, not_le.mpr i.isLt]

theorem sweepFill_pair_end {n : ℕ} (w : Config n) (a : ℕ)
    (hw : ∀ i : Fin n, i.val = a ∨ i.val = a+1 → w i = .minus) :
    sweepFill w a (a+2) = w := by
  funext i
  by_cases he : i.val < a ∨ a+2 ≤ i.val
  · simp [sweepFill, he]
  · have hi : i.val = a ∨ i.val = a+1 := by omega
    simp [sweepFill, he, hw i hi]

private theorem equal_outside_left {n : ℕ} (w : Config n)
    (a b : ℕ) (h : a+3 ≤ b) (hb : b ≤ n) (j : Fin n) (hj : j.val = a)
    (i : Outside (k := 3) j) :
    sweepFill w a b i.1 = sweepFill w (a+1) b i.1 := by
  have hn : j.val+3 ≤ n := by omega
  have hne : i.val.val ≠ a := by
    intro he
    apply i.property
    refine ⟨0,Fin.ext ?_⟩
    rw [blockSite_nonwrap_val j hn]
    simpa [hj] using he.symm
  have he : i.val.val < a ∨ b ≤ i.val.val ↔ i.val.val < a+1 ∨ b ≤ i.val.val := by omega
  simp only [sweepFill, he]

private theorem equal_outside_right {n : ℕ} (w : Config n)
    (a b : ℕ) (h : a+3 ≤ b) (hb : b ≤ n) (j : Fin n) (hj : j.val = b-3)
    (i : Outside (k := 3) j) :
    sweepFill w a b i.1 = sweepFill w a (b-1) i.1 := by
  have hn : j.val+3 ≤ n := by omega
  have hne : i.val.val ≠ b-1 := by
    intro he
    apply i.property
    refine ⟨2,Fin.ext ?_⟩
    rw [blockSite_nonwrap_val j hn]
    change j.val+2 = i.val.val
    omega
  have he : i.val.val < a ∨ b ≤ i.val.val ↔ i.val.val < a ∨ b-1 ≤ i.val.val := by omega
  simp only [sweepFill, he]

/-- A left step changes only the first coordinate of the current triple. -/
theorem left_sweep_coords {n : ℕ} (w : Config n)
    (a b : ℕ) (h : a+3 ≤ b) (hb : b ≤ n) (j : Fin n) (hj : j.val = a) :
    ∃ o : Outside (k := 3) j → Spin,
      coord (k := 3) j (by omega) (sweepFill w a b) = (![.minus,.minus,.minus], o) ∧
      coord (k := 3) j (by omega) (sweepFill w (a+1) b) = (![w j,.minus,.minus], o) := by
  have hn : j.val+3 ≤ n := by omega
  refine ⟨fun i => sweepFill w a b i.1, ?_, ?_⟩
  · apply Prod.ext
    · funext k
      change sweepFill w a b (blockSite j k) = (![.minus,.minus,.minus] : Config 3) k
      have hval := blockSite_nonwrap_val j hn k
      have hk := k.isLt
      have he : ¬((blockSite j k).val < a ∨ b ≤ (blockSite j k).val) := by omega
      unfold sweepFill
      rw [if_neg he]
      fin_cases k <;> rfl
    · rfl
  · apply Prod.ext
    · funext k
      change sweepFill w (a+1) b (blockSite j k) = (![w j,.minus,.minus] : Config 3) k
      fin_cases k
      · have hval := blockSite_nonwrap_val j hn (0 : Fin 3)
        have hi : blockSite (k := 3) j 0 = j := Fin.ext (by simpa using hval)
        simp [sweepFill, hi, hj]
      · have hval := blockSite_nonwrap_val j hn (1 : Fin 3)
        change (blockSite j (1 : Fin 3)).val = j.val + 1 at hval
        have he : ¬((blockSite j (1 : Fin 3)).val < a+1 ∨ b ≤ (blockSite j (1 : Fin 3)).val) := by omega
        change sweepFill w (a+1) b (blockSite j (1 : Fin 3)) = Spin.minus
        unfold sweepFill
        rw [if_neg he] <;> rfl
      · have hval := blockSite_nonwrap_val j hn (2 : Fin 3)
        change (blockSite j (2 : Fin 3)).val = j.val + 2 at hval
        have he : ¬((blockSite j (2 : Fin 3)).val < a+1 ∨ b ≤ (blockSite j (2 : Fin 3)).val) := by omega
        change sweepFill w (a+1) b (blockSite j (2 : Fin 3)) = Spin.minus
        unfold sweepFill
        rw [if_neg he] <;> rfl
    · funext i
      exact (equal_outside_left w a b h hb j hj i).symm

/-- A right step changes only the last coordinate of the current triple. -/
theorem right_sweep_coords {n : ℕ} (w : Config n)
    (a b : ℕ) (h : a+3 ≤ b) (hb : b ≤ n) (j : Fin n) (hj : j.val = b-3) :
    ∃ o : Outside (k := 3) j → Spin,
      coord (k := 3) j (by omega) (sweepFill w a b) = (![.minus,.minus,.minus], o) ∧
      coord (k := 3) j (by omega) (sweepFill w a (b-1)) =
        (![.minus,.minus,w (blockSite j (2 : Fin 3))], o) := by
  have hn : j.val+3 ≤ n := by omega
  refine ⟨fun i => sweepFill w a b i.1, ?_, ?_⟩
  · apply Prod.ext
    · funext k
      change sweepFill w a b (blockSite j k) = (![.minus,.minus,.minus] : Config 3) k
      have hval := blockSite_nonwrap_val j hn k
      have hk := k.isLt
      have he : ¬((blockSite j k).val < a ∨ b ≤ (blockSite j k).val) := by omega
      unfold sweepFill
      rw [if_neg he]
      fin_cases k <;> rfl
    · rfl
  · apply Prod.ext
    · funext k
      change sweepFill w a (b-1) (blockSite j k) =
        (![.minus,.minus,w (blockSite j (2 : Fin 3))] : Config 3) k
      fin_cases k
      · have hval := blockSite_nonwrap_val j hn (0 : Fin 3)
        change (blockSite j (0 : Fin 3)).val = j.val + 0 at hval
        have he : ¬((blockSite j (0 : Fin 3)).val < a ∨ b-1 ≤ (blockSite j (0 : Fin 3)).val) := by omega
        change sweepFill w a (b-1) (blockSite j (0 : Fin 3)) = Spin.minus
        unfold sweepFill
        rw [if_neg he] <;> rfl
      · have hval := blockSite_nonwrap_val j hn (1 : Fin 3)
        change (blockSite j (1 : Fin 3)).val = j.val + 1 at hval
        have he : ¬((blockSite j (1 : Fin 3)).val < a ∨ b-1 ≤ (blockSite j (1 : Fin 3)).val) := by omega
        change sweepFill w a (b-1) (blockSite j (1 : Fin 3)) = Spin.minus
        unfold sweepFill
        rw [if_neg he] <;> rfl
      · have hval := blockSite_nonwrap_val j hn (2 : Fin 3)
        change (blockSite j (2 : Fin 3)).val = j.val + 2 at hval
        have he : (blockSite j (2 : Fin 3)).val < a ∨ b-1 ≤ (blockSite j (2 : Fin 3)).val := by omega
        change sweepFill w a (b-1) (blockSite j (2 : Fin 3)) = w (blockSite j (2 : Fin 3))
        unfold sweepFill
        rw [if_pos he] <;> rfl
    · funext i
      exact (equal_outside_right w a b h hb j hj i).symm

#print axioms left_sweep_coords
#print axioms right_sweep_coords
end PC3072OfficialBridge
