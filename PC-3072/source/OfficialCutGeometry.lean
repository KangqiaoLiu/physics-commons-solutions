import OfficialPatterns
import CyclicWordGeometry
import PeriodicRepresentatives

open PC003072
open scoped Matrix
namespace PC3072OfficialBridge
open PC3072BlockTensor PC3072CyclicGeometry PC3072WordReduction
noncomputable section

def letterSpin : Letter ≃ Spin where
  toFun
    | .plus => .plus
    | .zero => .zero
    | .minus => .minus
  invFun
    | .plus => .plus
    | .zero => .zero
    | .minus => .minus
  left_inv a := by cases a <;> rfl
  right_inv a := by cases a <;> rfl

def tripleWord (s : Config 3) : Word := List.ofFn (letterSpin.symm ∘ s)

@[simp] theorem tripleWord_length (s : Config 3) : (tripleWord s).length = 3 := by
  simp [tripleWord]

def cutSite {n : ℕ} (hn : 0 < n) (j : ℕ) : Fin n := ⟨j % n, Nat.mod_lt _ hn⟩

def cutConfig {n : ℕ} (j : ℕ) (w : Word) (h : w.length = n) : Config n :=
  fun i => letterSpin (readSite j w h i)

/-- Amplitudes, extended by zero on words of the wrong size. -/
def cutAmp {n : ℕ} (v : Config n → ℂ) (j : ℕ) (w : Word) : ℂ :=
  if h : w.length = n then v (cutConfig j w h) else 0

theorem cutAmp_rotate {n : ℕ} (v : Config n → ℂ) (j : ℕ) (a b : Word) :
    cutAmp v j (a ++ b) = cutAmp v (j + a.length) (b ++ a) := by
  by_cases h : (a ++ b).length = n
  · have h' : (b ++ a).length = n := by simpa [Nat.add_comm] using h
    rw [cutAmp, dif_pos h, cutAmp, dif_pos h']
    congr 1
    funext i
    unfold cutConfig
    rw [readSite_append_cut]
  · have h' : ¬ (b ++ a).length = n := by simpa [Nat.add_comm] using h
    simp only [cutAmp, dif_neg h, dif_neg h']

theorem cutBlockSite {n : ℕ} (hn : 0 < n) (j : ℕ) (k : Fin 3) (hk : k.val < n) :
    blockSite (cutSite hn j) k = position j ⟨k.val,hk⟩ :=
  Fin.ext (Nat.mod_add_mod _ _ _)

theorem front_loc {n : ℕ} (hn : 3 ≤ n) (j : ℕ) (s : Config 3) (w : Word)
    (h : (tripleWord s ++ w).length = n) (k : Fin 3) :
    cutConfig j (tripleWord s ++ w) h (blockSite (cutSite (by omega) j) k) = s k := by
  rw [cutBlockSite _ _ _ (by omega : k.val < n)]
  have hk : k.val < (tripleWord s).length := by simp
  unfold cutConfig
  rw [readSite_front j (tripleWord s) w h (⟨k.val,hk⟩ : Fin (tripleWord s).length)]
  fin_cases k <;> simp [tripleWord, List.get_eq_getElem]

theorem front_outside {n : ℕ} (hn : 3 ≤ n) (j : ℕ) (s t : Config 3) (w : Word)
    (hs : (tripleWord s ++ w).length = n) (ht : (tripleWord t ++ w).length = n)
    (i : Outside (k := 3) (cutSite (by omega : 0 < n) j)) :
    cutConfig j (tripleWord s ++ w) hs i.val =
      cutConfig j (tripleWord t ++ w) ht i.val := by
  unfold cutConfig
  apply congrArg letterSpin
  apply readSite_same_exterior j (tripleWord s) (tripleWord t) w hs ht i.val
  intro k hk he
  have hk' : k.val < 3 := by simpa using hk
  have hsite : blockSite (cutSite (by omega : 0 < n) j) (⟨k.val,hk'⟩ : Fin 3) = position j k :=
    cutBlockSite _ _ _ k.isLt
  exact i.property ⟨⟨k.val,hk'⟩, hsite.trans he.symm⟩

theorem front_fiber {n : ℕ} (hn : 3 ≤ n) (j : ℕ) (v : Config n → ℂ)
    (w : Word) (hw : 3 + w.length = n) :
    ∃ o : Outside (k := 3) (cutSite (by omega : 0 < n) j) → Spin,
      ∀ s : Config 3,
        fiber (cutSite (by omega : 0 < n) j) hn v o s =
          cutAmp v j (tripleWord s ++ w) := by
  let st : Config 3 := fun _ => .plus
  let et := coord (k := 3) (cutSite (by omega : 0 < n) j) hn
  let ht : (tripleWord st ++ w).length = n := by simpa using hw
  let o : Outside (k := 3) (cutSite (by omega : 0 < n) j) → Spin :=
    fun i => cutConfig j (tripleWord st ++ w) ht i.val
  refine ⟨o, ?_⟩
  intro s
  have hs : (tripleWord s ++ w).length = n := by simpa using hw
  let y := cutConfig j (tripleWord s ++ w) hs
  have he : et y = (s,o) := by
    apply Prod.ext
    · funext k
      exact front_loc hn j s w hs k
    · funext i
      exact front_outside hn j s st w hs ht i
  have hy : et.symm (s,o) = y := et.symm_apply_eq.mpr he.symm
  rw [cutAmp, dif_pos hs]
  exact congrArg v hy

/-- All the explicit official tests in word coordinates at a movable cut. -/
theorem official_front_cut_tests {n : ℕ} (hn : 3 ≤ n) (v : Config n → ℂ)
    (hv : ∀ j : Fin n, embedBlock j bulkProjector *ᵥ v = 0)
    (j : ℕ) (w : Word) (i : Fin 25) :
    ((testPattern i).map fun (s,c) => (c : ℂ) * cutAmp v j (tripleWord s ++ w)).sum = 0 := by
  by_cases hw : 3 + w.length = n
  · obtain ⟨o,ho⟩ := front_fiber hn j v w hw
    have e := official_bulk_pattern _ hn v (hv _) o i
    simp_rw [ho] at e
    exact e
  · simp [cutAmp, hw]

#print axioms cutAmp_rotate
#print axioms official_front_cut_tests
end
end PC3072OfficialBridge
