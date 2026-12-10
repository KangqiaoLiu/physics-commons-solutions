import OfficialCoherentTrace
import OfficialNormalizedRow

open PC003072 Matrix
namespace PC3072OfficialBridge
open PC3072BlockTensor PC3072CyclicGeometry PC3072WordReduction
noncomputable section

@[simp] theorem wordOfConfig_length {k : ℕ} (t : Config k) :
    (wordOfConfig t).length = k := by simp [wordOfConfig]

theorem window_inside_at_cut {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (j : ℕ) (s : Config k) (suffix : Word)
    (hs : (wordOfConfig s ++ suffix).length = n) :
    (coord (cutSite hn j) hk (cutConfig j (wordOfConfig s ++ suffix) hs)).1 = s := by
  funext i
  change cutConfig j (wordOfConfig s ++ suffix) hs (blockSite (cutSite hn j) i) = s i
  have hpos : blockSite (cutSite hn j) i = position j (⟨i.val,by omega⟩ : Fin n) :=
    Fin.ext (Nat.mod_add_mod _ _ _)
  rw [hpos]
  unfold cutConfig
  rw [readSite_front j (wordOfConfig s) suffix hs
    ⟨i.val, by simpa only [wordOfConfig_length] using i.isLt⟩]
  simp [wordOfConfig, List.get_eq_getElem]

theorem window_outside_at_cut {n k : ℕ} (hn : 0 < n)
    (j : ℕ) (s t : Config k) (suffix : Word)
    (hs : (wordOfConfig s ++ suffix).length = n) (ht : (wordOfConfig t ++ suffix).length = n)
    (i : Outside (k:=k) (cutSite hn j)) :
    cutConfig j (wordOfConfig s ++ suffix) hs i.val =
      cutConfig j (wordOfConfig t ++ suffix) ht i.val := by
  unfold cutConfig
  apply congrArg letterSpin
  apply readSite_same_exterior
  intro a ha he
  have ha' : a.val < k := by simpa only [wordOfConfig_length] using ha
  have hpos : blockSite (cutSite hn j) (⟨a.val,ha'⟩ : Fin k) = position j a :=
    Fin.ext (Nat.mod_add_mod _ _ _)
  exact i.property ⟨⟨a.val,ha'⟩, hpos.trans he.symm⟩

theorem replace_at_cut {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (j : ℕ) (s t : Config k) (suffix : Word)
    (hs : (wordOfConfig s ++ suffix).length = n) (ht : (wordOfConfig t ++ suffix).length = n) :
    (coord (cutSite hn j) hk).symm (t,
      (coord (cutSite hn j) hk (cutConfig j (wordOfConfig s ++ suffix) hs)).2) =
      cutConfig j (wordOfConfig t ++ suffix) ht := by
  apply (coord (cutSite hn j) hk).injective
  rw [Equiv.apply_symm_apply]
  symm
  apply Prod.ext
  · exact window_inside_at_cut hn hk j t suffix ht
  · funext i
    exact (window_outside_at_cut hn j s t suffix hs ht i).symm

/-- Normalized physical row at a word whose local window is at the start
of the moving cut. Large-k and seam cases use the same coordinate identity. -/
theorem normalized_word_row_at_cut {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) (j : ℕ)
    (M : Operator k) (v : Config n → ℂ)
    (s : Config k) (suffix : Word) (hs : (wordOfConfig s ++ suffix).length = n) :
    ((embedBlock (cutSite hn j) M *ᵥ v) (cutConfig j (wordOfConfig s ++ suffix) hs)) /
      cutAmp v j (wordOfConfig s ++ suffix) =
    ∑ t : Config k, M s t *
      (cutAmp v j (wordOfConfig t ++ suffix) / cutAmp v j (wordOfConfig s ++ suffix)) := by
  conv_lhs => rw [cutAmp, dif_pos hs]
  rw [normalized_official_block_row _ hk]
  apply Finset.sum_congr rfl
  intro t _
  have ht : (wordOfConfig t ++ suffix).length = n := by simpa using hs
  rw [window_inside_at_cut hn hk, replace_at_cut hn hk j s t suffix hs ht,
    cutAmp, dif_pos ht, cutAmp, dif_pos hs]

#print axioms normalized_word_row_at_cut
end
end PC3072OfficialBridge
