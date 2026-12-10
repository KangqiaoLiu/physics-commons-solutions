import OfficialWindowWords
import EnergySpacing

open PC003072 Matrix
namespace PC3072OfficialBridge
open PC3072Energy PC3072WordReduction PC3072IntegerMPS
open scoped Matrix
noncomputable section

theorem cutConfig_words_eq {n : ℕ} (j : ℕ) {u v : Word}
    (hu : u.length = n) (hv : v.length = n) (h : u=v) :
    cutConfig j u hu = cutConfig j v hv := by
  subst v
  rfl

/-- Every official summand at a cut equals the explicit normalized coherent
row after replacing its ordered physical window in place. The coordinate
cut may be any even site, while the local window itself may cross zero. -/
theorem official_coherent_row_split {n r : ℕ}
    (he : Even n) (hn : 0 < n) (hr : r ≤ n) (j : ℕ) (hj : j<n) (hp : Even j)
    (pre mid suf : Word) (hl : mid.length = r)
    (h : (pre ++ (mid ++ suf)).length = n) (M : Operator r) :
    ((embedBlock (cutSite hn (j+pre.length)) M *ᵥ coherentTrace)
      (cutConfig j (pre ++ (mid ++ suf)) h)) /
      coherentTrace (cutConfig j (pre ++ (mid ++ suf)) h) =
    ∑ t : Config r, M (configOfWord mid hl) t *
      (((Matrix.trace (wordProduct true (pre ++ (wordOfConfig t ++ suf))) : ℤ) : ℂ) /
        ((Matrix.trace (wordProduct true (pre ++ (mid ++ suf))) : ℤ) : ℂ)) := by
  let s := configOfWord mid hl
  have hmid : wordOfConfig s = mid := wordOf_configOfWord mid hl
  have hrot : (wordOfConfig s ++ (suf ++ pre)).length = n := by
    rw [hmid]
    simpa [List.length_append, Nat.add_comm, Nat.add_left_comm] using h
  have hcfg : cutConfig j (pre ++ (mid ++ suf)) h =
    cutConfig (j+pre.length) (wordOfConfig s ++ (suf ++ pre)) hrot := by
    have hrot' : ((mid ++ suf) ++ pre).length = n := by
      simpa [List.length_append, Nat.add_comm, Nat.add_left_comm] using h
    have hh := cutConfig_append_rotation j pre (mid++suf) h hrot'
    rw [hh]
    exact cutConfig_words_eq (j+pre.length) hrot' hrot (by simp [hmid,List.append_assoc])
  have hA (t : Config r) :
      cutAmp (coherentTrace (n:=n)) (j+pre.length) (wordOfConfig t ++ (suf++pre)) =
        ((Matrix.trace (wordProduct true (pre ++ (wordOfConfig t++suf))) : ℤ) : ℂ) := by
    rw [← List.append_assoc, ← cutAmp_rotate (coherentTrace (n:=n)) j pre (wordOfConfig t++suf)]
    apply cutAmp_coherent_true he hn j hj hp
    simp only [List.length_append, wordOfConfig_length] at h ⊢
    omega
  have hh := normalized_word_row_at_cut hn hr (j+pre.length) M (coherentTrace (n:=n)) s (suf++pre) hrot
  have hd : cutAmp (coherentTrace (n:=n)) (j+pre.length) (wordOfConfig s ++ (suf++pre)) =
      coherentTrace (cutConfig j (pre ++ (mid ++ suf)) h) := by
    rw [cutAmp, dif_pos hrot, ← hcfg]
  calc
    _ = ((embedBlock (cutSite hn (j+pre.length)) M *ᵥ coherentTrace)
      (cutConfig (j+pre.length) (wordOfConfig s ++ (suf++pre)) hrot)) /
      cutAmp coherentTrace (j+pre.length) (wordOfConfig s ++ (suf++pre)) := by rw [hd, ← hcfg]
    _ = _ := by rw [hh]; simp_rw [hA]; simp only [hmid,s]

theorem wordOfConfig_injective (r : ℕ) :
    Function.Injective (wordOfConfig (n:=r)) := by
  intro s t e
  have ee := congrArg (fun w : {w : Word // w.length = r} => configOfWord w.val w.property)
    (Subtype.ext e :
      (⟨wordOfConfig s, wordOfConfig_length s⟩ : {w : Word // w.length = r}) =
        ⟨wordOfConfig t, wordOfConfig_length t⟩)
  simpa only [configOf_wordOfConfig] using ee

def wordColumns (r : ℕ) : Finset Word :=
  Finset.univ.map ⟨wordOfConfig, wordOfConfig_injective r⟩

def wordEntry {r : ℕ} (M : Operator r) (a b : Word) : ℂ :=
  if ha : a.length=r then if hb : b.length=r then
    M (configOfWord a ha) (configOfWord b hb) else 0 else 0

theorem wordColumns_width {r : ℕ} {v : Word} (hv : v ∈ wordColumns r) : v.length = r := by
  obtain ⟨s,_,rfl⟩ := Finset.mem_map.mp hv
  exact wordOfConfig_length s

theorem official_coherent_fullRow {n r : ℕ}
    (he : Even n) (hn : 0 < n) (hr : r ≤ n) (j offset : ℕ)
    (hj : j < n) (hp : Even j) (u w : Word)
    (hl : (u++w).length = n) (hf : offset+r ≤ n) (M : Operator r) :
    ((embedBlock (cutSite hn (j+offset)) M *ᵥ coherentTrace) (cutConfig j (u++w) hl)) /
      coherentTrace (cutConfig j (u++w) hl) =
    fullRow u w offset r (wordColumns r) (wordEntry M) := by
  let x := u++w
  let p := x.take offset
  let m := (x.drop offset).take r
  let s := x.drop (offset+r)
  have hpL : p.length = offset := by
    simp [p, List.length_take, Nat.min_eq_left (by change offset ≤ x.length; rw [show x.length = n from hl]; omega)]
  have hmL : m.length = r := by
    have ht : r ≤ (x.drop offset).length := by rw [List.length_drop, show x.length = n from hl]; omega
    change ((x.drop offset).take r).length = r
    rw [List.length_take, Nat.min_eq_left ht]
  have hpms : p ++ (m++s) = x := by
    dsimp [p,m,s]
    rw [show x.drop (offset+r) = (x.drop offset).drop r by rw [List.drop_drop]]
    rw [List.take_append_drop, List.take_append_drop]
  have hL : (p++(m++s)).length = n := by rwa [hpms]
  have hcfg : cutConfig j (p++(m++s)) hL = cutConfig j (u++w) hl := by
    exact cutConfig_words_eq j hL hl hpms
  have hrow := official_coherent_row_split he hn hr j hj hp p m s hmL hL M
  rw [hcfg,hpL] at hrow
  rw [hrow, fullRow]
  simp only [wordColumns,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro t _
  simp only [Function.Embedding.coeFn_mk]
  have hM : wordEntry M (((u++w).drop offset).take r) (wordOfConfig t) =
      M (configOfWord m hmL) t := by
    change wordEntry M m (wordOfConfig t) = _
    simp [wordEntry,hmL,configOf_wordOfConfig]
  rw [hM,hpms]
  simp [p,s,x,replace,List.append_assoc]

end
end PC3072OfficialBridge
