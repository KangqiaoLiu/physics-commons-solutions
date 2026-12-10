import OfficialCutWindow

open PC003072
namespace PC3072OfficialBridge
open PC3072CyclicGeometry PC3072WordReduction
noncomputable section

def configOfWord {k : ℕ} (u : Word) (h : u.length = k) : Config k :=
  fun j => letterSpin (u.get ⟨j.val, h.symm ▸ j.isLt⟩)

theorem wordOf_configOfWord {k : ℕ} (u : Word) (h : u.length = k) :
    wordOfConfig (configOfWord u h) = u := by
  apply List.ext_get
  · simp [h]
  · intro i hi hu
    simp [wordOfConfig, configOfWord, List.get_eq_getElem]

theorem configOf_wordOfConfig {k : ℕ} (s : Config k) :
    configOfWord (wordOfConfig s) (wordOfConfig_length s) = s := by
  funext i
  simp [wordOfConfig, configOfWord, List.get_eq_getElem]

theorem cutConfig_append_rotation {n : ℕ} (j : ℕ) (u v : Word)
    (hu : (u++v).length = n) (hv : (v++u).length = n) :
    cutConfig j (u++v) hu = cutConfig (j+u.length) (v++u) hv := by
  funext i
  exact congrArg letterSpin (readSite_append_cut j u v hu hv i)

theorem cutAmp_coherent_true {n : ℕ} (he : Even n) (hn : 0 < n)
    (j : ℕ) (hj : j < n) (hparity : Even j) (w : Word) (hw : w.length = n) :
    cutAmp (coherentTrace (n:=n)) j w =
      ((Matrix.trace (PC3072IntegerMPS.wordProduct true w) : ℤ) : ℂ) := by
  have hphase (p : Bool) (m : ℕ) :
      PC3072IntegerMPS.phaseAfter p (2*m) = p := by
    induction m generalizing p with
    | zero => rfl
    | succ m ih =>
      rw [show 2*(m+1) = (2*m+1)+1 by omega]
      simpa only [PC3072IntegerMPS.phaseAfter, Bool.not_not] using ih p
  obtain ⟨d,hd⟩ := hparity
  have hp : PC3072IntegerMPS.phaseAfter true j = true := by
    rw [show j = 2*d by omega, hphase]
  let k : Fin n := ⟨j,hj⟩
  rw [cutAmp, dif_pos hw]
  change coherentTrace (cutConfig k.val w hw) = _
  rw [coherent_at_cut he k w hw]
  change _ = _
  rw [show k.val = j by rfl, hp]

end
end PC3072OfficialBridge
