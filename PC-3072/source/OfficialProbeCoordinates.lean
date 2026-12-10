import OfficialOneZeroModes
import OfficialProbeSpan

open PC003072 Matrix
open scoped Matrix
namespace PC3072OfficialBridge
open PC3072CyclicGeometry PC3072WordReduction PC3072WordReduction.Letter

noncomputable section

theorem cutConfig_replicate_plus {n : ℕ} (j : ℕ) :
    cutConfig j (List.replicate n plus) (by simp) = allPlus n := by
  funext i
  obtain ⟨k,rfl⟩ := position_surjective j i
  unfold cutConfig
  rw [readSite_position]
  simp [allPlus, List.get_eq_getElem, letterSpin]

theorem cutConfig_single_zero {n : ℕ} (hn : 0 < n) (j : ℕ) :
    cutConfig j (zero :: List.replicate (n-1) plus) (by simp; omega) =
      oneZeroConfig (cutSite hn j) := by
  funext i
  obtain ⟨k,rfl⟩ := position_surjective j i
  unfold cutConfig
  rw [readSite_position]
  have hzero : position j k = cutSite hn j ↔ k.val = 0 := by
    constructor
    · intro h
      have e : (j+k.val)%n = j%n := congrArg Fin.val h
      have hb : j%n < n := Nat.mod_lt _ hn
      have hk := k.isLt
      rw [← Nat.mod_add_mod] at e
      by_cases h' : j%n+k.val < n
      · rw [Nat.mod_eq_of_lt h'] at e
        omega
      · rw [Nat.mod_eq_sub_mod (by omega : n ≤ j%n+k.val),
          Nat.mod_eq_of_lt (by omega : j%n+k.val-n<n)] at e
        omega
    · intro h
      apply Fin.ext
      change (j+k.val)%n = j%n
      simp [h]
  by_cases hk : k.val = 0
  · simp [oneZeroConfig,hzero.mpr hk,List.get_eq_getElem,hk,letterSpin]
  · have hh : 0 < k.val := Nat.pos_of_ne_zero hk
    simp [oneZeroConfig,show position j k ≠ cutSite hn j from fun h => hk (hzero.mp h),
      List.get_eq_getElem,List.getElem_cons_succ,letterSpin, List.getElem_cons, hk]

theorem periodic_allPlus_eval {n : ℕ} :
    cutAmp (Pi.single (allPlus n) 1) 0 (List.replicate n plus) = 1 := by
  classical
  rw [cutAmp, dif_pos (by simp), cutConfig_replicate_plus]
  exact Pi.single_eq_same _ _

theorem periodic_oneZero_eval {n : ℕ} (hn : 0 < n) (j : ℕ) (p : Bool) :
    cutAmp (periodicZeroMode n p).ofLp j (zero :: List.replicate (n-1) plus) =
      phase4 p (j % n) := by
  rw [cutAmp, dif_pos (by simp; omega), cutConfig_single_zero hn]
  exact oneZeroWave_at_site _ _

#print axioms periodic_allPlus_eval
#print axioms periodic_oneZero_eval
end
end PC3072OfficialBridge
