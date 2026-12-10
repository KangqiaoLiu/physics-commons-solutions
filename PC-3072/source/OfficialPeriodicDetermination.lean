import OfficialCyclicCuts
import PeriodicDetermination

open PC003072
open scoped Matrix
namespace PC3072OfficialBridge
open PC3072WordReduction PC3072WordReduction.PeriodicSeam PC3072CyclicGeometry

theorem cutAmp_period {n : ℕ} (v : Config n → ℂ) (j : ℕ) (w : Word) :
    cutAmp v (j+n) w = cutAmp v j w := by
  by_cases h : w.length = n
  · simp only [cutAmp, dif_pos h]
    congr 1
    funext i
    have e : physical (j+n) w = physical j w := by
      simp [physical, h]
    unfold cutConfig readSite
    simp only [List.get_eq_getElem]
    congr 2
  · simp [cutAmp, h]

/-- Every labeled configuration is represented at the fixed cut 0. -/
theorem cutAmp_at_actual_configuration {n : ℕ} (v : Config n → ℂ) (s : Config n) :
    cutAmp v 0 (List.ofFn (letterSpin.symm ∘ s)) = v s := by
  let w := List.ofFn (letterSpin.symm ∘ s)
  have hw : w.length = n := by simp [w]
  change cutAmp v 0 w = v s
  rw [cutAmp, dif_pos hw]
  congr 1
  funext i
  have hi := readSite_position 0 w hw i
  have hip : position 0 i = i := Fin.ext (by simp [position, Nat.mod_eq_of_lt i.isLt])
  rw [hip] at hi
  unfold cutConfig
  rw [hi]
  simp [w, List.get_eq_getElem, List.getElem_ofFn, Function.comp_def]

/-- The selected periodic representatives detect every vector in the actual
official common kernel of the embedded three-site bulk projectors. -/
theorem official_periodic_detects_zero {n : ℕ} (hn : 4 ≤ n) (he : Even n)
    (v : Config n → ℂ) (hv : ∀ j : Fin n, embedBlock j bulkProjector *ᵥ v = 0)
    (hrep : ∀ p z : ℕ, p % 2 = 1 → p+z+1 = n → representative (cutAmp v) p z 0 = 0)
    (hplus : cutAmp v 0 (List.replicate n Letter.plus) = 0)
    (hz0 : singleZero (cutAmp v) n 0 = 0)
    (hz1 : singleZero (cutAmp v) n 1 = 0) :
    v = 0 := by
  have hn3 : 3 ≤ n := by omega
  have C := official_cyclicCuts hn3 v hv
  have hz := singleZero_determined_by_parities C hn3 hz0 hz1
  funext s
  rw [← cutAmp_at_actual_configuration v s]
  exact periodic_determined_from_sectors C hn he hrep 0 hplus hz
    (List.ofFn (letterSpin.symm ∘ s)) (by simp)

theorem official_one_zero_vanish_two_mod_four {n : ℕ} (hn : 4 ≤ n) (hmod : n % 4 = 2)
    (v : Config n → ℂ) (hv : ∀ j : Fin n, embedBlock j bulkProjector *ᵥ v = 0) (j : ℕ) :
    singleZero (cutAmp v) n j = 0 := by
  have hn3 : 3 ≤ n := by omega
  have C := official_cyclicCuts hn3 v hv
  apply singleZero_vanish_even_half_odd C hn3 (k := n/2) (by omega) (by omega)
  intro j'
  exact cutAmp_period v j' _
  
#print axioms official_periodic_detects_zero
#print axioms official_one_zero_vanish_two_mod_four
end PC3072OfficialBridge
