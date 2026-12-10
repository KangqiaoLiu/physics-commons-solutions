import OfficialPeriodicStates
import OfficialChargeSymmetry
import OfficialOpenWeights

open PC003072 Matrix
open scoped Matrix
namespace PC3072OfficialBridge
open PC3072IntegerMPS PC3072CyclicGeometry PC3072WordReduction.Letter

noncomputable section

theorem periodicKernel_as_common {n : ℕ} (hn : 3 ≤ n) (x : State n) :
    x.ofLp ∈ periodicKernel n ↔ x ∈ officialCommonKernel .periodic n := by
  constructor
  · intro h
    apply (Submodule.mem_iInf (fun q : BondConstraint .periodic n =>
      LinearMap.ker (constraintOperator q).toEuclideanLin)).mpr
    intro q
    cases q with
    | bulk j hj =>
      apply LinearMap.mem_ker.mpr
      exact congrArg (WithLp.toLp 2) (periodicKernel_mem h j)
    | edge he h₂ j right hf => cases he
  · intro h
    apply (mem_periodicKernel_iff _).mpr
    intro j
    have he := commonKernel_annihilate h (.bulk j ⟨hn, fun h => by cases h⟩)
    exact congrArg WithLp.ofLp he

def towerMode (n k : ℕ) : State n :=
  WithLp.toLp 2 (weightPart (2 * (k : ℂ)) coherentTrace)

theorem towerMode_mem {n : ℕ} (hn : 3 ≤ n) (he : Even n) (k : ℕ) :
    towerMode n k ∈ officialCommonKernel .periodic n := by
  have hv : (WithLp.toLp 2 coherentTrace : State n) ∈ officialCommonKernel .periodic n :=
    (periodicKernel_as_common hn _).mp (periodic_coherent_mem hn he)
  exact commonKernel_weightPart hv (2*(k:ℂ))

theorem towerMode_totalZ (n k : ℕ) :
    (totalZ n).toEuclideanLin (towerMode n k) = (2*(k:ℂ)) • towerMode n k := by
  apply weight_eigen_of_support
  intro s h
  by_contra hq
  exact h (if_neg hq)

theorem tower_representative_probe {n : ℕ} (he : Even n) (k : Fin (n/2)) :
    cutAmp (towerMode n k).ofLp (probeWord n (.inl k)).1 (probeWord n (.inl k)).2 ≠ 0 := by
  let w := representative k.val (n/2-k.val-1)
  have hn : n = 2 * (n / 2) := by obtain ⟨a,ha⟩ := he; omega
  have hw : w.length = n := by
    rw [show w = representative k.val (n/2-k.val-1) by rfl, representative_length]
    have := k.isLt
    omega
  have hs : probeWord n (.inl k) = (0,w) := by
    have heq : n - (2*k.val+2) = 2*(n/2-k.val-1) := by have := k.isLt; omega
    simp [probeWord,w,representative,heq]
  rw [hs, cutAmp,dif_pos hw]
  have eword : wordOfConfig (cutConfig 0 w hw) = w := by
    rw [wordOf_cutConfig]
    simp [physical]
  have hc : chainCharge (cutConfig 0 w hw) = 2*(k.val : ℂ) := by
    rw [word_charge, eword]
    simp [w,representative,spinZ,letterSpin,Function.comp_def]
  change weightPart (2*(k.val:ℂ)) coherentTrace (cutConfig 0 w hw) ≠ 0
  rw [weightPart, if_pos hc]
  unfold coherentTrace
  rw [eword]
  exact_mod_cast representative_trace_ne_zero k.val (n/2-k.val-1)

#print axioms periodicKernel_as_common
#print axioms towerMode_mem
#print axioms towerMode_totalZ
#print axioms tower_representative_probe
end
end PC3072OfficialBridge
