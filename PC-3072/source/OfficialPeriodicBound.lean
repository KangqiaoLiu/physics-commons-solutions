import OfficialPeriodicDetermination

open PC003072 Matrix
open scoped Matrix
namespace PC3072OfficialBridge
open PC3072WordReduction PC3072WordReduction.PeriodicSeam

/-- The official periodic bulk common kernel. -/
noncomputable def periodicKernel (n : ℕ) : Submodule ℂ (Config n → ℂ) :=
  ⨅ j : Fin n, LinearMap.ker (embedBlock j bulkProjector).mulVecLin

theorem periodicKernel_mem {n : ℕ} {v : Config n → ℂ} (h : v ∈ periodicKernel n)
    (j : Fin n) : embedBlock j bulkProjector *ᵥ v = 0 :=
  LinearMap.mem_ker.mp
    ((iInf_le (fun j : Fin n => LinearMap.ker (embedBlock j bulkProjector).mulVecLin) j) h)

def extraCount (n : ℕ) : ℕ := if n % 4 = 2 then 1 else 3
abbrev Probe (n : ℕ) := Sum (Fin (n/2)) (Fin (extraCount n))

def probeWord (n : ℕ) : Probe n → ℕ × Word
  | .inl k => (0,List.replicate (2*k.val+1) Letter.plus ++
      Letter.minus :: List.replicate (n-(2*k.val+2)) Letter.zero)
  | .inr i =>
    if i.val = 0 then (0,List.replicate n Letter.plus)
    else (i.val-1,Letter.zero :: List.replicate (n-1) Letter.plus)

noncomputable def evalLabeledWord {n : ℕ} (q : ℕ × Word) : (Config n → ℂ) →ₗ[ℂ] ℂ :=
  if h : q.2.length = n then
    LinearMap.proj (cutConfig q.1 q.2 h)
  else 0

theorem evalLabeledWord_apply {n : ℕ} (q : ℕ × Word) (v : Config n → ℂ) :
    evalLabeledWord q v = cutAmp v q.1 q.2 := by
  simp only [evalLabeledWord, cutAmp]
  split <;> rfl

noncomputable def representativeEval (n : ℕ) : periodicKernel n →ₗ[ℂ] (Probe n → ℂ) :=
  LinearMap.pi fun i => (evalLabeledWord (probeWord n i)).comp (periodicKernel n).subtype

theorem representativeEval_injective {n : ℕ} (hn : 4 ≤ n) (he : Even n) :
    Function.Injective (representativeEval n) := by
  apply (LinearMap.ker_eq_bot).mp
  rw [LinearMap.ker_eq_bot']
  intro u hu
  let v : Config n → ℂ := u.val
  have hv := periodicKernel_mem u.property
  have ep (i : Probe n) : cutAmp v (probeWord n i).1 (probeWord n i).2 = 0 := by
    rw [← evalLabeledWord_apply]
    exact congrFun hu i
  have hrep (p z : ℕ) (hodd : p % 2 = 1) (hlen : p+z+1 = n) :
      representative (cutAmp v) p z 0 = 0 := by
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = 2*k+1 := ⟨p/2, by omega⟩
    have hk : k < n/2 := by omega
    have hz : n-(2*k+2) = z := by omega
    simpa [probeWord, representative, hz] using ep (.inl ⟨k,hk⟩)
  have h0 : 0 < extraCount n := by simp [extraCount]; split <;> decide
  have hplus : cutAmp v 0 (List.replicate n Letter.plus) = 0 := by
    simpa [probeWord] using ep (.inr ⟨0,h0⟩)
  have hz (j : ℕ) (hj : j ≤ 1) : singleZero (cutAmp v) n j = 0 := by
    by_cases hmod : n % 4 = 2
    · exact official_one_zero_vanish_two_mod_four hn hmod v hv j
    · have hj' : j+1 < extraCount n := by simp [extraCount, hmod]; omega
      simpa [probeWord, singleZero] using ep (.inr ⟨j+1,hj'⟩)
  exact Subtype.ext (official_periodic_detects_zero hn he v hv hrep hplus
    (hz 0 (by decide)) (hz 1 (by decide)))

/-- Exact analytical upper bound, proved in Lean for every allowed size. -/
theorem official_periodic_finrank_le {n : ℕ} (hn : 4 ≤ n) (he : Even n) :
    Module.finrank ℂ (periodicKernel n) ≤ n/2 + (if n%4 = 2 then 1 else 3) := by
  have h := LinearMap.finrank_le_finrank_of_injective (representativeEval_injective hn he)
  have e : Fintype.card (Probe n) = n/2 + extraCount n := by
    change Fintype.card (Sum (Fin (n/2)) (Fin (extraCount n))) = _
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  rw [Module.finrank_fintype_fun_eq_card, e] at h
  exact h

#print axioms representativeEval_injective
#print axioms official_periodic_finrank_le
end PC3072OfficialBridge
