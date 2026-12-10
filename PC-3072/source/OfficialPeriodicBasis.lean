import OfficialProbeCoordinates

open PC003072 Matrix
open scoped Matrix
namespace PC3072OfficialBridge
open PC3072CyclicGeometry PC3072WordReduction PC3072WordReduction.Letter
noncomputable section

def probeCharge (n : ℕ) (i : Probe n) : ℂ :=
  match i with
  | .inl k => 2 * (k.val : ℂ)
  | .inr a => if a.val = 0 then (n : ℂ) else (n : ℂ) - 1

theorem probe_length {n : ℕ} (he : Even n) (hn : 4 ≤ n) (i : Probe n) :
    (probeWord n i).2.length = n := by
  have hne : n = 2*(n/2) := by obtain ⟨a,ha⟩ := he; omega
  cases i with
  | inl k =>
    simp [probeWord]
    have hk := k.isLt
    omega
  | inr j =>
    by_cases h : j.val = 0 <;> simp [probeWord,h] <;> omega

theorem charge_allPlus (n : ℕ) : chainCharge (allPlus n) = (n : ℂ) := by
  simp [chainCharge,allPlus,spinZ]

theorem cutConfig_congr {n : ℕ} {P Q : ℕ × Word} (h : P = Q)
    (hl : P.2.length = n) (hr : Q.2.length = n) :
    cutConfig P.1 P.2 hl = cutConfig Q.1 Q.2 hr := by subst Q; rfl

theorem charge_probeConfig {n : ℕ} (he : Even n) (hn : 4 ≤ n) (i : Probe n) :
    chainCharge (cutConfig (probeWord n i).1 (probeWord n i).2 (probe_length he hn i)) = probeCharge n i := by
  cases i with
  | inl k =>
    let w := (probeWord n (.inl k)).2
    let hw := probe_length he hn (.inl k)
    have H : wordOfConfig (cutConfig 0 w hw) = w := by
      rw [wordOf_cutConfig]
      simp [physical]
    change chainCharge (cutConfig 0 w hw) = 2 * (k.val : ℂ)
    rw [word_charge,H]
    simp [w,probeWord,spinZ,letterSpin,Function.comp_def]
  | inr j =>
    by_cases h : j.val = 0
    · have hv : cutConfig (probeWord n (.inr j)).1 (probeWord n (.inr j)).2 (probe_length he hn (.inr j)) =
        allPlus n := by
          have hp : probeWord n (.inr j) = (0,List.replicate n plus) := by simp [probeWord,h]
          exact (cutConfig_congr hp _ (by simp)).trans (cutConfig_replicate_plus 0)
      rw [hv,charge_allPlus]
      simp [probeCharge,h]
    · have hv : cutConfig (probeWord n (.inr j)).1 (probeWord n (.inr j)).2 (probe_length he hn (.inr j)) =
        oneZeroConfig (cutSite (by omega : 0<n) (j.val-1)) := by
        have hp : probeWord n (.inr j) = (j.val-1,zero :: List.replicate (n-1) plus) := by
          simp [probeWord,h]
        exact (cutConfig_congr hp _ (by simp; omega)).trans (cutConfig_single_zero (by omega : 0<n) _)
      rw [hv,charge_oneZeroConfig]
      simp [probeCharge,h]

def plusMode (n : ℕ) : State n := WithLp.toLp 2 (Pi.single (allPlus n) 1)

theorem plusMode_totalZ (n : ℕ) :
    (totalZ n).toEuclideanLin (plusMode n) = (n:ℂ) • plusMode n := by
  apply weight_eigen_of_support
  intro s h
  have he : s = allPlus n := by
    by_contra hne
    exact h (by simp [Pi.single_apply,hne])
  rw [he]
  exact charge_allPlus n

theorem support_from_totalZ_eigen {n : ℕ} {v : State n} {q : ℂ}
    (h : (totalZ n).toEuclideanLin v = q • v) (s : Config n)
    (hneq : chainCharge s ≠ q) : v.ofLp s = 0 := by
  have he := congrArg (fun p : State n => p.ofLp s) h
  change (totalZ n *ᵥ v.ofLp) s = q * v.ofLp s at he
  rw [totalZ, Matrix.mulVec_diagonal] at he
  by_contra hv
  exact hneq (mul_right_cancel₀ hv he)

def probeMode (n : ℕ) (i : Probe n) : State n :=
  match i with
  | .inl k => towerMode n k
  | .inr a => if a.val = 0 then plusMode n else periodicZeroMode n (a.val = 2)

theorem probeMode_mem {n : ℕ} (he : Even n) (hn : 4 ≤ n) (i : Probe n) :
    (probeMode n i).ofLp ∈ periodicKernel n := by
  cases i with
  | inl k => exact (periodicKernel_as_common (by omega) _).mpr (towerMode_mem (by omega) he k)
  | inr a =>
    by_cases h : a.val = 0
    · simpa [probeMode,h,plusMode] using periodic_allPlus_mem (n:=n) (by omega)
    · have hm : n%4=0 := by
        have ha := a.isLt
        have hv : n%4 ≠ 2 := by
          intro e
          simp [extraCount,e] at ha
          omega
        obtain ⟨b,hb⟩ := he
        omega
      rw [probeMode,if_neg h]
      exact (periodicKernel_as_common (by omega) _).mpr (periodicZeroMode_mem hn hm _)

theorem probeMode_totalZ (n : ℕ) (i : Probe n) :
    (totalZ n).toEuclideanLin (probeMode n i) = probeCharge n i • probeMode n i := by
  cases i with
  | inl k => exact towerMode_totalZ n k
  | inr a =>
    by_cases h : a.val = 0
    · simpa [probeMode,probeCharge,h] using plusMode_totalZ n
    · simpa [probeMode,probeCharge,h] using periodicZeroMode_totalZ n (a.val = 2)

theorem probeMode_diag {n : ℕ} (he : Even n) (hn : 4 ≤ n) (i : Probe n) :
    cutAmp (probeMode n i).ofLp (probeWord n i).1 (probeWord n i).2 ≠ 0 := by
  cases i with
  | inl k => exact tower_representative_probe he k
  | inr a =>
    by_cases h : a.val = 0
    · simpa [probeMode,probeWord,plusMode,h] using (show
          cutAmp (Pi.single (allPlus n) 1) 0 (List.replicate n plus) ≠ 0 by rw [periodic_allPlus_eval]; exact one_ne_zero)
    · have ha := a.isLt
      have hb : a.val = 1 ∨ a.val = 2 := by
        have hh : extraCount n ≤ 3 := by unfold extraCount; split <;> decide
        omega
      rw [probeMode,if_neg h]
      simp only [probeWord,if_neg h]
      rw [periodic_oneZero_eval (by omega : 0<n),Nat.mod_eq_of_lt (by omega)]
      rcases hb with hb | hb <;> simp [phase4,hb]

def probeNatCharge (n : ℕ) (i : Probe n) : ℕ :=
  match i with
  | .inl k => 2*k.val
  | .inr a => if a.val=0 then n else n-1

theorem cast_probeNatCharge {n : ℕ} (hn : 4 ≤ n) (i : Probe n) :
    (probeNatCharge n i : ℂ) = probeCharge n i := by
  cases i with
  | inl k => simp [probeNatCharge,probeCharge]
  | inr a =>
    by_cases h : a.val = 0
    · simp [probeNatCharge,probeCharge,h]
    · simp [probeNatCharge,probeCharge,h, Nat.cast_sub (by omega : 1 ≤ n)]

theorem probeMode_offDiag {n : ℕ} (he : Even n) (hn : 4 ≤ n)
    (i j : Probe n) (hij : i ≠ j) :
    cutAmp (probeMode n i).ofLp (probeWord n j).1 (probeWord n j).2 = 0 := by
  by_cases h : probeCharge n i = probeCharge n j
  · have eqn : probeNatCharge n i = probeNatCharge n j := by
      exact_mod_cast (cast_probeNatCharge hn i).trans (h.trans (cast_probeNatCharge hn j).symm)
    have hne : n = 2*(n/2) := by obtain ⟨m,hm⟩ := he; omega
    rcases i with a | a <;> rcases j with b | b
    · simp only [probeNatCharge] at eqn
      exact (hij (congrArg Sum.inl (Fin.ext (by omega)))).elim
    · have ha := a.isLt
      by_cases hb : b.val=0 <;> simp [probeNatCharge,hb] at eqn <;> omega
    · have hb := b.isLt
      by_cases ha : a.val=0 <;> simp [probeNatCharge,ha] at eqn <;> omega
    · have hh : extraCount n ≤ 3 := by unfold extraCount; split <;> decide
      have ha := a.isLt
      have hb := b.isLt
      have hab : a.val ≠ b.val := fun e => hij (congrArg Sum.inr (Fin.ext e))
      have haz : a.val ≠ 0 := by
        intro e
        by_cases f : b.val=0
        · omega
        · simp [probeNatCharge,e,f] at eqn
          omega
      have hbz : b.val ≠ 0 := by
        intro e
        simp [probeNatCharge,haz,e] at eqn
        omega
      have ea : a.val = 1 ∨ a.val = 2 := by omega
      have eb : b.val = 1 ∨ b.val = 2 := by omega
      rw [probeMode,if_neg haz]
      simp only [probeWord,if_neg hbz]
      rw [periodic_oneZero_eval (by omega : 0<n),Nat.mod_eq_of_lt (by omega)]
      rcases ea with ea | ea <;> rcases eb with eb | eb
      · omega
      · simp [phase4,ea,eb]
      · simp [phase4,ea,eb]
      · omega
  · rw [cutAmp, dif_pos (probe_length he hn j)]
    apply support_from_totalZ_eigen (probeMode_totalZ n i)
    rw [charge_probeConfig he hn j]
    exact Ne.symm h

theorem official_periodic_modes_span {n : ℕ} (he : Even n) (hn : 4 ≤ n) :
    Submodule.span ℂ (Set.range (fun i : Probe n =>
      (⟨(probeMode n i).ofLp, probeMode_mem he hn i⟩ : periodicKernel n))) = ⊤ := by
  refine periodic_span_of_diagonal_probes hn he _ ?_ ?_
  · intro i
    change evalLabeledWord (probeWord n i) (probeMode n i).ofLp ≠ 0
    rw [evalLabeledWord_apply]
    exact probeMode_diag he hn i
  · intro i j hij
    change evalLabeledWord (probeWord n j) (probeMode n i).ofLp = 0
    rw [evalLabeledWord_apply]
    exact probeMode_offDiag he hn i j hij

#print axioms official_periodic_modes_span
end
end PC3072OfficialBridge
