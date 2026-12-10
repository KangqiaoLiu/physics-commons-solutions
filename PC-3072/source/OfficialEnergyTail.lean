import OfficialExtraModes
import OfficialTowerAffine

open PC003072 Matrix
open scoped Matrix
namespace PC3072OfficialBridge
noncomputable section

theorem periodic_top_coherent_ne {n : ℕ} (hn : 4 ≤ n) (hm : n%4=0) :
    coherentTrace (allPlus n) ≠ 0 := by
  classical
  let S : Finset (Fin n) := ∅
  have hs : PC3072OfficialExtra.cfg .plus .zero S = allPlus n := by
    funext i; simp [PC3072OfficialExtra.cfg,S,allPlus]
  have hscan : PC3072OfficialExtra.scan (PC3072OfficialExtra.bits .plus .zero
      (PC3072OfficialExtra.cfg .plus .zero S)) 0 n = [] := by
    apply PC3072OfficialExtra.scan_none
    intro i _ hi
    have he := PC3072OfficialExtra.bits_cfg .plus .zero (by decide) S i (by omega)
    have hh : PC3072OfficialExtra.bits .plus .zero (PC3072OfficialExtra.cfg .plus .zero S) i ≠ true := by
      intro hh
      have hm := he.mp hh
      simpa [S] using hm
    simpa using hh
  have hd : PC3072Energy.defectTrace [] (decide (n%4=2)) ≠ 0 := by
    rw [show decide (n%4=2) = false by simp [hm]]
    decide
  have h := PC3072OfficialExtra.raw_nonzero .plus .zero (by decide) S [] hscan (by omega) (by decide) hd
  rw [hs] at h
  rw [← extra_raw_matches]
  exact_mod_cast h

theorem periodic_tower_vec_ne {n : ℕ} (he : Even n) (hn : 4 ≤ n) (k : ℕ)
    (hk : k < n/2 ∨ k = n/2 ∧ n%4=0) :
    (towerMode n k).ofLp ≠ 0 := by
  rcases hk with hj | ⟨hk,hm⟩
  · intro h
    have hprobe := tower_representative_probe he (⟨k,hj⟩ : Fin (n/2))
    change cutAmp (towerMode n k).ofLp _ _ ≠ 0 at hprobe
    rw [h,cutAmp] at hprobe
    split at hprobe <;> simp_all
  · subst k
    intro hh
    have hq : chainCharge (allPlus n) = 2*((n/2:ℕ):ℂ) := by
      rw [charge_allPlus]
      exact_mod_cast (show n=2*(n/2) by obtain ⟨l,hl⟩:=he; omega)
    have h := congrFun hh (allPlus n)
    change weightPart (2*((n/2:ℕ):ℂ)) coherentTrace (allPlus n) = 0 at h
    rw [weightPart, if_pos hq] at h
    exact periodic_top_coherent_ne hn hm h

theorem choose_real_deficit_energies {n : ℕ} {H : Operator n} (hH : H.IsHermitian)
    (hLift : H ∈ liftedAlgebra .periodic n) :
    ∃ D : ℕ → ℝ, ∀ (k : ℕ) (v : State n), v ∈ officialCommonKernel .periodic n →
      (totalZ n).toEuclideanLin v = ((n:ℂ)-(k:ℂ)) • v →
      H.toEuclideanLin v = (D k : ℂ) • v := by
  classical
  choose D hD using fun k : ℕ => uniform_real_on_charge hH hLift ((n:ℂ)-(k:ℂ))
  exact ⟨D,hD⟩

theorem energy_charge_of_deficit {n : ℕ} {H : Operator n}
    {D : ℕ → ℝ}
    (hD : ∀ (k : ℕ) (v : State n), v ∈ officialCommonKernel .periodic n →
      (totalZ n).toEuclideanLin v = ((n:ℂ)-(k:ℂ)) • v →
      H.toEuclideanLin v = (D k : ℂ) • v)
    (m : ℕ) (hm : m ≤ n) {v : State n}
    (hv : v ∈ officialCommonKernel .periodic n)
    (hq : (totalZ n).toEuclideanLin v = (m:ℂ) • v) :
    H.toEuclideanLin v = (D (n-m) : ℂ) • v := by
  apply hD (n-m) v hv
  rw [hq,Nat.cast_sub hm]
  congr 1
  ring

theorem above_tower_charge_zero {n k : ℕ} (h : n < 2*k) : towerMode n k = 0 := by
  apply WithLp.ofLp_injective 2
  funext s
  change weightPart (2*(k:ℂ)) coherentTrace s = 0
  have hch := extra_grade_to_charge s
  rw [weightPart]
  split
  next hh =>
    have hsum : (n:ℂ) = ((PC3072OfficialExtra.grade .plus .zero s:ℕ):ℂ)+((2*k:ℕ):ℂ) := by
      push_cast
      linear_combination hh-hch
    have hh' : n = PC3072OfficialExtra.grade .plus .zero s + 2*k := by exact_mod_cast hsum
    omega
  next => rfl

#print axioms periodic_tower_vec_ne
#print axioms choose_real_deficit_energies
end
end PC3072OfficialBridge
