import OfficialExtraEnergy
import OfficialPeriodicConclusion

open PC003072 Matrix
namespace PC3072OfficialBridge
open PC3072WordReduction PC3072IntegerMPS
open scoped Matrix
noncomputable section

local notation "PX" => Spin.plus
local notation "ZX" => Spin.zero

theorem extra_slice_ofFn {A : Type*} (f : ℕ → A) (a k : ℕ) :
    PC3072OfficialExtra.slice f a k = List.ofFn (fun i : Fin k => f (a+i.val)) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [PC3072OfficialExtra.slice, List.ofFn_succ, ih]
    congr 1
    apply congrArg List.ofFn
    funext i
    congr 1
    simp [Fin.val_succ]
    omega

theorem extra_word_matches {n : ℕ} (s : Config n) :
    PC3072OfficialExtra.word PX ZX s = wordOfConfig s := by
  unfold PC3072OfficialExtra.word wordOfConfig
  rw [extra_slice_ofFn]
  congr 1
  funext i
  simp only [zero_add, PC3072OfficialExtra.readSpin, dif_pos i.isLt, Function.comp_apply]
  cases s i <;> rfl

theorem extra_raw_matches {n : ℕ} (s : Config n) :
    (PC3072OfficialExtra.rawAmp PX ZX s : ℂ) = coherentTrace s := by
  rw [PC3072OfficialExtra.rawAmp, extra_word_matches]
  rfl

theorem extra_grade_to_charge {n : ℕ} (s : Config n) :
    chainCharge s = (n : ℂ) - (PC3072OfficialExtra.grade PX ZX s : ℂ) := by
  apply PC3072OfficialExtra.magnetic_grade PX ZX (by decide) rfl rfl
  intro x hx hz
  cases x <;> simp_all [spinZ]

theorem extra_tower_matches {n d k : ℕ} (h : n = d + 2*k) :
    PC3072OfficialExtra.towerState (n:=n) PX ZX d = towerMode n k := by
  apply WithLp.ofLp_injective 2
  funext s
  change (if PC3072OfficialExtra.grade PX ZX s = d then
    (PC3072OfficialExtra.rawAmp PX ZX s : ℂ) else 0) =
    if chainCharge s = 2*(k:ℂ) then coherentTrace s else 0
  have hn : (n : ℂ) = (d : ℂ) + 2*(k:ℂ) := by exact_mod_cast h
  have eq : chainCharge s = 2*(k:ℂ) ↔ PC3072OfficialExtra.grade PX ZX s = d := by
    rw [extra_grade_to_charge, hn]
    constructor
    · intro hh
      have hh' : (PC3072OfficialExtra.grade PX ZX s : ℂ) = (d:ℂ) := by linear_combination -hh
      exact_mod_cast hh'
    · intro hh
      rw [hh]; ring
  simp only [eq, extra_raw_matches]

theorem extra_full_matches (n : ℕ) :
    PC3072OfficialExtra.fullState (n:=n) PX = plusMode n := by
  apply WithLp.ofLp_injective 2
  funext s
  classical
  change (if s = PC3072OfficialExtra.allPlus PX then 1 else 0) = (Pi.single (allPlus n) (1:ℂ) : Config n → ℂ) s
  have he : PC3072OfficialExtra.allPlus (n:=n) PX = allPlus n := rfl
  rw [he]
  by_cases h : s = allPlus n <;> simp [h, Pi.single_apply]

theorem extra_one_zero_cfg {n : ℕ} (i : Fin n) :
    PC3072OfficialExtra.cfg PX ZX {i} = oneZeroConfig i := by
  funext j
  simp [PC3072OfficialExtra.cfg, oneZeroConfig]

theorem extra_wave_matches (n q : ℕ) (hq : q < 2) :
    PC3072OfficialExtra.waveState (n:=n) PX ZX q =
      (if q=0 then (-1 : ℂ) else 1) • periodicZeroMode n (decide (q=0)) := by
  apply WithLp.ofLp_injective 2
  funext s
  let amp (i : Fin n) := phase4 (decide (q=0)) i.val
  change PC3072OfficialExtra.wave PX ZX q s =
    (if q=0 then (-1 : ℂ) else 1) * oneZeroWave amp s
  by_cases he : ∃ i : Fin n, s = oneZeroConfig i
  · obtain ⟨i,rfl⟩ := he
    rw [← extra_one_zero_cfg i, PC3072OfficialExtra.wave_cfg PX ZX (by decide),
      extra_one_zero_cfg, oneZeroWave_at_site]
    have eq : q = 0 ∨ q = 1 := by omega
    have hr : i.val%4 = 0 ∨ i.val%4 = 1 ∨ i.val%4 = 2 ∨ i.val%4 = 3 := by omega
    have hp : (i.val+1)%4 = (i.val%4+1)%4 := by omega
    have h2 : (i.val+1)%2 = (i.val%4+1)%2 := by omega
    rcases eq with eq|eq <;> rcases hr with hh|hh|hh|hh <;>
      norm_num [eq,hh,hp,h2,PC3072Energy.cosine, PC3072OfficialExtra.pos, amp, phase4]
  · have hw : oneZeroWave amp s = 0 := by
      by_contra hn
      exact he (oneZeroWave_support _ _ hn)
    have hg : PC3072OfficialExtra.grade PX ZX s ≠ 1 := by
      intro h
      obtain ⟨i, hi⟩ := PC3072OfficialExtra.grade_one PX ZX (by decide) s h
      exact he ⟨i,hi.trans (extra_one_zero_cfg i)⟩
    simp [PC3072OfficialExtra.wave,hg,hw]

theorem extra_wave_mulVec_eigen {n : ℕ} {H : Operator n} {E : ℂ}
    (h : ∀ b : Bool, H.toEuclideanLin (periodicZeroMode n b) = E • periodicZeroMode n b)
    (q : ℕ) (hq : q < 2) :
    H.mulVec (PC3072OfficialExtra.waveState (n:=n) PX ZX q).ofLp =
      E • (PC3072OfficialExtra.waveState (n:=n) PX ZX q).ofLp := by
  have hh : H.toEuclideanLin (PC3072OfficialExtra.waveState (n:=n) PX ZX q) =
      E • PC3072OfficialExtra.waveState (n:=n) PX ZX q := by
    rw [extra_wave_matches n q hq, map_smul, h, smul_smul, smul_smul, mul_comm]
  exact congrArg (fun w : State n => w.ofLp) hh

set_option maxHeartbeats 1000000 in
theorem official_extra_energies_of_uniform {n r : ℕ}
    (he : Even n) (hn : 4 ≤ n) (hr : 1 ≤ r) (hrn : r ≤ n)
    (hL : 4*(2*r+1)*(r+4) ≤ n)
    {H : Operator n} (hLoc : IsLocal .periodic r H)
    (D : ℕ → ℝ)
    (hD : ∀ (k : ℕ) (v : State n), v ∈ officialCommonKernel .periodic n →
      (totalZ n).toEuclideanLin v = ((n:ℂ)-(k:ℂ)) • v →
      H.toEuclideanLin v = (D k : ℂ) • v) :
    (n % 4 = 0 → D 1 = (D 0+D 2)/2) ∧
    (n % 4 = 2 → D 0 = 2*D 2-D 4) := by
  have hF : ∀ v : State n, v = plusMode n →
      H.mulVec v.ofLp = (D 0 : ℂ) • v.ofLp := by
    intro v hv
    subst v
    have hx : plusMode n ∈ officialCommonKernel .periodic n :=
      (periodicKernel_as_common (by omega) _).mp (periodic_allPlus_mem (n:=n) (by omega))
    have hq : (totalZ n).toEuclideanLin (plusMode n) = ((n:ℂ)-((0:ℕ):ℂ)) • plusMode n :=
      by simpa using plusMode_totalZ n
    exact congrArg (fun w : State n => w.ofLp) (hD 0 _ hx hq)
  have hT (d k : ℕ) (hk : n = d+2*k) :
      H.mulVec (PC3072OfficialExtra.towerState (n:=n) PX ZX d).ofLp =
        (D d : ℂ) • (PC3072OfficialExtra.towerState (n:=n) PX ZX d).ofLp := by
    rw [extra_tower_matches hk]
    have hq : (totalZ n).toEuclideanLin (towerMode n k) = ((n:ℂ)-(d:ℂ)) • towerMode n k := by
      rw [towerMode_totalZ]
      have hk' : (n : ℂ) = (d : ℂ)+2*(k:ℂ) := by exact_mod_cast hk
      rw [hk']
      congr 1
      ring
    exact congrArg (fun w : State n => w.ofLp)
      (hD d _ (towerMode_mem (by omega) he k) hq)
  have hn2 : n = 2*(n/2) := by obtain ⟨j,hj⟩ := he; omega
  have htwo := hT 2 (n/2-1) (by omega)
  constructor
  · intro hm
    have hW (b : Bool) := hD 1 (periodicZeroMode n b) (periodicZeroMode_mem hn hm b)
      (by simpa using periodicZeroMode_totalZ n b)
    have h := PC3072OfficialExtra.official_extra_midpoint_state PX ZX (by decide) hr hrn
      hL hm H hLoc (D 0 : ℂ) (D 1 : ℂ) (D 2 : ℂ)
      (hF _ (extra_full_matches n)) (extra_wave_mulVec_eigen hW) htwo
    exact_mod_cast h
  · intro hm
    have hfour := hT 4 (n/2-2) (by omega)
    have h := PC3072OfficialExtra.official_extra_extrapolation_state PX ZX (by decide) hr hrn
      hL hm H hLoc (D 0 : ℂ) (D 2 : ℂ) (D 4 : ℂ) (hF _ (extra_full_matches n)) htwo hfour
    exact_mod_cast h

#print axioms official_extra_energies_of_uniform
end
end PC3072OfficialBridge
