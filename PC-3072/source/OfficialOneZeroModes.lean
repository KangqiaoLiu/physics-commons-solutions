import OfficialOneZero
import OfficialTowerModes

open PC003072 Matrix
open scoped Matrix
namespace PC3072OfficialBridge
noncomputable section

def phase4 (p : Bool) (i : ℕ) : ℂ :=
  if i%4 = (if p then 1 else 0) then 1 else
    if i%4 = (if p then 3 else 2) then -1 else 0

theorem phase4_antiperiodic (p : Bool) (i : ℕ) :
    phase4 p (i+2) = - phase4 p i := by
  have e : i%4=0 ∨ i%4=1 ∨ i%4=2 ∨ i%4=3 := by omega
  rcases e with e | e | e | e <;> cases p <;>
    have h : (i+2)%4 = (i%4+2)%4 := by omega
  all_goals simp [phase4,h,e]

theorem phase4_site_antiperiodic {n : ℕ} (hn : 4 ≤ n) (hm : n%4 = 0)
    (p : Bool) (j : Fin n) :
    phase4 p (blockSite j (0 : Fin 3)).val = -phase4 p (blockSite j (2 : Fin 3)).val := by
  have h0 : (blockSite j (0 : Fin 3)).val = j.val := by
    simp [blockSite, Nat.mod_eq_of_lt j.isLt]
  have h2 : (blockSite j (2 : Fin 3)).val % 4 = (j.val+2)%4 := by
    change ((j.val+2)%n)%4 = (j.val+2)%4
    have hdiv : 4 ∣ n := Nat.dvd_of_mod_eq_zero hm
    exact Nat.mod_mod_of_dvd _ hdiv
  have h := phase4_antiperiodic p j.val
  have he : phase4 p (blockSite j (2 : Fin 3)).val = phase4 p (j.val+2) := by simp [phase4,h2]
  rw [h0,he,h,neg_neg]

def periodicZeroMode (n : ℕ) (p : Bool) : State n :=
  WithLp.toLp 2 (oneZeroWave fun i : Fin n => phase4 p i.val)

theorem periodicZeroMode_mem {n : ℕ} (hn : 4 ≤ n) (hm : n%4 = 0) (p : Bool) :
    periodicZeroMode n p ∈ officialCommonKernel .periodic n := by
  apply (periodicKernel_as_common (by omega) _).mp
  exact periodic_oneZero_mem (by omega) _ (phase4_site_antiperiodic hn hm p)

theorem oneZeroConfig_inj {n : ℕ} : Function.Injective (oneZeroConfig (n:=n)) := by
  intro i j h
  by_contra hn
  have e := congrFun h i
  simp [oneZeroConfig,hn] at e

theorem oneZeroWave_at_site {n : ℕ} (c : Fin n → ℂ) (i : Fin n) :
    oneZeroWave c (oneZeroConfig i) = c i := by
  classical
  simp only [oneZeroWave, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, oneZeroConfig_inj.eq_iff]
  simp [mul_ite]

theorem charge_oneZeroConfig {n : ℕ} (i : Fin n) :
    chainCharge (oneZeroConfig i) = (n:ℂ)-1 := by
  unfold chainCharge
  have e (j : Fin n) : spinZ (oneZeroConfig i j) = (1:ℂ) - if j=i then 1 else 0 := by
    by_cases h : j=i <;> simp [oneZeroConfig,spinZ,h]
  simp_rw [e]
  simp [Finset.sum_sub_distrib]

theorem oneZeroWave_support {n : ℕ} (c : Fin n → ℂ) (s : Config n)
    (h : oneZeroWave c s ≠ 0) : ∃ i : Fin n, s = oneZeroConfig i := by
  by_contra! hn
  apply h
  classical
  simp only [oneZeroWave,Finset.sum_apply,Pi.smul_apply,Pi.single_apply,hn,if_false,smul_zero,Finset.sum_const_zero]

theorem periodicZeroMode_totalZ (n : ℕ) (p : Bool) :
    (totalZ n).toEuclideanLin (periodicZeroMode n p) = ((n:ℂ)-1) • periodicZeroMode n p := by
  apply weight_eigen_of_support
  intro s hs
  obtain ⟨i,rfl⟩ := oneZeroWave_support _ _ hs
  exact charge_oneZeroConfig i

#print axioms periodicZeroMode_mem
#print axioms oneZeroWave_at_site
#print axioms periodicZeroMode_totalZ
end
end PC3072OfficialBridge
