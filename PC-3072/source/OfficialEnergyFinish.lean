import OfficialEnergyTail
import OfficialInitialEnergy

open PC003072 Matrix
namespace PC3072OfficialBridge
noncomputable section

theorem probe_weight_allowed {n : ℕ} (he : Even n) (hn : 4≤n) (i : Probe n) :
    probeNatCharge n i ≤ n ∧
      (probeNatCharge n i % 2 = 0 ∨ (n%4=0 ∧ probeNatCharge n i = n-1)) := by
  have hev : n%2=0 := by obtain ⟨l,hl⟩ := he; omega
  cases i with
  | inl k =>
    have := k.isLt
    simp [probeNatCharge]
    omega
  | inr j =>
    by_cases hj : j.val=0
    · simp [probeNatCharge,hj,hev]
    · have hh : n%4 ≠ 2 := by
        intro e
        have ht := j.isLt
        simp [extraCount,e] at ht
        omega
      simp [probeNatCharge,hj]
      omega

set_option maxHeartbeats 1200000 in
theorem official_periodic_target {n r : ℕ} (he : Even n) (hn : 4≤n) (hr : 0<r) (hrn : r≤n)
    (hsize : 4*(2*r+1)*(r+4)≤n)
    {H : Operator n} (hH : H.IsHermitian) (hLoc : IsLocal .periodic r H)
    (hLift : H ∈ liftedAlgebra .periodic n) :
    ∃ (c : ℝ) (K : Operator n), K.IsHermitian ∧ IsLocal .periodic r K ∧
        K ∈ bondAlgebra .periodic n ∧ H = (c : ℂ) • totalZ n + K := by
  obtain ⟨D,hD⟩ := choose_real_deficit_energies hH hLift
  let E (k : ℕ) := D (n-2*k)
  have hE (k : ℕ) : H.toEuclideanLin (towerMode n k) = (E k : ℂ) • towerMode n k := by
    by_cases hk : 2*k ≤ n
    · have hq : (totalZ n).toEuclideanLin (towerMode n k) = (((2*k : ℕ):ℂ)) • towerMode n k := by
        rw [towerMode_totalZ]
        push_cast
        rfl
      exact energy_charge_of_deficit hD (2*k) hk (towerMode_mem (by omega) he k) hq
    · rw [above_tower_charge_zero (by omega), map_zero, smul_zero]
  have hI := official_initial_tower_affine he (by omega) hr hrn hsize hLoc E hE
  let N := if n%4=0 then n/2 else n/2-1
  have hev : n%2=0 := by obtain ⟨l,hl⟩ := he; omega
  have hnz (k : ℕ) (hk : k≤N) : (towerMode n k).ofLp ≠ 0 := by
    apply periodic_tower_vec_ne he hn k
    unfold N at hk
    split at hk <;> omega
  have htail := official_tower_affine_to hr hrn hH hLoc hLift E hE N hnz
    (E 0) (E 1-E 0) (fun k hk _ => hI k (by omega))
  obtain ⟨hm, hX⟩ := official_extra_energies_of_uniform he hn hr hrn hsize hLoc D hD
  let G (m : ℕ) : ℂ := D (n-m)
  have htm (k : ℕ) (hk : 2*k≤n) (hk' : n%4=0 ∨ 2*k<n) :
      G (2*k) = (E 0 : ℂ) + ((E 1-E 0 : ℝ):ℂ)*(k:ℂ) := by
    have hp : k ≤ N := by
      unfold N
      split <;> omega
    change (E k : ℂ) = (E 0 : ℂ) + ((E 1-E 0 : ℝ):ℂ)*(k:ℂ)
    exact_mod_cast htail k hp
  have hgm (h4 : n%4=0) : G (n-1)=(G n+G (n-2))/2 := by
    dsimp [G]
    rw [show n-(n-1)=1 by omega,Nat.sub_self,show n-(n-2)=2 by omega]
    exact_mod_cast hm h4
  have hgX (h4 : n%4=2) : G n=2*G (n-2)-G (n-4) := by
    dsimp [G]
    rw [Nat.sub_self,show n-(n-2)=2 by omega,show n-(n-4)=4 by omega]
    exact_mod_cast hX h4
  refine official_periodic_target_from_mode_energies he hn hr hrn hH hLoc (E 0) ((E 1-E 0)/2) ?_
  intro i
  let m := probeNatCharge n i
  obtain ⟨hp,hq⟩ := probe_weight_allowed he hn i
  have henergy : G m=(E 0:ℂ)+(((E 1-E 0 : ℝ):ℂ)/2)*(m:ℂ) :=
    PC3072Energy.periodic_energy_affine G n m (E 0) ((E 1-E 0 : ℝ):ℂ)
      hev hn hp hq htm hgm hgX
  have hpc : (m:ℂ) = probeCharge n i := cast_probeNatCharge hn i
  have hmem : probeMode n i ∈ officialCommonKernel .periodic n :=
    (periodicKernel_as_common (by omega) _).mp (probeMode_mem he hn i)
  have hw : (totalZ n).toEuclideanLin (probeMode n i) = (m:ℂ) • probeMode n i := by
    rw [hpc]; exact probeMode_totalZ n i
  calc
    _ = G m • probeMode n i := energy_charge_of_deficit hD m hp hmem hw
    _ = _ := by rw [henergy,hpc]; push_cast; rfl

#print axioms official_periodic_target
end
end PC3072OfficialBridge
