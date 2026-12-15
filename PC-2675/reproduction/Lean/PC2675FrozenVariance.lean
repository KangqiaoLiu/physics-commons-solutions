import PC2675NoiseL2
import PC2675TensorVariance
import PC2675FrozenFinite
import PC2675CutCardinality

open Filter MeasureTheory ProbabilityTheory Matrix
open PC2675Averaging PC2675Deletion PC2675Fluctuation PC2675ParityCore

namespace PC2675Deletion
noncomputable section

theorem scalarRootSquareBound_nonneg : 0 ≤ scalarRootSquareBound :=
  (variance_nonneg (affineRootLog 1 0) uniformReal).trans
    (affineRootLog_variance one_ne_zero 0)

theorem noise_finite_variance (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (δ : ℝ)
    (hδ : 0 < δ) : variance (logNoiseDet M δ) (productOnsites n) ≤
      (n:ℝ)*scalarRootSquareBound := by
  cases n with
  | zero =>
    have h0 : logNoiseDet M δ = fun _ => 0 := by
      funext v
      simp [logNoiseDet, Matrix.det_isEmpty, Real.log_one]
    rw [h0]
    rw [variance_eq_integral measurable_const.aemeasurable]
    simp
  | succ n =>
    simpa only [Nat.cast_succ] using variance_tensor_centers n (logNoiseDet M δ)
      scalarRootSquareBound (measurable_logNoiseDet M δ) (noise_finite_memLp _ M δ hδ)
      (fun i => ⟨onsiteCenter M i δ, measurable_onsiteCenter M i δ,
        (noise_center_budget M i δ hδ).1, (noise_center_budget M i δ hδ).2⟩)

#print axioms noise_finite_variance
end
end PC2675Deletion

namespace PC002675
noncomputable section

def frozenLog (a b L : ℕ) (E : ℂ) (δ : ℝ) (ω : Disorder) : ℝ :=
  Real.log ‖(finiteHamiltonian a b L δ ω - E • 1).det‖

theorem frozen_log_measureable (a b L : ℕ) (E : ℂ) (δ : ℝ) :
    Measurable (frozenLog a b L E δ) := by
  have h := (measurable_logNoiseDet (orderedCleanShift a b L E) δ).comp
    (measPres_volumeNoise a b L).measurable
  unfold frozenLog
  simpa only [Function.comp_def, logNoiseDet, orderedNoise_det_eq_frozen] using h

theorem frozen_log_memLp (a b L : ℕ) (E : ℂ) (δ : ℝ) (hδ : 0 < δ) :
    MemLp (frozenLog a b L E δ) 2 disorderLaw := by
  have h := (noise_finite_memLp _ (orderedCleanShift a b L E) δ hδ).comp_measurePreserving
    (measPres_volumeNoise a b L)
  unfold frozenLog
  simpa only [Function.comp_def, logNoiseDet, orderedNoise_det_eq_frozen] using h

theorem frozen_log_variance (a b L : ℕ) (E : ℂ) (δ : ℝ) (hδ : 0 < δ) :
    variance (frozenLog a b L E δ) disorderLaw ≤ ((domain a b L).card:ℝ)*scalarRootSquareBound := by
  have h := noise_finite_variance _ (orderedCleanShift a b L E) δ hδ
  rw [← (measPres_volumeNoise a b L).variance_fun_comp
    (measurable_logNoiseDet (orderedCleanShift a b L E) δ).aemeasurable] at h
  unfold frozenLog
  simpa only [logNoiseDet, orderedNoise_det_eq_frozen, VolumeSite, Fintype.card_coe] using h

theorem frozen_card_pos (a b L : ℕ) : 0 < (domain a b L).card :=
  Finset.card_pos.mpr ⟨(0,0), (mem_frozen_cut a b L (0,0)).mpr (by simp [cut]; constructor <;> positivity)⟩

theorem frozen_card_ge_quadratic (a b L : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ((L:ℝ)+1)^2 ≤ 4*((domain a b L).card:ℝ) := by
  by_cases hz : L=0
  · subst L
    have h : (1:ℝ) ≤ ((domain a b 0).card:ℝ) := by
      exact_mod_cast (show 1 ≤ (domain a b 0).card by exact frozen_card_pos a b 0)
    simp only [Nat.cast_zero, zero_add, one_pow]
    linarith only [h]
  · have hL' : 0 < L := Nat.pos_of_ne_zero hz
    have hL : (1:ℝ) ≤ L := by exact_mod_cast hL'
    have hA : L ≤ a*L := Nat.le_mul_of_pos_left L ha
    have hB0 : L ≤ b*L := Nat.le_mul_of_pos_left L hb
    have hB : L ≤ 2*(b*L)+1 := by omega
    have hN : (L:ℝ)^2 ≤ ((domain a b L).card:ℝ) := by
      have h := (Nat.mul_le_mul hA hB).trans (frozen_cut_card_lower a b L)
      rw [pow_two]
      exact_mod_cast h
    have hs : ((L:ℝ)+1)^2 ≤ (2*(L:ℝ))^2 := by
      gcongr
      linarith only [hL]
    nlinarith only [hs,hN]

def frozenLogPotential (a b L : ℕ) (E : ℂ) (δ : ℝ) (ω : Disorder) : ℝ :=
  (((domain a b L).card:ℝ)⁻¹)*frozenLog a b L E δ ω

theorem frozen_potential_memLp (a b L : ℕ) (E : ℂ) (δ : ℝ) (hδ : 0 < δ) :
    MemLp (frozenLogPotential a b L E δ) 2 disorderLaw :=
  (frozen_log_memLp a b L E δ hδ).const_mul _

theorem frozen_potential_variance (a b L : ℕ) (ha : 0 < a) (hb : 0 < b)
    (E : ℂ) (δ : ℝ) (hδ : 0 < δ) :
    variance (frozenLogPotential a b L E δ) disorderLaw ≤
      (4*scalarRootSquareBound)/((L:ℝ)+1)^2 := by
  let N := ((domain a b L).card : ℝ)
  let K := scalarRootSquareBound
  have hn : 0 < N := by
    change (0:ℝ) < ((domain a b L).card:ℝ)
    exact_mod_cast frozen_card_pos a b L
  have hK : 0 ≤ K := scalarRootSquareBound_nonneg
  unfold frozenLogPotential
  rw [variance_const_mul]
  change (N⁻¹)^2 * variance (frozenLog a b L E δ) disorderLaw ≤ 4*K/((L:ℝ)+1)^2
  calc
    _ ≤ (N⁻¹)^2*(N*K) := mul_le_mul_of_nonneg_left (frozen_log_variance a b L E δ hδ) (sq_nonneg _)
    _ = K/N := by field_simp [hn.ne']
    _ ≤ 4*K/((L:ℝ)+1)^2 := by
      apply (div_le_div_iff₀ hn (sq_pos_of_pos (by positivity))).2
      calc
        K*((L:ℝ)+1)^2 ≤ K*(4*N) := mul_le_mul_of_nonneg_left (frozen_card_ge_quadratic a b L ha hb) hK
        _ = 4*K*N := by ring

#print axioms frozen_log_variance
#print axioms frozen_potential_variance
end
end PC002675
