import PC2675BlochLaw
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace PC2675Zero
noncomputable section

def unitOpenVolume : Measure ℝ := volume.restrict (Ico 0 1)

instance : IsProbabilityMeasure unitOpenVolume where
  measure_univ := by rw [unitOpenVolume, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]

def sineGridPoint (n : ℕ) (j : Fin (n+1)) : ℝ := ((j.val:ℝ)+1)/((n:ℝ)+2)

def sineGridQuantile (n : ℕ) (x : ℝ) : ℝ := ((⌊((n:ℝ)+1)*x⌋₊:ℕ)+1:ℝ)/((n:ℝ)+2)

theorem sineGridQuantile_measurable (n : ℕ) : Measurable (sineGridQuantile n) := by
  unfold sineGridQuantile
  fun_prop

def sineGridCell (n : ℕ) (j : Fin (n+1)) : Set ℝ :=
  Ico ((j.val:ℝ)/((n:ℝ)+1)) (((j.val:ℝ)+1)/((n:ℝ)+1))

theorem sineGridCell_subset (n : ℕ) (j : Fin (n+1)) :
    sineGridCell n j ⊆ Ico (0:ℝ) 1 := by
  rintro x ⟨hl,hu⟩
  have hp : 0 < (n:ℝ)+1 := by positivity
  have hJ : (j.val:ℝ)+1 ≤ (n:ℝ)+1 := by
    have hj : j.val≤n := by omega
    exact_mod_cast Nat.succ_le_succ hj
  exact ⟨(div_nonneg (Nat.cast_nonneg _) hp.le).trans hl,
    hu.trans_le ((div_le_iff₀ hp).2 (by simpa only [one_mul] using hJ))⟩

theorem sineGridCell_measure (n : ℕ) (j : Fin (n+1)) :
    unitOpenVolume (sineGridCell n j) = ENNReal.ofReal (1/((n:ℝ)+1)) := by
  have hm : MeasurableSet (sineGridCell n j) := measurableSet_Ico
  rw [unitOpenVolume, Measure.restrict_apply hm,
    inter_eq_left.mpr (sineGridCell_subset n j), sineGridCell, Real.volume_Ico]
  congr 1
  ring

theorem exists_mem_sineGridCell (n : ℕ) {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    ∃ j : Fin (n+1), x ∈ sineGridCell n j := by
  let m := (n:ℝ)+1
  have hm : 0 < m := by dsimp [m]; positivity
  have hNon : 0 ≤ m*x := mul_nonneg hm.le hx.1
  have hFloor : ⌊m*x⌋₊ < n+1 := (Nat.floor_lt hNon).2 (by
    simpa [m] using mul_lt_mul_of_pos_left hx.2 hm)
  let j : Fin (n+1) := ⟨⌊m*x⌋₊,hFloor⟩
  refine ⟨j,?_⟩
  change (j.val:ℝ)/m ≤ x ∧ x < ((j.val:ℝ)+1)/m
  exact ⟨(div_le_iff₀ hm).2 (by simpa only [mul_comm x m] using Nat.floor_le hNon),
    (lt_div_iff₀ hm).2 (by simpa only [mul_comm x m] using Nat.lt_floor_add_one (m*x))⟩

theorem floor_eq_of_mem_sineGridCell (n : ℕ) (j : Fin (n+1)) {x : ℝ}
    (hx : x ∈ sineGridCell n j) :
    ⌊((n:ℝ)+1)*x⌋₊ = j.val := by
  let m := (n:ℝ)+1
  have hm : 0 < m := by dsimp [m]; positivity
  have hx' := sineGridCell_subset n j hx
  apply (Nat.floor_eq_iff (mul_nonneg hm.le hx'.1)).2
  change (j.val:ℝ) ≤ m*x ∧ m*x < (j.val:ℝ)+1
  exact ⟨by have h := (div_le_iff₀ hm).1 hx.1; simpa only [mul_comm x m] using h,
    by have h := (lt_div_iff₀ hm).1 hx.2; simpa only [mul_comm x m] using h⟩

theorem sineGridQuantile_eq_of_mem (n : ℕ) (j : Fin (n+1)) {x : ℝ}
    (hx : x ∈ sineGridCell n j) : sineGridQuantile n x = sineGridPoint n j := by
  simp only [sineGridQuantile,sineGridPoint,floor_eq_of_mem_sineGridCell n j hx]

theorem sineGridCell_unique (n : ℕ) {i j : Fin (n+1)} {x : ℝ}
    (hi : x ∈ sineGridCell n i) (hj : x ∈ sineGridCell n j) : i=j :=
  Fin.ext ((floor_eq_of_mem_sineGridCell n i hi).symm.trans (floor_eq_of_mem_sineGridCell n j hj))

theorem integral_quantile_eq_grid_sum (n : ℕ) (f : ℝ → ℝ) :
    (∫ x, f (sineGridQuantile n x) ∂unitOpenVolume) =
      (∑ j : Fin (n+1), f (sineGridPoint n j))/((n:ℝ)+1) := by
  let h := fun j : Fin (n+1) => (sineGridCell n j).indicator (fun _ => f (sineGridPoint n j))
  have hInt (j : Fin (n+1)) : Integrable (h j) unitOpenVolume :=
    (integrable_const _).indicator measurableSet_Ico
  have he : (fun x => f (sineGridQuantile n x)) =ᵐ[unitOpenVolume]
      (fun x => ∑ j, h j x) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ico 0 1) measurableSet_Ico]
      with x hx
    obtain ⟨j,hj⟩ := exists_mem_sineGridCell n hx
    rw [sineGridQuantile_eq_of_mem n j hj, Finset.sum_eq_single j]
    · simp only [h, indicator_of_mem hj]
    · intro k _ hk
      apply indicator_of_notMem
      exact fun hh => hk (sineGridCell_unique n hh hj)
    · simp
  rw [integral_congr_ae he, integral_finsetSum Finset.univ (fun j _ => hInt j)]
  have hj (j : Fin (n+1)) : (∫ x, h j x ∂unitOpenVolume) =
      f (sineGridPoint n j)/((n:ℝ)+1) := by
    have hm : MeasurableSet (sineGridCell n j) := measurableSet_Ico
    simp only [h, integral_indicator hm, integral_const, measureReal_restrict_apply MeasurableSet.univ,
      univ_inter, measureReal_def, sineGridCell_measure, ENNReal.toReal_ofReal (by positivity : 0 ≤ 1/((n:ℝ)+1)),
      smul_eq_mul]
    ring
  simp_rw [hj, Finset.sum_div]

theorem sineGridQuantile_tendsto {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    Tendsto (fun n => sineGridQuantile n x) atTop (𝓝 x) := by
  let e := fun n : ℕ => 1/((n:ℝ)+2)
  have he : Tendsto e atTop (𝓝 0) := (tendsto_one_div_add_atTop_nhds_zero_nat.comp
    (StrictMono.tendsto_atTop (by intro a b h; exact Nat.succ_lt_succ h : StrictMono Nat.succ))).congr
    (fun n => by simp [e,Nat.cast_succ,add_assoc] <;> ring)
  have hSmall (n : ℕ) : ‖sineGridQuantile n x-x‖ ≤ e n := by
    let m := (n:ℝ)+1
    have hm : 0 < m := by dsimp [m]; positivity
    have hmx : 0 ≤ m*x := mul_nonneg hm.le hx.1
    have hl := Nat.lt_floor_add_one (m*x)
    have hu := Nat.floor_le hmx
    change ‖((⌊m*x⌋₊:ℝ)+1)/((n:ℝ)+2)-x‖ ≤ 1/((n:ℝ)+2)
    rw [Real.norm_eq_abs]
    have hd : (0:ℝ)<(n:ℝ)+2 := by positivity
    have heq : (n:ℝ)+2=m+1 := by dsimp [m]; ring
    rw [heq]
    refine abs_le.mpr ⟨?_,?_⟩
    · apply le_sub_iff_add_le.2
      have hp : 0 < m+1 := by positivity
      calc
        -(1/(m+1))+x = (-1+x*(m+1))/(m+1) := by field_simp [hp.ne']
        _ ≤ _ := (div_le_div_iff_of_pos_right hp).2 (by nlinarith only [hl,hx.2])
    · apply sub_le_iff_le_add.2
      have hp : 0 < m+1 := by positivity
      calc
        _ ≤ (1+x*(m+1))/(m+1) := (div_le_div_iff_of_pos_right hp).2
          (by nlinarith only [hu,hx.1])
        _ = 1/(m+1)+x := by field_simp [hp.ne']
  apply Metric.tendsto_nhds.2
  intro ε hε
  have heps := (tendsto_order.mp he).2 ε hε
  filter_upwards [heps] with n hn
  rw [dist_eq_norm]
  exact (hSmall n).trans_lt hn

def unitOpenProbability : ProbabilityMeasure ℝ := ⟨unitOpenVolume,inferInstance⟩

def oneDimensionalSineGrid (n : ℕ) : ProbabilityMeasure ℝ :=
  unitOpenProbability.map (sineGridQuantile n)

theorem oneDimensionalSineGrid_tendsto :
    Tendsto oneDimensionalSineGrid atTop (𝓝 unitOpenProbability) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2
  intro f
  have hMeas (n) : Measurable (fun x => f (sineGridQuantile n x)) :=
    f.continuous.measurable.comp (sineGridQuantile_measurable n)
  have hd : Tendsto (fun n => ∫ x, f (sineGridQuantile n x) ∂unitOpenVolume)
      atTop (𝓝 (∫ x, f x ∂unitOpenVolume)) := by
    exact tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      (fun n => (hMeas n).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (fun x => f.norm_coe_le_norm _))
      ((ae_restrict_mem measurableSet_Ico :
        ∀ᵐ x ∂unitOpenVolume, x ∈ Ico (0:ℝ) 1).mono
        (fun x hx => f.continuous.continuousAt.tendsto.comp (sineGridQuantile_tendsto hx)))
  apply hd.congr
  intro n
  unfold oneDimensionalSineGrid
  change (∫ x, f (sineGridQuantile n x) ∂unitOpenVolume) =
    ∫ x, f x ∂unitOpenVolume.map (sineGridQuantile n)
  exact (integral_map (sineGridQuantile_measurable n).aemeasurable
    f.continuous.measurable.aestronglyMeasurable).symm

#print axioms integral_quantile_eq_grid_sum
#print axioms oneDimensionalSineGrid_tendsto

end
end PC2675Zero

