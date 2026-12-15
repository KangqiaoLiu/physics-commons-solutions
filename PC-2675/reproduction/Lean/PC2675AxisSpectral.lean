import PC2675CleanGridLimit
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

open Filter MeasureTheory Set Metric Matrix Polynomial
open scoped Topology ENNReal Matrix.Norms.L2Operator
open PC002675 PC2675Fluctuation

namespace PC2675Zero
noncomputable section

def axisModalHamiltonian (n : ℕ) (δ : ℝ) (ω : Disorder) : Matrix (Grid (n+1)) (Grid (n+1)) ℂ :=
  diagonal (gridMode (n:=n+1)) + modalNoise (n+1) δ ω

def axisDirtyLaw (n : ℕ) (δ : ℝ) (ω : Disorder) : ProbabilityMeasure ℂ :=
  spectralMeasure (axisModalHamiltonian n δ ω)

def axisSamplePotential (n : ℕ) (E : ℂ) (δ : ℝ) (ω : Disorder) : ℝ :=
  siteLog (axisSquare (n+1)) E δ ω / ((n:ℝ)+1)^2

def axisMeanPotential (n : ℕ) (E : ℂ) (δ : ℝ) : ℝ :=
  siteExpected (axisSquare (n+1)) E δ / ((n:ℝ)+1)^2

theorem axis_modal_shift_det (n : ℕ) (E : ℂ) (δ : ℝ) (ω : Disorder) :
    (axisModalHamiltonian n δ ω-E • 1).det = (sitePencil (axisSquare (n+1)) E δ ω).det := by
  rw [axisPencil_det_modal]
  congr 1
  ext i j
  by_cases h : i=j
  · subst j
    simp [axisModalHamiltonian] <;> ring
  · simp [axisModalHamiltonian,h]

theorem axisModal_norm_bound (n : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) (ω : Disorder)
    (hω : ∀ p, ω p ∈ Icc (-1:ℝ) 1) : ‖axisModalHamiltonian n δ ω‖ ≤ 3+δ := by
  unfold axisModalHamiltonian
  have hD : ‖(diagonal (gridMode (n:=n+1)) : Matrix (Grid (n+1)) (Grid (n+1)) ℂ)‖ ≤ 3 := by
    rw [l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 3)).2 norm_gridMode_le_three
  exact (norm_add_le _ _).trans (add_le_add hD (modalNoise_opNorm_le δ hδ ω hω))

theorem axisDirtyLaw_ae_support (n : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) (ω : Disorder)
    (hω : ∀ p, ω p ∈ Icc (-1:ℝ) 1) :
    ∀ᵐ z ∂(axisDirtyLaw n δ ω : Measure ℂ), ‖z‖ ≤ 3+δ := by
  rw [ae_iff]
  apply spectralMeasure_no_mass_of_roots_avoided (axisModalHamiltonian n δ ω) _
    (measurableSet_le continuous_norm.measurable measurable_const).compl
  intro z hz
  change ¬ ¬ ‖z‖ ≤ 3+δ
  exact not_not.mpr ((norm_charpoly_root_le (axisModalHamiltonian n δ ω) hz).trans
    (axisModal_norm_bound n δ hδ ω hω))

theorem axis_modal_det_ae_ne (n : ℕ) (δ : ℝ) (ω : Disorder) :
    ∀ᵐ E ∂(volume : Measure ℂ), (axisModalHamiltonian n δ ω-E • 1).det ≠ 0 := by
  let A := axisModalHamiltonian n δ ω
  let S : Set ℂ := ((A.charpoly.roots.toFinset : Finset ℂ) : Set ℂ)
  have hs : volume S = 0 := (Finset.finite_toSet (A.charpoly.roots.toFinset)).measure_zero volume
  have h : ∀ᵐ E ∂(volume : Measure ℂ), E ∉ S := by
    rw [ae_iff]
    have hSet : {z : ℂ | ¬ z ∉ S} = S := by ext z; simp
    rwa [hSet]
  filter_upwards [h] with E hE
  change (A - E • 1).det ≠ 0
  have hp : A.charpoly ≠ 0 := A.charpoly_monic.ne_zero
  intro hz
  have hZ := norm_det_sub_smul_eq_eval A E
  rw [hz,norm_zero,eq_comm,norm_eq_zero] at hZ
  exact hE (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).2 hZ))

theorem axisSamplePotential_eq_logPotential_ae (n : ℕ) (δ : ℝ) (ω : Disorder) :
    (fun E => axisSamplePotential n E δ ω) =ᵐ[volume] logPotential (axisDirtyLaw n δ ω) := by
  filter_upwards [axis_modal_det_ae_ne n δ ω] with E hE
  unfold axisDirtyLaw
  rw [spectralMeasure_logPotential _ _ hE, axis_modal_shift_det]
  simp only [axisSamplePotential,siteLog,Grid,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,
    Nat.cast_succ,pow_two,div_eq_mul_inv,mul_comm]

theorem cleanGridLaw_logPotential (n : ℕ) (E : ℂ) :
    logPotential (cleanGridLaw n) E =
      (∑ p : Grid (n+1), Real.log ‖gridMode p-E‖)/((n:ℝ)+1)^2 := by
  rw [logPotential,cleanGridLaw_integral]
  simp only [norm_sub_rev E _]

def axisBadSet (n : ℕ) (η : ℝ) : Set ℂ :=
  ⋃ p : Grid (n+1), ball (gridMode p) η

theorem axisBadSet_measurable (n : ℕ) (η : ℝ) : MeasurableSet (axisBadSet n η) :=
  MeasurableSet.iUnion (fun _ => isOpen_ball.measurableSet)

theorem norm_mode_sub_ge_off_bad {n : ℕ} {η : ℝ} {E : ℂ} (hE : E ∉ axisBadSet n η)
    (p : Grid (n+1)) : η ≤ ‖gridMode p-E‖ := by
  by_contra hn
  have hLt : ‖gridMode p-E‖ < η := lt_of_not_ge hn
  refine hE (mem_iUnion.mpr ⟨p,?_⟩)
  rw [mem_ball,dist_eq_norm,norm_sub_rev E (gridMode p)]
  exact hLt

theorem axisBadSet_area_le (n : ℕ) (η : ℝ) (hη : 0 < η) :
    (volume : Measure ℂ) (axisBadSet n η) ≤ ENNReal.ofReal (((n:ℝ)+1)^2*(Real.pi*η^2)) := by
  have h := measure_iUnion_le (μ := (volume : Measure ℂ))
    (fun p : Grid (n+1) => ball (gridMode p) η)
  apply h.trans (le_of_eq ?_)
  simp_rw [Complex.volume_ball]
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hp : ENNReal.ofReal Real.pi = (NNReal.pi : ℝ≥0∞) := by
    rw [← NNReal.coe_real_pi]
    exact ENNReal.ofReal_coe_nnreal
  have hw : ENNReal.ofReal (Real.pi * η^2) = ENNReal.ofReal η ^ 2 * ↑NNReal.pi := by
    rw [ENNReal.ofReal_mul Real.pi_nonneg, ENNReal.ofReal_pow hη.le, hp, mul_comm]
  rw [← hw, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_succ]
  congr 1
  ring

theorem axisMeanPotential_eq_integral (n : ℕ) (E : ℂ) (δ : ℝ) :
    axisMeanPotential n E δ = ∫ ω, axisSamplePotential n E δ ω ∂disorderLaw := by
  simp only [axisMeanPotential,axisSamplePotential,siteExpected,integral_div]

theorem measurable_axisSamplePotential (n : ℕ) (δ : ℝ) :
    Measurable (fun p : ℂ × Disorder => axisSamplePotential n p.1 δ p.2) := by
  let S := axisSquare (n+1)
  have hM : Measurable (fun p : ℂ × Disorder => sitePencil S p.1 δ p.2) := by
    refine measurable_pi_iff.2 (fun i => measurable_pi_iff.2 (fun j => ?_))
    by_cases h : i=j
    · subst j
      simp only [sitePencil,Matrix.of_apply,ite_true]
      exact measurable_const.add ((Complex.continuous_ofReal.measurable.comp
        (measurable_const.mul ((measurable_pi_apply i.val).comp measurable_snd))).sub measurable_fst)
    · simp only [sitePencil,Matrix.of_apply,h,ite_false,add_zero]
      exact measurable_const
  have hD := continuous_id.matrix_det.measurable.comp hM
  exact (Real.measurable_log.comp hD.norm).div measurable_const

#print axioms axisSamplePotential_eq_logPotential_ae
#print axioms axisBadSet_area_le

end
end PC2675Zero

