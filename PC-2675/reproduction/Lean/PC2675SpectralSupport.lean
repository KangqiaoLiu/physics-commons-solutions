import PC2675SpectralPotential
import Mathlib.LinearAlgebra.Matrix.Gershgorin

open Filter MeasureTheory Matrix Set Polynomial Metric
open scoped ENNReal
open PC2675Averaging

namespace PC002675
noncomputable section
private def neighbors (q : Site) : Finset Site :=
  {(q.1+1,q.2), (q.1-1,q.2), (q.1,q.2+1), (q.1,q.2-1)}

private theorem card_neighbors (q : Site) : (neighbors q).card ≤ 4 := by
  unfold neighbors
  refine (Finset.card_insert_le _ _).trans ?_
  apply Nat.succ_le_succ
  refine (Finset.card_insert_le _ _).trans ?_
  apply Nat.succ_le_succ
  refine (Finset.card_insert_le _ _).trans ?_
  apply Nat.succ_le_succ
  simp

private theorem hopping_zero_outside_neighbors {p q : Site} (hn : p ∉ neighbors q) :
    hopping p q = 0 := by
  by_cases hh : |p.1-q.1| = 1 ∧ p.2=q.2
  · exfalso
    refine hn ?_
    rcases le_or_gt 0 (p.1-q.1) with h|h
    · rw [abs_of_nonneg h] at hh
      have hq : p = (q.1+1,q.2) := Prod.ext (by omega) hh.2
      simp [neighbors, hq]
    · rw [abs_of_neg h] at hh
      have hq : p = (q.1-1,q.2) := Prod.ext (by omega) hh.2
      simp [neighbors, hq]
  by_cases hv : p.1=q.1 ∧ |p.2-q.2| = 1
  · exfalso
    refine hn ?_
    rcases le_or_gt 0 (p.2-q.2) with h|h
    · rw [abs_of_nonneg h] at hv
      have hq : p = (q.1,q.2+1) := Prod.ext hv.1 (by omega)
      simp [neighbors, hq]
    · rw [abs_of_neg h] at hv
      have hq : p = (q.1,q.2-1) := Prod.ext hv.1 (by omega)
      simp [neighbors, hq]
  simp [hopping, hh, hv]

private theorem norm_hopping_le_one (p q : Site) : ‖hopping p q‖ ≤ 1 := by
  unfold hopping
  split
  · simp
  · split <;> norm_num [norm_div]

private theorem hopping_column_bound (S : Finset Site) (q : Site) :
    (∑ j : S, ‖hopping j.val q‖) ≤ 4 := by
  classical
  let J : Finset (↥S) := Finset.univ.filter (fun i => i.val ∈ neighbors q)
  have hS : J.image Subtype.val ⊆ neighbors q := by
    intro p hp
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hp
    exact (Finset.mem_filter.mp hj).2
  have hcard : J.card ≤ 4 := by
    rw [← Finset.card_image_of_injective J Subtype.val_injective]
    exact (Finset.card_le_card hS).trans (card_neighbors q)
  have he : (∑ j : S, ‖hopping j.val q‖) = ∑ j ∈ J, ‖hopping j.val q‖ := by
    unfold J
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j.val ∈ neighbors q
    · simp [h]
    · simp [h, hopping_zero_outside_neighbors h]
  rw [he]
  calc
    (∑ j ∈ J, ‖hopping j.val q‖) ≤ ∑ _ ∈ J, (1 : ℝ) :=
      Finset.sum_le_sum (fun j _ => norm_hopping_le_one j.val q)
    _ = (J.card : ℝ) := by simp
    _ ≤ 4 := by exact_mod_cast hcard

private theorem ae_noise_box : ∀ᵐ ω ∂disorderLaw, ∀ p, ω p ∈ Icc (-1 : ℝ) 1 := by
  rw [ae_all_iff]
  intro p
  have hh : MeasurePreserving (fun ω => ω p) disorderLaw unitUniform :=
    measurePreserving_eval_infinitePi (fun _ : Site => unitUniform) p
  exact hh.quasiMeasurePreserving.ae uniformReal_ae_mem

private theorem pencil_col_bound (S : Finset Site) (E : ℂ) (δ : ℝ) (hδ : 0 < δ)
    (ω : Disorder) (hω : ∀ p, ω p ∈ Icc (-1 : ℝ) 1) (i : S) :
    (∑ j : S, ‖sitePencil S E δ ω j i‖) ≤ 5+δ+‖E‖ := by
  have hdiagonal : ‖((δ*ω i.val : ℝ) : ℂ)-E‖ ≤ δ+‖E‖ := by
    have hv : |ω i.val| ≤ 1 := abs_le.mpr (hω i.val)
    calc
      ‖((δ*ω i.val : ℝ) : ℂ)-E‖ ≤ ‖((δ*ω i.val : ℝ) : ℂ)‖+‖E‖ := norm_sub_le _ _
      _ ≤ δ+‖E‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hδ]
        exact add_le_add_left (by simpa using mul_le_mul_of_nonneg_left hv hδ.le) _
  have hpt (j : S) : ‖sitePencil S E δ ω j i‖ ≤
      ‖hopping j.val i.val‖ + if j=i then δ+‖E‖ else 0 := by
    by_cases h : j=i
    · subst j
      simpa only [sitePencil, Matrix.of_apply, ite_true] using
        (norm_add_le (hopping i.val i.val) _).trans (add_le_add_right hdiagonal ‖hopping i.val i.val‖)
    · simp [sitePencil,h]
  calc
    (∑ j : S, ‖sitePencil S E δ ω j i‖) ≤
      ∑ j : S, (‖hopping j.val i.val‖ + if j=i then δ+‖E‖ else 0) :=
        Finset.sum_le_sum (fun j _ => hpt j)
    _ = (∑ j : S, ‖hopping j.val i.val‖) + (δ+‖E‖) := by
      rw [Finset.sum_add_distrib]
      simp
    _ ≤ 5+δ+‖E‖ := by linarith only [hopping_column_bound S i.val]


theorem frozen_det_outside_bound (a b L : ℕ) (δ : ℝ) (hδ : 0 < δ) (ω : Disorder)
    (hw : ∀ p, ω p ∈ Icc (-1 : ℝ) 1) (E : ℂ) (hE : 5+δ < ‖E‖) :
    (finiteHamiltonian a b L δ ω-E • 1).det ≠ 0 := by
  let A := finiteHamiltonian a b L δ ω
  have hCol (i : VolumeSite a b L) : (∑ j : VolumeSite a b L, ‖A j i‖) ≤ 5+δ := by
    simpa only [sitePencil_eq_frozen, zero_smul, sub_zero, norm_zero, add_zero] using
      pencil_col_bound (domain a b L) 0 δ hδ ω hw i
  apply det_ne_zero_of_sum_col_lt_diag
  intro i
  have hNorm := norm_sub_norm_le E (A i i)
  rw [norm_sub_rev E (A i i)] at hNorm
  have hObs : ∀ j ∈ (Finset.univ.erase i), (A-E • 1) j i = A j i := by
    intro j hj
    have hji := (Finset.mem_erase.mp hj).1
    simp [Matrix.one_apply, hji]
  rw [Finset.sum_congr rfl (fun j hj => congrArg (fun x : ℂ => ‖x‖) (hObs j hj)),
    Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  change (∑ j : VolumeSite a b L, ‖A j i‖)-‖A i i‖ < ‖(A-E • 1) i i‖
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  linarith only [hCol i,hNorm,hE]

theorem spectralMeasure_no_mass_of_roots_avoided {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (A : Matrix ι ι ℂ) (S : Set ℂ) (hS : MeasurableSet S)
    (hR : ∀ z ∈ A.charpoly.roots, z ∉ S) :
    ((spectralMeasure A : ProbabilityMeasure ℂ) : Measure ℂ) S = 0 := by
  change ((Fintype.card ι : ℝ≥0∞)⁻¹ • (A.charpoly.roots.map Measure.dirac).sum : Measure ℂ) S = 0
  rw [Measure.smul_apply, smul_eq_mul]
  suffices hz : ((A.charpoly.roots.map Measure.dirac).sum : Measure ℂ) S = 0 by rw [hz,mul_zero]
  generalize hForm : A.charpoly.roots = s at hR ⊢
  clear hForm
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have hz : z ∉ S := hR z (by simp)
    simp only [Multiset.map_cons, Multiset.sum_cons, Measure.add_apply]
    rw [ih (fun z hz => hR z (Multiset.mem_cons_of_mem hz)), add_zero, Measure.dirac_apply' _ hS]
    simp [hz]

/-- Every frozen finite-volume spectrum lies in one fixed disk on a common a.s. field event. -/
theorem frozen_spectral_measures_bounded (a b : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᵐ ω ∂disorderLaw, ∀ L : ℕ, ∀ᵐ z ∂((spectralMeasure
      (finiteHamiltonian a b L δ ω) : ProbabilityMeasure ℂ) : Measure ℂ),
      ‖z‖ ≤ 5+δ := by
  filter_upwards [ae_noise_box] with ω hw
  intro L
  let A := finiteHamiltonian a b L δ ω
  have hR : ∀ z ∈ A.charpoly.roots, z ∉ (closedBall (0:ℂ) (5+δ))ᶜ := by
    intro z hz hOut
    have hE : 5+δ < ‖z‖ := by
      simpa only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] using hOut
    have hD := frozen_det_outside_bound a b L δ hδ ω hw z hE
    have hn := PC2675Fluctuation.norm_det_sub_smul_eq_eval A z
    rw [(isRoot_of_mem_roots hz).eq_zero, norm_zero, norm_eq_zero] at hn
    exact hD hn
  have hM := spectralMeasure_no_mass_of_roots_avoided A _ isClosed_closedBall.measurableSet.compl hR
  change ((spectralMeasure A : ProbabilityMeasure ℂ) : Measure ℂ) {z | ¬ ‖z‖ ≤ 5+δ} = 0
  have hEq : {z : ℂ | ¬ ‖z‖ ≤ 5+δ} = (closedBall (0:ℂ) (5+δ))ᶜ := by
    ext z
    simp only [mem_setOf_eq, mem_compl_iff, mem_closedBall, dist_zero_right]
  rw [hEq]
  exact hM

#print axioms frozen_spectral_measures_bounded

end
end PC002675
