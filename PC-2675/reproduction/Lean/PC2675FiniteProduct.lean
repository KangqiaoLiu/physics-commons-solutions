import PC2675FiniteStep
import PC2675BoundedFubini
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Group.Bounded

open Filter MeasureTheory Matrix Set
open PC2675Averaging

namespace PC2675Deletion
noncomputable section

def productOnsites (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ => uniformReal

instance (n : ℕ) : IsProbabilityMeasure (productOnsites n) := by
  unfold productOnsites
  infer_instance

def logNoiseDet {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (δ : ℝ) (v : Fin n → ℝ) : ℝ :=
  Real.log ‖(noiseMatrix M δ v).det‖

theorem continuous_noiseDet {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (δ : ℝ) :
    Continuous fun v => (noiseMatrix M δ v).det := by
  have hv : Continuous (fun v : Fin n → ℝ => fun i => ((δ*v i : ℝ) : ℂ)) :=
    continuous_pi fun i => Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_apply i))
  unfold noiseMatrix
  exact (continuous_const.add hv.matrix_diagonal).matrix_det

theorem measurable_logNoiseDet {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (δ : ℝ) :
    Measurable (logNoiseDet M δ) :=
  Real.measurable_log.comp (continuous_noiseDet M δ).norm.measurable

theorem productOnsites_ae_support {n : ℕ} :
    ∀ᵐ v ∂productOnsites n, v ∈ Set.pi Set.univ (fun _ => Icc (-1 : ℝ) 1) := by
  change ∀ᵐ v ∂productOnsites n, ∀ i ∈ Set.univ, v i ∈ Icc (-1 : ℝ) 1
  simp only [Set.mem_univ, true_implies, ae_all_iff]
  intro i
  exact (measurePreserving_eval (fun _ : Fin n => uniformReal) i).quasiMeasurePreserving.ae
    uniformReal_ae_mem

/-- Only the upper bound is needed for the Fubini induction: the lower singularity is
controlled by exact one-coordinate averaging. -/
theorem logNoiseDet_ae_bounded_above {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (δ : ℝ) :
    ∃ C : ℝ, ∀ᵐ v ∂productOnsites n, logNoiseDet M δ v ≤ C := by
  have hc : IsCompact (Set.pi Set.univ (fun _ : Fin n => Icc (-1 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨K, hK⟩ := hc.exists_bound_of_continuousOn (continuous_noiseDet M δ).continuousOn
  refine ⟨Real.log (max K 1), ?_⟩
  filter_upwards [productOnsites_ae_support (n := n)] with v hv
  change Real.log ‖(noiseMatrix M δ v).det‖ ≤ Real.log (max K 1)
  by_cases hz : (noiseMatrix M δ v).det = 0
  · simpa [hz] using Real.log_nonneg (le_max_right K 1)
  · exact Real.log_le_log (norm_pos_iff.mpr hz) ((hK _ hv).trans (le_max_left _ _))

/-- Store the complementary sample first, then the selected onsite value,
so that the Fubini inner integral is over the selected site. -/
def insertOnsite {n : ℕ} (i : Fin (n+1)) :
    ((Fin n → ℝ) × ℝ) ≃ᵐ (Fin (n+1) → ℝ) :=
  (MeasurableEquiv.prodComm : ((Fin n → ℝ) × ℝ) ≃ᵐ (ℝ × (Fin n → ℝ))).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm

@[simp] theorem insertOnsite_apply {n : ℕ} (i : Fin (n+1)) (v : (Fin n → ℝ) × ℝ) :
    insertOnsite i v = i.insertNth v.2 v.1 := rfl

theorem insertOnsite_measurePreserving {n : ℕ} (i : Fin (n+1)) :
    MeasurePreserving (insertOnsite i) ((productOnsites n).prod uniformReal)
      (productOnsites (n+1)) := by
  exact (MeasurePreserving.symm
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i)
    (measurePreserving_piFinSuccAbove (fun _ => uniformReal) i)).comp Measure.measurePreserving_swap

/-- Simultaneous induction step. Its only hypotheses about the minor are the two properties
established by the identical induction in the smaller dimension. -/
theorem noise_product_step {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (i : Fin (n+1)) (δ : ℝ) (hδ : 0 < δ)
    (hminor : ∀ᵐ v ∂productOnsites n,
      (noiseMatrix (M.submatrix i.succAbove i.succAbove) δ v).det ≠ 0)
    (hminI : Integrable (logNoiseDet (M.submatrix i.succAbove i.succAbove) δ) (productOnsites n)) :
    (∀ᵐ v ∂productOnsites (n+1), (noiseMatrix M δ v).det ≠ 0) ∧
      Integrable (logNoiseDet M δ) (productOnsites (n+1)) ∧
      (∫ v, logNoiseDet (M.submatrix i.succAbove i.succAbove) δ v ∂productOnsites n) +
        Real.log δ - 1 ≤ ∫ v, logNoiseDet M δ v ∂productOnsites (n+1) := by
  let μ := productOnsites n
  let e := insertOnsite i
  let N := M.submatrix i.succAbove i.succAbove
  let f : (Fin n → ℝ) × ℝ → ℝ := logNoiseDet M δ ∘ e
  let g : (Fin n → ℝ) → ℝ := fun v => logNoiseDet N δ v + Real.log δ - 1
  have he : MeasurePreserving e (μ.prod uniformReal) (productOnsites (n+1)) :=
    insertOnsite_measurePreserving i
  have hf : Measurable f := (measurable_logNoiseDet M δ).comp he.measurable
  have hD (v : (Fin n → ℝ) × ℝ) : (noiseMatrix M δ (e v)).det =
      (noiseMatrix M δ (i.insertNth v.2 v.1)).det := by simp [e]
  have hstep : ∀ᵐ v ∂μ,
      (∀ᵐ x ∂uniformReal, (noiseMatrix M δ (e (v,x))).det ≠ 0) ∧
      Integrable (fun x => f (v,x)) uniformReal ∧
      g v ≤ ∫ x, f (v,x) ∂uniformReal := by
    filter_upwards [hminor] with v hv
    simpa only [f, g, Function.comp_apply, logNoiseDet, hD] using noise_single_site M i δ hδ v hv
  have hmeas : MeasurableSet {v | (noiseMatrix M δ v).det ≠ 0} :=
    ((continuous_noiseDet M δ).measurable (measurableSet_singleton 0)).compl
  have hNEprod : ∀ᵐ p ∂μ.prod uniformReal, (noiseMatrix M δ (e p)).det ≠ 0 :=
    (Measure.ae_prod_iff_ae_ae (he.measurable hmeas)).2 (hstep.mono fun _ h => h.1)
  have hNE : ∀ᵐ v ∂productOnsites (n+1), (noiseMatrix M δ v).det ≠ 0 := by
    rw [← he.map_eq]
    exact (ae_map_iff he.measurable.aemeasurable hmeas).2 hNEprod
  obtain ⟨C,hC⟩ := logNoiseDet_ae_bounded_above M δ
  have hfC : ∀ᵐ p ∂μ.prod uniformReal, f p ≤ C := by
    exact he.quasiMeasurePreserving.ae hC
  have hg : Integrable g μ := (hminI.add (integrable_const _)).sub (integrable_const _)
  obtain ⟨hF, hFG⟩ := integrable_and_lower_of_conditional_lower hf
    (hstep.mono fun _ h => h.2.1) hfC hg (hstep.mono fun _ h => h.2.2)
  refine ⟨hNE, (he.integrable_comp_emb e.measurableEmbedding).1 hF, ?_⟩
  have hgE : (∫ v, g v ∂μ) =
      (∫ v, logNoiseDet N δ v ∂μ) + Real.log δ - 1 := by
    have hlog : Integrable (logNoiseDet N δ) μ := hminI
    have hconst : Integrable (fun _ : Fin n → ℝ => Real.log δ) μ := integrable_const _
    have hone : Integrable (fun _ : Fin n → ℝ => (1 : ℝ)) μ := integrable_const _
    calc
      (∫ v, g v ∂μ) =
          (∫ v, logNoiseDet N δ v + Real.log δ ∂μ) - (∫ _ : Fin n → ℝ, (1 : ℝ) ∂μ) :=
        integral_sub (hlog.add hconst) hone
      _ = (∫ v, logNoiseDet N δ v ∂μ) + Real.log δ - 1 := by
        rw [integral_add hlog hconst]
        simp
  rw [← hgE, ← he.integral_comp' (logNoiseDet M δ)]
  exact hFG

/-- The disordered determinant is nonzero a.s. and its logarithmic potential is integrable for
every finite dimension, positive disorder amplitude, and complex base matrix. -/
theorem noise_finite_basic (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (δ : ℝ) (hδ : 0 < δ) :
    (∀ᵐ v ∂productOnsites n, (noiseMatrix M δ v).det ≠ 0) ∧
      Integrable (logNoiseDet M δ) (productOnsites n) := by
  induction n with
  | zero =>
    refine ⟨ae_of_all _ (fun _ => by rw [Matrix.det_isEmpty]; exact one_ne_zero), ?_⟩
    change Integrable (fun v => Real.log ‖(noiseMatrix M δ v).det‖) (productOnsites 0)
    simp only [Matrix.det_isEmpty, norm_one, Real.log_one]
    exact integrable_const _
  | succ n ih =>
    let i : Fin (n+1) := 0
    obtain ⟨hminor, hminI⟩ := ih (M.submatrix i.succAbove i.succAbove)
    obtain ⟨hNE, hI, _⟩ := noise_product_step M i δ hδ hminor hminI
    exact ⟨hNE, hI⟩

/-- Unconditional one-site expected deletion inequality, the finite-volume superadditivity input. -/
theorem noise_expected_delete {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (i : Fin (n+1)) (δ : ℝ) (hδ : 0 < δ) :
    (∫ v, logNoiseDet (M.submatrix i.succAbove i.succAbove) δ v ∂productOnsites n)
      + Real.log δ - 1 ≤ ∫ v, logNoiseDet M δ v ∂productOnsites (n+1) := by
  obtain ⟨hminor, hminI⟩ := noise_finite_basic n (M.submatrix i.succAbove i.succAbove) δ hδ
  exact (noise_product_step M i δ hδ hminor hminI).2.2

/-- After shifting each retained site by the exact penalty, expected log determinants
are monotone under principal deletion. -/
theorem noise_renormalized_delete {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (i : Fin (n+1)) (δ : ℝ) (hδ : 0 < δ) :
    (∫ v, logNoiseDet (M.submatrix i.succAbove i.succAbove) δ v ∂productOnsites n)
      - (n : ℝ)*(Real.log δ - 1) ≤
    (∫ v, logNoiseDet M δ v ∂productOnsites (n+1)) - (n+1 : ℝ)*(Real.log δ - 1) := by
  have h := noise_expected_delete M i δ hδ
  rw [show (n+1 : ℝ)*(Real.log δ-1) =
    (n:ℝ)*(Real.log δ-1)+(Real.log δ-1) by rw [add_mul, one_mul]]
  linarith only [h]

#print axioms noise_finite_basic
#print axioms noise_expected_delete
#print axioms noise_renormalized_delete
end
end PC2675Deletion
