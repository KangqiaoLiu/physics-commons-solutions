import PC2675FiniteProduct
import PC2675AffineL2
import PC2675ProductL2

open Filter MeasureTheory ProbabilityTheory Matrix Set PC2675Averaging PC2675Fluctuation

namespace PC2675Deletion
noncomputable section

/-- The affine coefficient with respect to the onsite variable at i. -/
def onsiteCoefficient {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (i : Fin (n+1)) (δ : ℝ) (v : Fin n → ℝ) : ℂ :=
  (δ:ℂ)*(noiseMatrix (M.submatrix i.succAbove i.succAbove) δ v).det

def onsiteConstant {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (i : Fin (n+1)) (δ : ℝ) (v : Fin n → ℝ) : ℂ :=
  (noiseMatrix M δ (i.insertNth 0 v)).det

def onsiteCenter {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (i : Fin (n+1)) (δ : ℝ) (v : Fin n → ℝ) : ℝ :=
  Real.log (‖onsiteCoefficient M i δ v‖ + ‖onsiteConstant M i δ v‖)

theorem continuous_onsiteMass {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (i : Fin (n+1)) (δ : ℝ) :
    Continuous fun v => ‖onsiteCoefficient M i δ v‖ + ‖onsiteConstant M i δ v‖ := by
  have hIns : Continuous (fun v : Fin n → ℝ => i.insertNth (α := fun _ => ℝ) 0 v) := by
    apply continuous_pi
    intro j
    by_cases h : j=i
    · subst j
      simpa only [Fin.insertNth_apply_same] using
        (continuous_const : Continuous (fun _ : Fin n → ℝ => (0:ℝ)))
    · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
      simpa only [Fin.insertNth_apply_succAbove] using
        (continuous_apply k : Continuous (fun v : Fin n → ℝ => v k))
  exact (continuous_const.mul (continuous_noiseDet _ δ)).norm.add
    ((continuous_noiseDet M δ).comp hIns).norm

theorem measurable_onsiteCenter {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (i : Fin (n+1)) (δ : ℝ) : Measurable (onsiteCenter M i δ) :=
  Real.measurable_log.comp (continuous_onsiteMass M i δ).measurable

theorem onsite_affine_identity {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (i : Fin (n+1)) (δ : ℝ) (v : Fin n → ℝ)
    (hc : onsiteCoefficient M i δ v ≠ 0) (t : ℝ) :
    logNoiseDet M δ (i.insertNth t v) =
      affineRootLog (onsiteCoefficient M i δ v)
        (-onsiteConstant M i δ v / onsiteCoefficient M i δ v) t := by
  unfold logNoiseDet affineRootLog
  rw [noise_insert_det]
  congr 2
  let c := onsiteCoefficient M i δ v
  let b := onsiteConstant M i δ v
  change b + (δ:ℂ)*(t:ℂ)*(noiseMatrix (M.submatrix i.succAbove i.succAbove) δ v).det =
    c*((t:ℂ)-(-b/c))
  rw [show (δ:ℂ)*(t:ℂ)*(noiseMatrix (M.submatrix i.succAbove i.succAbove) δ v).det =
      c*(t:ℂ) by dsimp [c, onsiteCoefficient]; ring]
  field_simp [show c ≠ 0 from hc] <;> ring

theorem affineRootCenter_neg_div {c : ℂ} (hc : c ≠ 0) (b : ℂ) :
    affineRootCenter c (-b/c) = Real.log (‖c‖+‖b‖) := by
  have hp : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hs : 0 < 1 + ‖b‖/‖c‖ := by positivity
  unfold affineRootCenter
  rw [norm_div, norm_neg, ← Real.log_mul hp.ne' hs.ne']
  congr 1
  field_simp [hp.ne']

theorem onsite_local_centered_L2 {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (i : Fin (n+1)) (δ : ℝ) (v : Fin n → ℝ) (hc : onsiteCoefficient M i δ v ≠ 0) :
    Integrable (fun x => (logNoiseDet M δ (i.insertNth x v)-onsiteCenter M i δ v)^2)
      uniformReal ∧
    (∫ x, (logNoiseDet M δ (i.insertNth x v)-onsiteCenter M i δ v)^2 ∂uniformReal) ≤
      scalarRootSquareBound := by
  have hc' := affineRootCenter_neg_div hc (onsiteConstant M i δ v)
  simp_rw [onsite_affine_identity M i δ v hc, ← show
    affineRootCenter (onsiteCoefficient M i δ v)
        (-onsiteConstant M i δ v / onsiteCoefficient M i δ v) = onsiteCenter M i δ v from hc']
  exact affineRootCentered_L2 hc _

theorem onsite_joint_centered_L2 {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (i : Fin (n+1)) (δ : ℝ) (hδ : 0 < δ) :
    let f : (Fin n → ℝ) × ℝ → ℝ :=
      fun p => logNoiseDet M δ (insertOnsite i p)-onsiteCenter M i δ p.1
    MemLp f 2 ((productOnsites n).prod uniformReal) ∧
      (∫ p, (f p)^2 ∂(productOnsites n).prod uniformReal) ≤ scalarRootSquareBound := by
  let μ := productOnsites n
  let f : (Fin n → ℝ) × ℝ → ℝ :=
    fun p => logNoiseDet M δ (insertOnsite i p)-onsiteCenter M i δ p.1
  have hf : Measurable f := ((measurable_logNoiseDet M δ).comp (insertOnsite i).measurable).sub
    ((measurable_onsiteCenter M i δ).comp measurable_fst)
  have hδC : (δ:ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hCondition : ∀ᵐ v ∂μ, Integrable (fun x => (f (v,x))^2) uniformReal ∧
      (∫ x, (f (v,x))^2 ∂uniformReal) ≤ scalarRootSquareBound := by
    filter_upwards [(noise_finite_basic n (M.submatrix i.succAbove i.succAbove) δ hδ).1]
      with v hv
    simpa only [f, insertOnsite_apply] using onsite_local_centered_L2 M i δ v (mul_ne_zero hδC hv)
  change MemLp f 2 (μ.prod uniformReal) ∧
    (∫ p, (f p)^2 ∂μ.prod uniformReal) ≤ scalarRootSquareBound
  have h := product_L2_of_fibre_upper hf hCondition (integrable_const scalarRootSquareBound)
  refine ⟨h.1, h.2.trans_eq ?_⟩
  simp

theorem onsite_center_memLp {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (i : Fin (n+1)) (δ : ℝ) (hδ : 0 < δ)
    (hminorL : MemLp (logNoiseDet (M.submatrix i.succAbove i.succAbove) δ) 2
      (productOnsites n)) : MemLp (onsiteCenter M i δ) 2 (productOnsites n) := by
  let μ := productOnsites n
  let N := M.submatrix i.succAbove i.succAbove
  let G := onsiteCenter M i δ
  let l := fun v => logNoiseDet N δ v + Real.log δ
  have hL : MemLp l 2 μ := hminorL.add (memLp_const _)
  have hδC : (δ:ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hcompact : IsCompact (Set.pi Set.univ (fun _ : Fin n => Icc (-1 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨A,hA⟩ := hcompact.exists_bound_of_continuousOn (continuous_onsiteMass M i δ).continuousOn
  let U := Real.log (max A 1)
  have hU : 0 ≤ U := Real.log_nonneg (le_max_right _ _)
  have hDom : Integrable (fun v => U^2+(l v)^2) μ :=
    (integrable_const _).add hL.integrable_sq
  apply (memLp_two_iff_integrable_sq (measurable_onsiteCenter M i δ).aestronglyMeasurable).2
  refine hDom.mono_nonneg
    ((measurable_onsiteCenter M i δ).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun v => sq_nonneg (G v)) ?_
  filter_upwards [productOnsites_ae_support (n := n), (noise_finite_basic n N δ hδ).1]
    with v hv hz
  let c := onsiteCoefficient M i δ v
  let b := onsiteConstant M i δ v
  have hc : 0 < ‖c‖ := norm_pos_iff.mpr (mul_ne_zero hδC hz)
  have hm : 0 < ‖c‖+‖b‖ := add_pos_of_pos_of_nonneg hc (norm_nonneg _)
  have hlow : l v ≤ G v := by
    have he : l v = Real.log ‖c‖ := by
      dsimp only [l, c, onsiteCoefficient, logNoiseDet, N]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ,
        Real.log_mul hδ.ne' (norm_ne_zero_iff.mpr hz), add_comm]
    rw [he]
    exact Real.log_le_log hc (le_add_of_nonneg_right (norm_nonneg _))
  have hup : G v ≤ U := by
    apply Real.log_le_log hm
    have hs : ‖‖c‖+‖b‖‖ ≤ A := hA v hv
    rw [Real.norm_eq_abs, abs_of_pos hm] at hs
    exact hs.trans (le_max_left _ _)
  change (G v)^2 ≤ U^2+(l v)^2
  by_cases h : 0 ≤ G v
  · have hsq : (G v)^2 ≤ U^2 := by gcongr
    linarith only [hsq, sq_nonneg (l v)]
  · have h₁ : 0 ≤ -G v := neg_nonneg.mpr (le_of_not_ge h)
    have h₂ : -G v ≤ -l v := neg_le_neg hlow
    have hsq : (-G v)^2 ≤ (-l v)^2 := by gcongr
    nlinarith only [hsq, sq_nonneg U]

/-- Finite disordered log determinants under the prescribed onsite law are L². -/
theorem noise_finite_memLp (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (δ : ℝ) (hδ : 0 < δ) :
    MemLp (logNoiseDet M δ) 2 (productOnsites n) := by
  induction n with
  | zero =>
    change MemLp (fun v => Real.log ‖(noiseMatrix M δ v).det‖) 2 (productOnsites 0)
    simp only [Matrix.det_isEmpty, norm_one, Real.log_one]
    exact memLp_const _
  | succ n ih =>
    let i : Fin (n+1) := 0
    let e := insertOnsite i
    have he := insertOnsite_measurePreserving i
    have hC := onsite_center_memLp M i δ hδ (ih (M.submatrix i.succAbove i.succAbove))
    have hCP := hC.comp_measurePreserving (measurePreserving_fst (μ := productOnsites n) (ν := uniformReal))
    have hFeat : MemLp (logNoiseDet M δ ∘ e) 2 ((productOnsites n).prod uniformReal) := by
      refine ((onsite_joint_centered_L2 M i δ hδ).1.add hCP).ae_eq (ae_of_all _ fun p => ?_)
      simp only [Pi.add_apply, Function.comp_apply, sub_add_cancel, e]
    have hB := hFeat.comp_measurePreserving (MeasurePreserving.symm e he)
    exact hB.ae_eq (ae_of_all _ fun v => by
      change logNoiseDet M δ (e (e.symm v)) = logNoiseDet M δ v
      rw [e.apply_symm_apply])

/-- The input to tensorized variance: every deleted-site comparison center is L² and
the centered mean square is bounded by the same universal constant. -/
theorem noise_center_budget {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (i : Fin (n+1)) (δ : ℝ) (hδ : 0 < δ) :
    MemLp (onsiteCenter M i δ) 2 (productOnsites n) ∧
    (∫ v, (logNoiseDet M δ v-onsiteCenter M i δ (i.removeNth v))^2 ∂productOnsites (n+1)) ≤
      scalarRootSquareBound := by
  refine ⟨onsite_center_memLp M i δ hδ (noise_finite_memLp n _ δ hδ), ?_⟩
  rw [← (insertOnsite_measurePreserving i).integral_comp'
    (fun v => (logNoiseDet M δ v - onsiteCenter M i δ (i.removeNth v))^2)]
  simp only [insertOnsite_apply, Fin.removeNth_insertNth]
  exact (onsite_joint_centered_L2 M i δ hδ).2

#print axioms noise_finite_memLp
#print axioms noise_center_budget

end
end PC2675Deletion

