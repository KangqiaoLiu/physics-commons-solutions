import PC2675FiniteProduct
import PC2675ProductL2

open Filter MeasureTheory ProbabilityTheory
open PC2675Averaging PC2675Deletion

namespace PC2675Fluctuation
noncomputable section

theorem removeNth_measurePreserving {n : ℕ} (i : Fin (n+1)) :
    MeasurePreserving (i.removeNth (α := fun _ => ℝ)) (productOnsites (n+1)) (productOnsites n) := by
  let e := insertOnsite i
  have he := insertOnsite_measurePreserving i
  have h := (measurePreserving_fst (μ := productOnsites n) (ν := uniformReal)).comp
    (MeasurePreserving.symm e he)
  convert h using 1
  funext v
  change i.removeNth v = (e.symm v).1
  have hv : e (e.symm v) = v := e.apply_symm_apply v
  conv_lhs => rw [← hv]
  simp only [e, insertOnsite_apply, Fin.removeNth_insertNth]

theorem removeNth_succ_cons {n : ℕ} (i : Fin (n+1)) (x : ℝ) (v : Fin (n+1) → ℝ) :
    i.succ.removeNth (α := fun _ => ℝ) (Fin.cons x v) =
      Fin.cons (α := fun _ => ℝ) x (i.removeNth v) := by
  have h := Fin.insertNth_succ_cons i (v i) x (i.removeNth v)
  rw [Fin.insertNth_self_removeNth] at h
  rw [← h, Fin.removeNth_insertNth]

def firstMean (n : ℕ) (f : (Fin (n+1) → ℝ) → ℝ) (v : Fin n → ℝ) : ℝ :=
  ∫ x, f (insertOnsite 0 (v,x)) ∂uniformReal

theorem firstMean_L2 {n : ℕ} {f : (Fin (n+1) → ℝ) → ℝ} (hf : Measurable f)
    (hF : MemLp f 2 (productOnsites (n+1))) :
    Measurable (firstMean n f) ∧ MemLp (firstMean n f) 2 (productOnsites n) := by
  let e := insertOnsite (0 : Fin (n+1))
  have he := insertOnsite_measurePreserving (0 : Fin (n+1))
  have h := fibre_mean_L2 (hf.comp e.measurable) (hF.comp_measurePreserving he)
  exact ⟨h.1,h.2.1⟩

/-- Every coordinate has an L² comparison function that does not see that coordinate. -/
def CenterBudget (n : ℕ) (f : (Fin (n+1) → ℝ) → ℝ) (K : ℝ) : Prop :=
  ∀ i : Fin (n+1), ∃ c : (Fin n → ℝ) → ℝ,
    Measurable c ∧ MemLp c 2 (productOnsites n) ∧
      (∫ v, (f v - c (i.removeNth v))^2 ∂productOnsites (n+1)) ≤ K

theorem variance_firstMean_le {n : ℕ} {f : (Fin (n+1) → ℝ) → ℝ} {K : ℝ}
    (hf : Measurable f) (hF : MemLp f 2 (productOnsites (n+1)))
    (hB : CenterBudget n f K) :
    variance f (productOnsites (n+1)) ≤ variance (firstMean n f) (productOnsites n) + K := by
  let i : Fin (n+1) := 0
  let e := insertOnsite i
  have he := insertOnsite_measurePreserving i
  obtain ⟨c,hc,hC,hK⟩ := hB i
  have h := variance_prod_le_center (hf.comp e.measurable)
    (hF.comp_measurePreserving he) hc hC
  change variance (fun p => f (e p)) ((productOnsites n).prod uniformReal) ≤
    variance (firstMean n f) (productOnsites n) +
      ∫ p, (f (e p)-c p.1)^2 ∂(productOnsites n).prod uniformReal at h
  rw [he.variance_fun_comp hf.aemeasurable] at h
  refine h.trans (add_le_add le_rfl (?_ : (∫ p, (f (e p)-c p.1)^2 ∂(productOnsites n).prod uniformReal) ≤ K))
  rw [← he.integral_comp' (fun v => (f v-c (i.removeNth v))^2)] at hK
  simpa only [e, insertOnsite_apply, Fin.removeNth_insertNth] using hK

/-- Keeping the remaining sites, a comparison center and its budget survive
averaging out the first site. The product law is used at both dimensions. -/
theorem center_budget_firstMean {n : ℕ} {f : (Fin (n+2) → ℝ) → ℝ} {K : ℝ}
    (hf : Measurable f) (hF : MemLp f 2 (productOnsites (n+2)))
    (hB : CenterBudget (n+1) f K) : CenterBudget n (firstMean (n+1) f) K := by
  intro i
  obtain ⟨c,hc,hC,hK⟩ := hB i.succ
  let e := insertOnsite (0 : Fin (n+2))
  let e' := insertOnsite (0 : Fin (n+1))
  let r := i.succ.removeNth (α := fun _ => ℝ)
  let F : (Fin (n+1) → ℝ) × ℝ → ℝ := f ∘ e
  let C : (Fin (n+1) → ℝ) × ℝ → ℝ := c ∘ r ∘ e
  let T : (Fin (n+1) → ℝ) × ℝ → ℝ := fun p => F p-C p
  let ν := productOnsites (n+1)
  let g := firstMean (n+1) f
  let b := firstMean n c
  have he := insertOnsite_measurePreserving (0 : Fin (n+2))
  have hr := removeNth_measurePreserving i.succ
  have hFg : Measurable F := hf.comp e.measurable
  have hCg : Measurable C := hc.comp (hr.measurable.comp e.measurable)
  have hFL : MemLp F 2 (ν.prod uniformReal) := hF.comp_measurePreserving he
  have hCL : MemLp C 2 (ν.prod uniformReal) := hC.comp_measurePreserving (hr.comp he)
  have hTL : MemLp T 2 (ν.prod uniformReal) := hFL.sub hCL
  have hTg : Measurable T := hFg.sub hCg
  have hJ : ∀ᵐ u ∂ν, (∫ x, T (u,x) ∂uniformReal) = g u - b (i.removeNth u) := by
    filter_upwards [(hFL.integrable one_le_two).prod_right_ae, (hCL.integrable one_le_two).prod_right_ae]
      with u hFu hCu
    rw [show (∫ x, T (u,x) ∂uniformReal) = (∫ x, F (u,x) ∂uniformReal) -
      ∫ x, C (u,x) ∂uniformReal from integral_sub hFu hCu]
    change g u - (∫ x, C (u,x) ∂uniformReal) = g u - b (i.removeNth u)
    congr 1
    congr 1
    funext x
    change c (i.succ.removeNth (e (u,x))) = c (e' (i.removeNth u,x))
    rw [show e (u,x) = Fin.cons x u by simp [e], show e' (i.removeNth u,x) =
      Fin.cons x (i.removeNth u) by simp [e'], removeNth_succ_cons]
  have hSq := (fibre_mean_L2 hTg hTL).2.2
  have hK' : (∫ p, (T p)^2 ∂ν.prod uniformReal) ≤ K := by
    rw [← he.integral_comp' (fun v => (f v - c (i.succ.removeNth v))^2)] at hK
    exact hK
  have hb := firstMean_L2 hc hC
  refine ⟨b,hb.1,hb.2,?_⟩
  change (∫ u, (g u-b (i.removeNth u))^2 ∂ν) ≤ K
  have hJsq : (fun u => (∫ x, T (u,x) ∂uniformReal)^2) =ᵐ[ν]
      (fun u => (g u-b (i.removeNth u))^2) := hJ.mono (fun u hu => congrArg (fun y : ℝ => y^2) hu)
  rw [← integral_congr_ae hJsq]
  exact hSq.trans hK'

/-- Product variance bound in the form used for the finite disorder models.
It is a conditional-comparison version of the Efron–Stein bound. -/
theorem variance_tensor_centers (n : ℕ) (f : (Fin (n+1) → ℝ) → ℝ) (K : ℝ)
    (hf : Measurable f) (hF : MemLp f 2 (productOnsites (n+1)))
    (hB : CenterBudget n f K) :
    variance f (productOnsites (n+1)) ≤ (n+1 : ℝ)*K := by
  induction n with
  | zero =>
    have h := variance_firstMean_le hf hF hB
    have hconst : firstMean 0 f = fun _ => firstMean 0 f (fun _ => 0) :=
      funext (fun w => congrArg (firstMean 0 f) (Subsingleton.elim w (fun _ => 0)))
    have h0 : variance (fun _ : Fin 0 → ℝ => firstMean 0 f (fun _ => 0)) (productOnsites 0) = 0 := by
      rw [variance_eq_integral measurable_const.aemeasurable]
      simp
    rw [hconst, h0] at h
    simpa using h
  | succ n ih =>
    have h := variance_firstMean_le hf hF hB
    obtain ⟨hg,hG⟩ := firstMean_L2 hf hF
    have h2 := ih (firstMean (n+1) f) hg hG (center_budget_firstMean hf hF hB)
    push_cast
    linarith only [h,h2]

#print axioms variance_tensor_centers

end
end PC2675Fluctuation

