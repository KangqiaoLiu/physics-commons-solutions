import PC2675SiteDelete
import PC2675DetColumnBound

open Filter MeasureTheory Matrix Set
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

/-- Number of sites times a finite energy/disorder-dependent bound. The bound is independent
of the shape and does not require any non-Hermitian spectral convergence theorem. -/
theorem sitePressure_upper (S : Finset Site) (E : ℂ) (δ : ℝ) (hδ : 0 < δ) :
    sitePressure S E δ ≤ (S.card : ℝ) * (Real.log (5+δ+‖E‖)-(Real.log δ-1)) := by
  let R := 5+δ+‖E‖
  have hR : 1 ≤ R := by dsimp [R]; linarith [hδ, norm_nonneg E]
  have hlog : ∀ᵐ ω ∂disorderLaw, siteLog S E δ ω ≤ (S.card : ℝ)*Real.log R := by
    filter_upwards [ae_noise_box] with ω hω
    have hD := PC2675Pressure.norm_det_le_prod_colSum (sitePencil S E δ ω)
    have hbound : ‖(sitePencil S E δ ω).det‖ ≤ R ^ S.card := by
      refine hD.trans ?_
      have hprod : (∏ i : S, ∑ j : S, ‖sitePencil S E δ ω j i‖) ≤ ∏ _ : S, R :=
        Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
          (fun i _ => pencil_col_bound S E δ hδ ω hω i)
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_coe] using hprod
    by_cases hz : (sitePencil S E δ ω).det = 0
    · simp [siteLog, hz, mul_nonneg (by positivity : 0 ≤ (S.card : ℝ)) (Real.log_nonneg hR)]
    · exact (Real.log_le_log (norm_pos_iff.mpr hz) hbound).trans_eq (Real.log_pow R S.card)
  have hi := (sitePencil_finite_basic S E δ hδ).2
  have hE : siteExpected S E δ ≤ (S.card : ℝ)*Real.log R := by
    exact (integral_mono_ae hi (integrable_const _) hlog).trans_eq (by simp)
  exact (sub_le_sub_right hE _).trans_eq (mul_sub _ _ _).symm

#print axioms sitePressure_upper

end
end PC002675
