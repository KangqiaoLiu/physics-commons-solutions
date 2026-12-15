import PC2675AxisSine
import PC2675DetLower

open Filter MeasureTheory Matrix Set
open scoped Matrix.Norms.L2Operator
open PC002675 PC2675Fluctuation PC2675Averaging

namespace PC2675Zero
noncomputable section

def modalNoise (n : ℕ) (δ : ℝ) (ω : Disorder) : Matrix (Grid n) (Grid n) ℂ :=
  (gridUnitary n)ᴴ*gridNoise n δ ω*gridUnitary n

theorem modalNoise_opNorm_le {n : ℕ} (δ : ℝ) (hδ : 0 ≤ δ) (ω : Disorder)
    (hω : ∀ p, ω p ∈ Icc (-1:ℝ) 1) : ‖modalNoise n δ ω‖ ≤ δ := by
  change ‖star (gridUnitary n) * gridNoise n δ ω * gridUnitary n‖ ≤ δ
  rw [CStarRing.norm_mul_mem_unitary _ (gridUnitary_mem n),
    CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (gridUnitary_mem n))]
  exact gridNoise_opNorm_le n δ hδ ω hω

theorem modal_axisPencil (n : ℕ) (E : ℂ) (δ : ℝ) (ω : Disorder) :
    (gridUnitary n)ᴴ * (gridClean n+gridNoise n δ ω-E • 1) * gridUnitary n =
      diagonal (fun p => gridMode p-E) + modalNoise n δ ω := by
  let U := gridUnitary n
  have hu : Uᴴ*U=1 := (gridUnitary_mem n).1
  have hc : Uᴴ*gridClean n*U = diagonal (gridMode (n := n)) := by
    rw [mul_assoc, gridClean_mul_gridUnitary]
    change Uᴴ*(U*diagonal (gridMode (n := n)))=_
    rw [← mul_assoc,hu,one_mul]
  have hi : Uᴴ*(E • 1)*U = E • 1 := by
    rw [mul_smul_comm, mul_one, smul_mul_assoc, hu]
  have hd : diagonal (gridMode (n := n)) - E • 1 =
      diagonal (fun p => gridMode p-E) := by
    ext p q
    by_cases h : p=q <;> simp [h]
  change Uᴴ * (gridClean n+gridNoise n δ ω-E • 1) * U = _
  rw [mul_sub,sub_mul,mul_add,add_mul,hc,hi, ← sub_add_eq_add_sub,hd]
  rfl

theorem axisPencil_det_modal (n : ℕ) (E : ℂ) (δ : ℝ) (ω : Disorder) :
    (sitePencil (axisSquare n) E δ ω).det =
      (diagonal (fun p => gridMode p-E) + modalNoise n δ ω).det := by
  let U := gridUnitary n
  let P := gridClean n+gridNoise n δ ω-E • 1
  have hu : Uᴴ*U=1 := (gridUnitary_mem n).1
  have hUdet : Uᴴ.det*U.det=1 := by rw [← Matrix.det_mul,hu,Matrix.det_one]
  have hd : (Uᴴ*P*U).det=P.det := by
    simp only [Matrix.det_mul]
    rw [mul_right_comm, hUdet, one_mul]
  rw [← modal_axisPencil, hd]
  dsimp only [P]
  rw [← axisPencil_reindex_grid]
  exact (Matrix.det_submatrix_equiv_self (axisIndex n) _).symm

theorem ae_frozen_noise_box : ∀ᵐ ω ∂disorderLaw, ∀ p, ω p ∈ Icc (-1:ℝ) 1 := by
  rw [ae_all_iff]
  intro p
  have hh : MeasurePreserving (fun ω => ω p) disorderLaw unitUniform :=
    measurePreserving_eval_infinitePi (fun _ : Site => unitUniform) p
  exact hh.quasiMeasurePreserving.ae uniformReal_ae_mem

theorem axis_expected_logdet_upper (n : ℕ) (hn : 0 < n) (E : ℂ) (δ τ : ℝ)
    (hδ : 0 < δ) (hτ : 0 < τ) :
    siteExpected (axisSquare n) E δ ≤ (∑ p : Grid n, Real.log (max τ ‖gridMode p-E‖)) +
      (n:ℝ)^2 * Real.log (1+δ/τ) := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨hne,hInt⟩ := sitePencil_finite_basic (axisSquare n) E δ hδ
  have hBound : ∀ᵐ ω ∂disorderLaw, siteLog (axisSquare n) E δ ω ≤
      (∑ p : Grid n, Real.log (max τ ‖gridMode p-E‖))+(n:ℝ)^2*Real.log (1+δ/τ) := by
    filter_upwards [hne,ae_frozen_noise_box] with ω hω hBox
    rw [axisPencil_det_modal] at hω
    have h := clipped_diagonal_logdet_upper (fun p : Grid n => gridMode p-E)
      (modalNoise n δ ω) τ δ hτ (modalNoise_opNorm_le δ hδ.le ω hBox) hω
    unfold siteLog
    rw [axisPencil_det_modal]
    simpa only [Grid, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, pow_two] using h
  exact (integral_mono_ae hInt (integrable_const _) hBound).trans_eq (by simp)

theorem axis_logdet_compare_off (n : ℕ) (hn : 0 < n) (E : ℂ) (δ η : ℝ)
    (hδ : 0 < δ) (hη : 0 < η) (hsmall : δ/η < 1)
    (hE : ∀ p : Grid n, η ≤ ‖gridMode p-E‖) (ω : Disorder)
    (hω : ∀ p, ω p ∈ Icc (-1:ℝ) 1) :
    |siteLog (axisSquare n) E δ ω - ∑ p : Grid n, Real.log ‖gridMode p-E‖| ≤
      -(n:ℝ)^2*Real.log (1-δ/η) := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have h := (diagonal_logdet_compare (Grid n) (fun p => gridMode p-E) (modalNoise n δ ω)
    η δ hη hE (modalNoise_opNorm_le δ hδ.le ω hω) hsmall).2
  unfold siteLog
  rw [axisPencil_det_modal]
  simpa only [Grid,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,pow_two] using h

#print axioms axis_expected_logdet_upper
#print axioms axis_logdet_compare_off

end
end PC2675Zero

