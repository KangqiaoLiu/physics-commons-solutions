import PC2675DetNorm

open Matrix
open scoped Matrix.Norms.L2Operator

namespace PC2675Fluctuation
noncomputable section

/-- Away from the clean eigenvalues, multiplying by the diagonal inverse
reduces the log-determinant comparison to one perturbation of the identity. -/
theorem diagonal_logdet_compare (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (u : ι → ℂ) (B : Matrix ι ι ℂ) (η δ : ℝ) (hη : 0 < η)
    (hu : ∀ i, η ≤ ‖u i‖) (hB : ‖B‖ ≤ δ) (hsmall : δ/η < 1) :
    (diagonal u+B).det ≠ 0 ∧
    |Real.log ‖(diagonal u+B).det‖ - ∑ i, Real.log ‖u i‖| ≤
      -(Fintype.card ι : ℝ)*Real.log (1-δ/η) := by
  let D := diagonal u
  let Dinv : Matrix ι ι ℂ := diagonal (fun i => (u i)⁻¹)
  let C := B*Dinv
  have hn (i : ι) : 0 < ‖u i‖ := hη.trans_le (hu i)
  have hInvD : Dinv*D=1 := by
    dsimp only [Dinv,D]
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases h : i=j
    · subst j
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      exact inv_mul_cancel₀ (norm_pos_iff.mp (hn i))
    · simp [h]
  have hN : ‖Dinv‖ ≤ η⁻¹ := by
    dsimp only [Dinv]
    rw [l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hη.le)).2
    intro i
    rw [norm_inv]
    exact (inv_le_inv₀ (hn i) hη).2 (hu i)
  have hC : ‖C‖ ≤ δ/η := by
    rw [div_eq_mul_inv]
    exact (norm_mul_le B Dinv).trans
      (mul_le_mul hB hN (norm_nonneg _) ((norm_nonneg _).trans hB))
  have hFactor : (1+C)*D=diagonal u+B := by
    rw [add_mul, one_mul, show C*D=B*(Dinv*D) by rw [← mul_assoc], hInvD, mul_one]
  obtain ⟨hcd,hlog⟩ := log_det_near_identity_abs C hsmall hC
  have hD : D.det ≠ 0 := by
    rw [show D.det=∏ i, u i by exact Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 (fun i _ => norm_pos_iff.mp (hn i))
  rw [← hFactor, Matrix.det_mul, norm_mul, Real.log_mul
    (norm_ne_zero_iff.mpr hcd) (norm_ne_zero_iff.mpr hD)]
  have hlogD : Real.log ‖D.det‖ = ∑ i, Real.log ‖u i‖ := by
    dsimp only [D]
    rw [Matrix.det_diagonal,norm_prod]
    exact Real.log_prod (fun i _ => (hn i).ne')
  rw [hlogD, add_sub_cancel_right]
  exact ⟨mul_ne_zero hcd hD,hlog⟩

#print axioms diagonal_logdet_compare

end
end PC2675Fluctuation

