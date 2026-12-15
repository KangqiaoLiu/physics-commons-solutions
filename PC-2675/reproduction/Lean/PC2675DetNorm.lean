import PC2675SpectralPotential
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset

open Matrix Polynomial
open scoped Matrix.Norms.L2Operator

namespace PC2675Fluctuation
noncomputable section

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem complex_roots_card (A : Matrix ι ι ℂ) : A.charpoly.roots.card = Fintype.card ι := by
  rw [← (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim]

theorem norm_charpoly_root_le (A : Matrix ι ι ℂ) {z : ℂ} (hz : z ∈ A.charpoly.roots) :
    ‖z‖ ≤ ‖A‖ :=
  spectrum.norm_le_norm_of_mem (Matrix.mem_spectrum_of_isRoot_charpoly (isRoot_of_mem_roots hz))

theorem norm_det_le_opNorm_pow (A : Matrix ι ι ℂ) {C : ℝ} (hC : ‖A‖ ≤ C) :
    ‖A.det‖ ≤ C^(Fintype.card ι) := by
  rw [Matrix.det_eq_prod_roots_charpoly, norm_multiset_prod_eq, ← complex_roots_card A]
  have h := Multiset.prod_map_le_prod_map₀ (s := A.charpoly.roots) (fun z => ‖z‖) (fun _ => C)
    (fun z _ => norm_nonneg z) (fun _ hz => (norm_charpoly_root_le A hz).trans hC)
  simpa only [Multiset.map_const', Multiset.prod_replicate] using h

theorem norm_det_one_add_lower (B : Matrix ι ι ℂ) {ε : ℝ} (hε : ε < 1) (hB : ‖B‖ ≤ ε) :
    (1-ε)^(Fintype.card ι) ≤ ‖(1 + B).det‖ := by
  have hRel : B-(-1:ℂ) • 1 = 1+B := by simp [sub_neg_eq_add,add_comm]
  have hN := norm_det_sub_smul_eq_eval B (-1)
  rw [hRel] at hN
  rw [hN, (IsAlgClosed.splits B.charpoly).eval_eq_prod_roots_of_monic B.charpoly_monic,
    norm_multiset_prod_eq, Multiset.map_map, ← complex_roots_card B]
  have hM := Multiset.prod_map_le_prod_map₀ (s := B.charpoly.roots)
    (fun _ => 1-ε) (fun z => ‖(-1:ℂ)-z‖) (fun _ _ => sub_nonneg.mpr hε.le)
    (fun z hz => by
      have ht := norm_sub_norm_le (-1:ℂ) z
      simp only [norm_neg, norm_one] at ht
      linarith only [ht,(norm_charpoly_root_le B hz).trans hB])
  simpa only [Multiset.map_const', Multiset.prod_replicate, Function.comp_apply] using hM

theorem log_det_near_identity_abs (B : Matrix ι ι ℂ) {ε : ℝ} (hε : ε < 1) (hB : ‖B‖ ≤ ε) :
    (1+B).det ≠ 0 ∧ |Real.log ‖(1+B).det‖| ≤ -(Fintype.card ι : ℝ)*Real.log (1-ε) := by
  have h0 : 0 ≤ ε := (norm_nonneg B).trans hB
  have hp : 0 < 1-ε := sub_pos.mpr hε
  have hlo := norm_det_one_add_lower B hε hB
  have hn : 0 < ‖(1+B).det‖ := (pow_pos hp _).trans_le hlo
  have hup := norm_det_le_opNorm_pow (1+B) ((norm_add_le _ _).trans
    (by simpa only [norm_one] using add_le_add le_rfl hB : ‖(1 : Matrix ι ι ℂ)‖+‖B‖ ≤ 1+ε))
  have hL := Real.log_le_log (pow_pos hp _) hlo
  have hU := Real.log_le_log hn hup
  have hd : 0 < 1+ε := by positivity
  have hRatio : Real.log (1+ε) + Real.log (1-ε) ≤ 0 := by
    rw [← Real.log_mul hd.ne' hp.ne', ← Real.log_one]
    exact Real.log_le_log (mul_pos hd hp) (by nlinarith only [sq_nonneg ε])
  rw [Real.log_pow] at hL hU
  refine ⟨norm_pos_iff.mp hn, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith only [hL]
  · have hh := mul_le_mul_of_nonneg_left hRatio (show 0 ≤ (Fintype.card ι:ℝ) by positivity)
    nlinarith only [hU,hh]

/-- Diagonal factorization provides an upper bound with uniform error at fixed
cutoff. Unlike a singular-value or normality argument on the dirty matrix, the
bound only uses its explicit clean diagonal and the norm of its perturbation. -/
theorem clipped_diagonal_logdet_upper (u : ι → ℂ) (B : Matrix ι ι ℂ) (τ δ : ℝ)
    (hτ : 0 < τ) (hB : ‖B‖ ≤ δ) (hdet : (diagonal u+B).det ≠ 0) :
    Real.log ‖(diagonal u+B).det‖ ≤ (∑ i, Real.log (max τ ‖u i‖)) +
      (Fintype.card ι : ℝ)*Real.log (1+δ/τ) := by
  let s := fun i : ι => max τ ‖u i‖
  let S : Matrix ι ι ℂ := diagonal (fun i => (s i:ℂ))
  let T : Matrix ι ι ℂ := diagonal (fun i => ((s i)⁻¹:ℝ))
  let A := diagonal u+B
  have hs (i : ι) : 0 < s i := hτ.trans_le (le_max_left _ _)
  have hTS : T*S = 1 := by
    rw [show T*S = diagonal (fun i => ((((s i)⁻¹*s i:ℝ)):ℂ)) by
      simp only [T,S,diagonal_mul_diagonal,Complex.ofReal_mul]]
    ext i j
    by_cases h : i=j
    · subst j
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Complex.ofReal_mul, Complex.ofReal_inv]
      exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hs i).ne')
    · simp [h]
  have hT : ‖T‖ ≤ τ⁻¹ := by
    dsimp only [T]
    rw [l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hτ.le)).2
    intro i
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hs i).le)]
    exact inv_le_inv₀ (hs i) hτ |>.2 (le_max_left _ _)
  have hD : ‖diagonal u*T‖ ≤ 1 := by
    dsimp only [T]
    rw [diagonal_mul_diagonal,l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).2
    intro i
    rw [norm_mul,Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hs i).le)]
    exact (mul_inv_le_iff₀ (hs i)).2 (by simp [s])
  have hC : ‖A*T‖ ≤ 1+δ/τ := by
    dsimp only [A]
    rw [add_mul,div_eq_mul_inv]
    exact (norm_add_le _ _).trans (add_le_add hD
      ((norm_mul_le _ _).trans (mul_le_mul hB hT (norm_nonneg _) ((norm_nonneg _).trans hB))))
  have he : A*T*S=A := by rw [mul_assoc,hTS,mul_one]
  have hDetEq : (A*T).det*S.det=A.det := by rw [← Matrix.det_mul, he]
  have hA' : 0 < ‖A.det‖ := norm_pos_iff.mpr hdet
  have hFirst : (A*T).det ≠ 0 := by
    intro hzero
    rw [hzero,zero_mul] at hDetEq
    exact hdet hDetEq.symm
  have hSecond : S.det ≠ 0 := by
    intro hzero
    rw [hzero,mul_zero] at hDetEq
    exact hdet hDetEq.symm
  have hlogS : Real.log ‖S.det‖ = ∑ i, Real.log (s i) := by
    dsimp only [S]
    rw [det_diagonal,norm_prod]
    simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hs _)]
    exact Real.log_prod (fun i _ => (hs i).ne')
  have hlogC := Real.log_le_log (norm_pos_iff.mpr hFirst) (norm_det_le_opNorm_pow _ hC)
  rw [Real.log_pow] at hlogC
  change Real.log ‖A.det‖ ≤ _
  rw [← hDetEq, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hFirst) (norm_ne_zero_iff.mpr hSecond),hlogS]
  exact (add_le_add hlogC le_rfl).trans_eq (by rw [add_comm])

#print axioms log_det_near_identity_abs
#print axioms clipped_diagonal_logdet_upper
end
end
end PC2675Fluctuation
