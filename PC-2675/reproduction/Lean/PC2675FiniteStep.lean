import PC2675DetCoefficient
import PC2675LogAveraging
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Filter MeasureTheory Matrix
open PC2675Averaging

namespace PC2675Deletion
noncomputable section

/-- Finite random matrix obtained by adding the real onsite perturbation required by the problem.
The deterministic matrix may include the spectral shift `-E • 1`. -/
def noiseMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (δ : ℝ) (v : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  M + Matrix.diagonal (fun i => ((δ*v i : ℝ) : ℂ))

theorem noise_insert_det {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (i : Fin (n+1)) (δ : ℝ) (v : Fin n → ℝ) (x : ℝ) :
    (noiseMatrix M δ (i.insertNth x v)).det =
    (noiseMatrix M δ (i.insertNth 0 v)).det +
      (δ : ℂ) * (x : ℂ) * (noiseMatrix (M.submatrix i.succAbove i.succAbove) δ v).det := by
  have hmap (t : ℝ) : (fun j => ((δ*i.insertNth (α := fun _ => ℝ) t v j : ℝ) : ℂ)) =
      i.insertNth (α := fun _ => ℂ) ((δ*t : ℝ) : ℂ) (fun j => ((δ*v j : ℝ) : ℂ)) := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h
      simp
  unfold noiseMatrix
  rw [hmap x, hmap 0]
  simpa only [mul_zero, Complex.ofReal_zero, Complex.ofReal_mul] using
    det_add_diagonal_insert M i ((δ*x : ℝ) : ℂ) (fun j => ((δ*v j : ℝ) : ℂ))

/-- Single-site conditioning for a disordered finite Hamiltonian. Nonvanishing of the sampled
minor is later obtained by simultaneous induction, rather than assumed for the infinite-volume law. -/
theorem noise_single_site {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (i : Fin (n+1)) (δ : ℝ) (hδ : 0 < δ) (v : Fin n → ℝ)
    (hminor : (noiseMatrix (M.submatrix i.succAbove i.succAbove) δ v).det ≠ 0) :
    let a := (noiseMatrix (M.submatrix i.succAbove i.succAbove) δ v).det
    let D := fun t : ℝ => (noiseMatrix M δ (i.insertNth t v)).det
    (∀ᵐ t ∂uniformReal, D t ≠ 0) ∧
      Integrable (fun t => Real.log ‖D t‖) uniformReal ∧
      Real.log ‖a‖ + Real.log δ - 1 ≤ ∫ t, Real.log ‖D t‖ ∂uniformReal := by
  let a := (noiseMatrix (M.submatrix i.succAbove i.succAbove) δ v).det
  let b := (noiseMatrix M δ (i.insertNth 0 v)).det
  let c := (δ : ℂ)*a
  let z := -b/c
  change (∀ᵐ t ∂uniformReal, (noiseMatrix M δ (i.insertNth t v)).det ≠ 0) ∧
    Integrable (fun t => Real.log ‖(noiseMatrix M δ (i.insertNth t v)).det‖) uniformReal ∧
    Real.log ‖a‖ + Real.log δ - 1 ≤
      ∫ t, Real.log ‖(noiseMatrix M δ (i.insertNth t v)).det‖ ∂uniformReal
  have hδC : (δ:ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hc : c ≠ 0 := mul_ne_zero hδC hminor
  have hpoly (t : ℝ) : (noiseMatrix M δ (i.insertNth t v)).det = c*((t:ℂ)-z) := by
    rw [noise_insert_det]
    change b + (δ:ℂ)*(t:ℂ)*a = c*((t:ℂ)-z)
    rw [show (δ:ℂ)*(t:ℂ)*a = c*(t:ℂ) by dsimp [c]; ring]
    dsimp only [z]
    field_simp [hc] <;> ring
  simp_rw [hpoly]
  refine ⟨(complex_root_ne_zero_ae uniformReal z).mono fun _ h => mul_ne_zero hc h,
    complex_affine_uniform_log_integrable c z hc, ?_⟩
  have hnorm : Real.log ‖c‖ = Real.log ‖a‖ + Real.log δ := by
    rw [show c = (δ:ℂ)*a from rfl, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hδ, Real.log_mul hδ.ne' (norm_ne_zero_iff.mpr hminor), add_comm]
  simpa only [hnorm] using complex_affine_uniform_log_lower c z hc

#print axioms noise_insert_det
#print axioms noise_single_site
end
end PC2675Deletion
