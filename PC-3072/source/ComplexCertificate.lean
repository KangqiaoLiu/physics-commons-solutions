import LocalRowCertificate
import Mathlib.Analysis.Complex.Basic

open scoped Matrix

namespace PC3072LocalCertificate

-- All later powers for the tested rows vanish already at power four.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem cert4 : target3 * raising = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem all_row_certificates (m : ℕ) :
    ∃ C : Matrix (Fin 25) (Fin 23) ℤ, tests * raising ^ m = C * ground := by
  match m with
  | 0 => exact ⟨coeff0, by simpa using cert0⟩
  | 1 => exact ⟨coeff1, by simpa using row_certificate1⟩
  | 2 =>
    refine ⟨coeff2, ?_⟩
    rw [pow_succ, pow_one, ← Matrix.mul_assoc, row_certificate2]
  | 3 =>
    refine ⟨coeff3, ?_⟩
    rw [pow_succ, pow_succ, pow_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, row_certificate3]
  | n + 4 =>
    refine ⟨0, ?_⟩
    have e : tests * raising ^ 4 = 0 := by
      rw [show (4 : ℕ) = 3 + 1 by decide, pow_succ,
        show (3 : ℕ) = 2 + 1 by decide, pow_succ,
        show (2 : ℕ) = 1 + 1 by decide, pow_succ, pow_one,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, step1, step2, step3, cert4]
    rw [Nat.add_comm, pow_add, ← Matrix.mul_assoc, e, Matrix.zero_mul, Matrix.zero_mul]

theorem complex_certificate {v : Fin 27 → ℂ}
    (h : ground.map (Int.castRingHom ℂ) *ᵥ v = 0) (m : ℕ) :
    tests.map (Int.castRingHom ℂ) *ᵥ
      (raising.map (Int.castRingHom ℂ)) ^ m *ᵥ v = 0 := by
  obtain ⟨C, e⟩ := all_row_certificates m
  have f := congrArg (fun M : Matrix (Fin 25) (Fin 27) ℤ => M.map (Int.castRingHom ℂ)) e
  simp only [Matrix.map_mul, Matrix.map_pow] at f
  rw [Matrix.mulVec_mulVec, f, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

#print axioms cert4
#print axioms all_row_certificates
#print axioms complex_certificate
end PC3072LocalCertificate
