import TruncatedTower

namespace AKLTSingleLiftAux
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A nonzero rescaling converts the coherent components to a standard ladder.
Only the raising coefficients below the top occupied weight are required. -/
theorem weighted_tower_affine
    (Q H : V →ₗ[ℂ] V) (w : ℕ → V) (e : ℕ → ℂ) (m N : ℕ)
    (hq : ∀ n < N, Q (w n) = (-2 * ((n+1 : ℕ):ℂ)) • w (n+1))
    (he : ∀ n ≤ N, H (w n) = e n • w n)
    (hm : 2 ≤ m) (hnil : iterBracket Q H m = 0)
    (hnz : ∀ k ≤ N, w k ≠ 0)
    (a b : ℂ) (hfirst : ∀ n < m, n ≤ N → e n = a+b*(n:ℂ)) :
    ∀ n ≤ N, e n = a+b*(n:ℂ) := by
  let c : ℕ → ℂ := fun n => (-2:ℂ)^n * (n.factorial : ℂ)
  have hc (n : ℕ) : c n ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast Nat.factorial_ne_zero n)
  have hcs (n : ℕ) : c n * (-2*((n+1 : ℕ):ℂ)) = c (n+1) := by
    simp only [c, pow_succ, Nat.factorial_succ, Nat.cast_mul]
    ring
  let y := fun n => c n • w n
  apply truncated_tower_affine Q H y e m N _ _ hm hnil _ a b hfirst
  · intro n hn
    simp only [y, map_smul, hq n hn, smul_smul, hcs]
  · intro n hn
    simp only [y, map_smul, he n hn, smul_smul]
    rw [mul_comm (c n)]
  · intro n hn
    exact smul_ne_zero (hc n) (hnz n hn)

#print axioms weighted_tower_affine
end AKLTSingleLiftAux
