import TowerRecurrence

namespace AKLTSingleLiftAux
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Locality and the recurrence require no extension of the physical tower
beyond its last nonzero state. -/
theorem iterBracket_on_truncated_tower
    (Q H : V →ₗ[ℂ] V) (w : ℕ → V) (e : ℕ → ℂ) (N : ℕ)
    (hq : ∀ n < N, Q (w n) = w (n+1))
    (he : ∀ n ≤ N, H (w n) = e n • w n)
    (k n : ℕ) (h : n+k ≤ N) :
    iterBracket Q H k (w n) = delta k e n • w (n+k) := by
  induction k generalizing n with
  | zero => simpa [iterBracket, delta] using he n (by omega)
  | succ k ih =>
    simp only [iterBracket, LinearMap.sub_apply, LinearMap.comp_apply, delta]
    rw [hq n (by omega), ih (n+1) (by omega), ih n (by omega), map_smul,
      hq (n+k) (by omega)]
    have h₁ : n+1+k = n+(k+1) := by omega
    have h₂ : n+k+1 = n+(k+1) := by omega
    rw [h₁, h₂, sub_smul]

theorem truncated_tower_affine
    (Q H : V →ₗ[ℂ] V) (w : ℕ → V) (e : ℕ → ℂ) (m N : ℕ)
    (hq : ∀ n < N, Q (w n) = w (n+1))
    (he : ∀ n ≤ N, H (w n) = e n • w n)
    (hm : 2 ≤ m) (hnil : iterBracket Q H m = 0)
    (hnz : ∀ k ≤ N, w k ≠ 0)
    (a b : ℂ) (hfirst : ∀ n < m, n ≤ N → e n = a+b*(n:ℂ)) :
    ∀ n ≤ N, e n = a+b*(n:ℂ) := by
  apply affine_extension m N hm e a b hfirst
  intro n hn
  have h := iterBracket_on_truncated_tower Q H w e N hq he m n hn
  rw [hnil, LinearMap.zero_apply] at h
  exact (smul_eq_zero.mp h.symm).resolve_right (hnz (n+m) hn)

#print axioms truncated_tower_affine
end AKLTSingleLiftAux
