import Mathlib

/- Abstract recurrence used in Section 4 of PROOF.md.
   This file is not the registered PC-3072 theorem. -/
namespace AKLTSingleLiftAux

def delta {R : Type*} [Sub R] : ℕ → (ℕ → R) → ℕ → R
  | 0, f, n => f n
  | k + 1, f, n => delta k f (n + 1) - delta k f n

theorem delta_sub {R : Type*} [AddCommGroup R] (k : ℕ) (f g : ℕ → R) (n : ℕ) :
    delta k (fun j => f j - g j) n = delta k f n - delta k g n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [delta, ih]
    abel

theorem delta_last {R : Type*} [AddCommGroup R] (k n : ℕ) (f : ℕ → R)
    (h : ∀ j < k, f (n+j) = 0) :
    delta k f n = f (n+k) := by
  induction k generalizing n with
  | zero => simp [delta]
  | succ k ih =>
      have ha : ∀ j < k, f ((n+1)+j) = 0 := by
        intro j hj
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h (j+1) (by omega)
      have hb : ∀ j < k, f (n+j) = 0 := fun j hj => h j (by omega)
      simp only [delta, ih (n+1) ha, ih n hb, h k (by omega), sub_zero]
      congr 1
      omega

theorem delta_affine (k : ℕ) (hk : 2 ≤ k) (a b : ℂ) (n : ℕ) :
    delta k (fun j => a + b * (j : ℂ)) n = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m+2 := ⟨k-2, by omega⟩
  clear hk
  induction m generalizing n with
  | zero => simp [delta, Nat.cast_add]; ring
  | succ m ih =>
    have e : m+1+2 = (m+2)+1 := by omega
    rw [e, delta, ih, ih, sub_self]

theorem affine_extension (m N : ℕ) (hm : 2 ≤ m) (f : ℕ → ℂ) (a b : ℂ)
    (hfirst : ∀ n < m, n ≤ N → f n = a+b*(n:ℂ))
    (hdelta : ∀ n, n+m ≤ N → delta m f n = 0) :
    ∀ n ≤ N, f n = a+b*(n:ℂ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hnm : n < m
    · exact hfirst n hnm hn
    let t := n-m
    have ht : t+m=n := by dsimp [t]; omega
    have hh : ∀ j < m, (f (t+j) - (a+b*((t+j:ℕ):ℂ))) = 0 := by
      intro j hj
      rw [ih (t+j) (by omega) (by omega), sub_self]
    have e := delta_last m t (fun j => f j - (a+b*(j:ℂ))) hh
    rw [delta_sub, hdelta t (by omega), delta_affine m hm, sub_self, ht] at e
    exact sub_eq_zero.mp e.symm

section
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def iterBracket (Q H : V →ₗ[ℂ] V) : ℕ → V →ₗ[ℂ] V
  | 0 => H
  | k+1 => (iterBracket Q H k).comp Q - Q.comp (iterBracket Q H k)

theorem square_zero_gives_bracket_cube_zero (Q H : V →ₗ[ℂ] V)
    (hsq : Q.comp Q = 0) : iterBracket Q H 3 = 0 := by
  have hsq' (v : V) : Q (Q v) = 0 := by
    change (Q.comp Q) v = 0
    rw [hsq, LinearMap.zero_apply]
  ext v
  simp [iterBracket, LinearMap.comp_apply, map_sub, hsq']

theorem iterBracket_on_tower (Q H : V →ₗ[ℂ] V) (w : ℕ → V) (e : ℕ → ℂ)
    (hq : ∀ n, Q (w n) = w (n+1))
    (he : ∀ n, H (w n) = e n • w n)
    (k n : ℕ) :
    iterBracket Q H k (w n) = delta k e n • w (n+k) := by
  induction k generalizing n with
  | zero => simpa [iterBracket, delta] using he n
  | succ k ih =>
    simp only [iterBracket, LinearMap.sub_apply, LinearMap.comp_apply, delta]
    rw [hq, ih, ih, map_smul, hq, sub_smul]
    have h1 : n + 1 + k = n + (k + 1) := by omega
    have h2 : n + k + 1 = n + (k + 1) := by omega
    rw [h1,h2]

theorem nilpotent_commutator_forces_affine
    (Q H : V →ₗ[ℂ] V) (w : ℕ → V) (e : ℕ → ℂ)
    (hq : ∀ n, Q (w n) = w (n+1))
    (he : ∀ n, H (w n) = e n • w n)
    (m N : ℕ) (hm : 2 ≤ m)
    (hnil : iterBracket Q H m = 0)
    (hnz : ∀ k ≤ N, w k ≠ 0)
    (a b : ℂ) (hfirst : ∀ n < m, n ≤ N → e n = a+b*(n:ℂ)) :
    ∀ n ≤ N, e n = a+b*(n:ℂ) := by
  apply affine_extension m N hm e a b hfirst
  intro n hn
  have h := iterBracket_on_tower Q H w e hq he m n
  rw [hnil, LinearMap.zero_apply] at h
  exact (smul_eq_zero.mp h.symm).resolve_right (hnz (n+m) hn)

end

#print axioms square_zero_gives_bracket_cube_zero
#print axioms nilpotent_commutator_forces_affine
end AKLTSingleLiftAux
