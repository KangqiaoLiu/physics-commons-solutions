import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Module.End
import Mathlib.Tactic.Abel
import CommutingNilpotents

namespace PC3072LocalBracket
open scoped BigOperators
noncomputable section
variable {R : Type*} [Ring R] [Algebra ℂ R]

def bracket (A : R) : R →ₗ[ℂ] R :=
  LinearMap.mulRight ℂ A - LinearMap.mulLeft ℂ A

@[simp] theorem bracket_apply (A X : R) : bracket A X = X*A - A*X := rfl

def bracketLinear : R →ₗ[ℂ] (R →ₗ[ℂ] R) where
  toFun := bracket
  map_add' A B := by ext X; simp only [bracket_apply, LinearMap.add_apply, mul_add, add_mul]; abel
  map_smul' c A := by ext X; simp [bracket_apply, mul_smul_comm, smul_mul_assoc, smul_sub]

theorem bracket_commute (A B : R) (h : Commute A B) : Commute (bracket A) (bracket B) := by
  change bracket A * bracket B = bracket B * bracket A
  ext X
  simp only [Module.End.mul_apply, bracket_apply, sub_mul, mul_sub]
  simp only [mul_assoc]
  have hX : A * (B * X) = B * (A * X) := by
    rw [← mul_assoc A B X, h.eq, mul_assoc]
  simp only [hX, h.eq]
  abel

theorem bracket_cube_zero (A : R) (h : A*A = 0) : bracket A ^ 3 = 0 := by
  ext X
  rw [pow_succ, pow_succ, pow_one]
  simp only [Module.End.mul_apply, bracket_apply, sub_mul, mul_sub, LinearMap.zero_apply]
  simp only [← mul_assoc, h, zero_mul]
  simp only [mul_assoc, h, mul_zero, zero_mul]
  abel

theorem pow_apply_zero (D : R →ₗ[ℂ] R) {X : R} (h : D X = 0) :
    ∀ m : ℕ, 0 < m → (D^m) X = 0 := by
  intro m hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k+1 := ⟨m-1, by omega⟩
  simp [pow_succ, Module.End.mul_apply, h]

/-- A commutator with the whole on-site sum cannot distinguish sites that
commute with the original local operator, because all site derivations commute. -/
theorem bracket_local_zero {I : Type*} [DecidableEq I]
    (t s : Finset I) (hst : s ⊆ t) (q : I → R) (X : R) (r : ℕ)
    (hs : s.card ≤ r) (hc : ∀ i j, Commute (q i) (q j))
    (hz : ∀ i, q i*q i = 0)
    (hout : ∀ i ∈ t \ s, Commute (q i) X) :
    (bracket (∑ i ∈ t, q i) ^ (2*r+1)) X = 0 := by
  let Di := fun i => bracket (q i)
  let A : R →ₗ[ℂ] R := ∑ i ∈ s, Di i
  let B : R →ₗ[ℂ] R := ∑ i ∈ t \ s, Di i
  have he : bracket (∑ i ∈ t, q i) = A+B := by
    change bracketLinear (∑ i ∈ t, q i) = A+B
    rw [map_sum]
    change (∑ i ∈ t, Di i) = A+B
    rw [← Finset.sum_sdiff hst (f := Di), add_comm]
  have hAB : Commute A B := by
    apply Commute.sum_left
    intro i hi
    apply Commute.sum_right
    intro j hj
    exact bracket_commute _ _ (hc i j)
  have hb : B X = 0 := by
    simp only [B, LinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro i hi
    simp [Di, (hout i hi).eq]
  have ha : A^(2*r+1) = 0 := by
    have he := AKLTSingleLiftAux.cube_zero_finite_sum s Di
      (fun i _ j _ => bracket_commute _ _ (hc i j)) (fun i _ => bracket_cube_zero _ (hz i))
    show A^(2*r+1) = 0
    rw [show 2*r+1 = (2*s.card+1)+(2*r+1-(2*s.card+1)) by omega, pow_add]
    change (∑ i ∈ s, Di i)^(2*s.card+1) * _ = _
    rw [he, zero_mul]
  have hpow (m : ℕ) : ((A+B)^m) X = (A^m) X := by
    induction m with
    | zero => rfl
    | succ m hm =>
      rw [pow_succ', Module.End.mul_apply, hm, LinearMap.add_apply, ← Module.End.mul_apply,
        ← Module.End.mul_apply, ← pow_succ', (hAB.pow_left m).symm.eq,
        Module.End.mul_apply, hb, map_zero, add_zero]
  rw [he, hpow, ha, LinearMap.zero_apply]

end

#print axioms bracket_local_zero

end PC3072LocalBracket
