import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith

open scoped Matrix ComplexOrder
open Matrix

namespace AKLTSingleLiftAux

/-- A coordinatewise criterion that is stable under matrix application and
sums, used for the configurations with two adjacent minus signs. -/
def RowsPreserve {ι R : Type*} [Zero R] (Q : Matrix ι ι R) (S : Set ι) : Prop :=
  ∀ i ∈ S, ∀ j ∉ S, Q i j = 0

theorem rowsPreserve_mulVec {ι R : Type*} [Fintype ι] [Semiring R]
    {Q : Matrix ι ι R} {S : Set ι} (hQ : RowsPreserve Q S)
    {v : ι → R} (hv : ∀ i ∈ S, v i = 0) :
    ∀ i ∈ S, (Q *ᵥ v) i = 0 := by
  classical
  intro i hi
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j ∈ S
  · rw [hv j hj, mul_zero]
  · rw [hQ i hi j hj, zero_mul]

theorem rowsPreserve_pow_mulVec {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    {Q : Matrix ι ι R} {S : Set ι} (hQ : RowsPreserve Q S)
    {v : ι → R} (hv : ∀ i ∈ S, v i = 0) (n : ℕ) :
    ∀ i ∈ S, (Q ^ n *ᵥ v) i = 0 := by
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    exact rowsPreserve_mulVec hQ ih

/-- If an orthogonal projector fixes a coordinate ket, every vector it
annihilates vanishes at that coordinate. This uses the actual Hermitian
condition rather than a real-matrix shortcut. -/
theorem coord_zero_of_hermitian_fixed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) (hP : P.IsHermitian) (i : ι) (v : ι → ℂ)
    (hfix : P *ᵥ Pi.single i 1 = Pi.single i 1) (hzero : P *ᵥ v = 0) :
    v i = 0 := by
  have hrow : star (Pi.single i (1 : ℂ)) ᵥ* P = star (Pi.single i (1 : ℂ)) := by
    have h := Matrix.star_mulVec P (Pi.single i (1 : ℂ))
    rw [hfix, hP.eq] at h
    exact h.symm
  have he : star (Pi.single i (1 : ℂ)) ⬝ᵥ v = 0 := by
    conv_lhs => rw [← hrow, ← Matrix.dotProduct_mulVec, hzero]
    simp
  have hs : star ((Pi.single i (1 : ℂ)) : ι → ℂ) = Pi.single i (1 : ℂ) := by
    ext j
    by_cases h : j = i <;> simp [h]
  simpa [hs, single_dotProduct] using he

/-- An embedded Hermitian idempotent is positive semidefinite. -/
theorem projection_psd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) (h : P.IsHermitian) (hP : P * P = P) :
    P.PosSemidef := by
  have h' := Matrix.posSemidef_conjTranspose_mul_self P
  rwa [h.eq, hP] at h'

/-- A positive-semidefinite two-term sum has the intersection kernel. -/
theorem kernel_add_psd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q : Matrix ι ι ℂ) (hP : P.PosSemidef) (hQ : Q.PosSemidef) (v : ι → ℂ)
    (hv : (P + Q) *ᵥ v = 0) :
    P *ᵥ v = 0 ∧ Q *ᵥ v = 0 := by
  have hp := hP.dotProduct_mulVec_nonneg v
  have hq := hQ.dotProduct_mulVec_nonneg v
  have hsum : star v ⬝ᵥ (P *ᵥ v) + star v ⬝ᵥ (Q *ᵥ v) = 0 := by
    rw [← dotProduct_add, ← Matrix.add_mulVec, hv]
    simp
  have h₁ : star v ⬝ᵥ (P *ᵥ v) ≤ 0 :=
    le_trans (le_add_of_nonneg_right hq) hsum.le
  have h₂ : star v ⬝ᵥ (Q *ᵥ v) ≤ 0 :=
    le_trans (le_add_of_nonneg_left hp) hsum.le
  exact ⟨hP.dotProduct_mulVec_zero_iff.mp (le_antisymm h₁ hp),
    hQ.dotProduct_mulVec_zero_iff.mp (le_antisymm h₂ hq)⟩

/-- The common projector kernel, and every raised vector from it, vanish
on the coordinates tested by a fixed projector. The raising matrix must
never send a coordinate outside this set into the set. -/
theorem raised_kernel_coordinate_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q R : Matrix ι ι ℂ) (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (S : Set ι) (hfix : ∀ i ∈ S, P *ᵥ Pi.single i 1 = Pi.single i 1)
    (hR : RowsPreserve R S) (g : ι → ℂ) (hg : (P + Q) *ᵥ g = 0)
    (m : ℕ) : ∀ i ∈ S, (R ^ m *ᵥ g) i = 0 := by
  refine rowsPreserve_pow_mulVec hR (fun i hi => ?_) m
  exact coord_zero_of_hermitian_fixed P hP.1 i g (hfix i hi) (kernel_add_psd P Q hP hQ g hg).1

#print axioms raised_kernel_coordinate_zero
#print axioms kernel_add_psd
#print axioms coord_zero_of_hermitian_fixed
#print axioms rowsPreserve_pow_mulVec
end AKLTSingleLiftAux
