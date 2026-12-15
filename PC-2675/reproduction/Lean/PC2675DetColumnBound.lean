import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Normed.Ring.Int

open Matrix
open scoped BigOperators

namespace PC2675Pressure

/-- Expanding a product of nonnegative column sums includes every term in the Leibniz formula.
This bound works for arbitrary matrices; it never assumes disorder preserves normality. -/
theorem norm_det_le_prod_colSum {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    ‖M.det‖ ≤ ∏ i : ι, ∑ j : ι, ‖M j i‖ := by
  classical
  let e : Equiv.Perm ι ↪ (ι → ι) :=
    ⟨fun σ => σ, fun σ τ h => Equiv.ext (congrFun h)⟩
  rw [Matrix.det_apply']
  calc
    ‖∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, M (σ i) i‖ ≤
      ∑ σ : Equiv.Perm ι, ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, M (σ i) i‖ :=
        norm_sum_le _ _
    _ = ∑ σ : Equiv.Perm ι, ∏ i, ‖M (σ i) i‖ := by
      apply Finset.sum_congr rfl
      intro σ _
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs <;> simp [hs, norm_prod]
    _ = ∑ f ∈ Finset.univ.map e, ∏ i, ‖M (f i) i‖ := by rw [Finset.sum_map]; rfl
    _ ≤ ∑ f : ι → ι, ∏ i, ‖M (f i) i‖ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro f _ _
      exact Finset.prod_nonneg (fun _ _ => norm_nonneg _)
    _ = ∏ i : ι, ∑ j : ι, ‖M j i‖ := (Fintype.prod_sum (fun i j => ‖M j i‖)).symm

#print axioms norm_det_le_prod_colSum
end PC2675Pressure
