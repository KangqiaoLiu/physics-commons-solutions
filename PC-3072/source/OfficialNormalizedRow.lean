import OfficialGroundFibers

open PC003072 Matrix
open scoped Matrix
namespace PC3072OfficialBridge
open PC3072BlockTensor
noncomputable section

/-- Exact row of the registered local embedding, normalized at a configuration.
A replacement ranges over the ordered block and never alters its exterior. -/
theorem normalized_official_block_row {n k : ℕ}
    (j : Fin n) (hk : k ≤ n) (M : Operator k) (v : Config n → ℂ) (s : Config n) :
    ((embedBlock j M *ᵥ v) s) / v s =
      ∑ t : Config k, M (coord j hk s).1 t *
        (v ((coord j hk).symm (t,(coord j hk s).2)) / v s) := by
  let e := coord j hk
  have h := embedBlock_mulVec_fiber j hk M v (e s).2 (e s).1
  change (embedBlock j M *ᵥ v) (e.symm ((e s).1,(e s).2)) =
    ∑ t : Config k, M (e s).1 t * v (e.symm (t,(e s).2)) at h
  have ee : e.symm ((e s).1,(e s).2) = s := e.symm_apply_apply s
  rw [ee] at h
  rw [h, Finset.sum_div]
  simp only [mul_div_assoc]
  rfl

/-- For a local operator the normalized row sum equals its eigenvalue, at
every configuration with nonzero amplitude. -/
theorem normalized_eigen_row_official {n k : ℕ}
    (hk : k ≤ n) (terms : Fin n → Operator k) (v : Config n → ℂ) (s : Config n)
    (E : ℂ) (hs : v s ≠ 0)
    (he : (∑ j : Fin n, embedBlock j (terms j)) *ᵥ v = E • v) :
    (∑ j : Fin n, ∑ t : Config k, terms j (coord j hk s).1 t *
      (v ((coord j hk).symm (t,(coord j hk s).2)) / v s)) = E := by
  simp_rw [← normalized_official_block_row]
  rw [← Finset.sum_div, ← Finset.sum_apply, ← Matrix.sum_mulVec, he]
  simp [hs]

#print axioms normalized_eigen_row_official
end
end PC3072OfficialBridge
