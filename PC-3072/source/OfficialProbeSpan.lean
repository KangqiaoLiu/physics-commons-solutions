import OfficialTowerModes

open PC003072 Matrix
open scoped Matrix
namespace PC3072OfficialBridge
noncomputable section

/-- A witness at each coordinate of the proven injective probe map suffices
for a full spanning result, with explicit reconstruction coefficients. -/
theorem periodic_span_of_diagonal_probes {n : ℕ} (hn : 4 ≤ n) (he : Even n)
    (V : Probe n → periodicKernel n)
    (hd : ∀ i, representativeEval n (V i) i ≠ 0)
    (hz : ∀ i j, i ≠ j → representativeEval n (V i) j = 0) :
    Submodule.span ℂ (Set.range V) = ⊤ := by
  classical
  have hsp := representativeEval_injective hn he
  apply top_unique
  intro x _
  let coeff := fun i => representativeEval n x i / representativeEval n (V i) i
  have heq : x = ∑ i, coeff i • V i := by
    apply hsp
    funext j
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single j]
    · rw [map_smul]
      change representativeEval n x j = coeff j * representativeEval n (V j) j
      rw [div_mul_cancel₀ _ (hd j)]
    · intro i hi hij
      rw [map_smul]
      change coeff i * representativeEval n (V i) j = 0
      rw [hz i j hij, mul_zero]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  rw [heq]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

#print axioms periodic_span_of_diagonal_probes
end
end PC3072OfficialBridge
