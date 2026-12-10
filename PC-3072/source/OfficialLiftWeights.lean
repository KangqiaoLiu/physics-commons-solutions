import OfficialKernelScalars

open PC003072 Matrix
open scoped Matrix
namespace PC3072OfficialBridge

noncomputable section

/-- Equal-charge common kernel vectors share a single eigenvalue for any
operator in the official lifted algebra. No nonzero assumption is needed. -/
theorem official_lift_shares_charge {bc : Boundary} {n : ℕ} {H : Operator n}
    (hH : H ∈ liftedAlgebra bc n) {v w : State n}
    (hv : v ∈ officialCommonKernel bc n) (hw : w ∈ officialCommonKernel bc n)
    {q : ℂ} (hZv : (totalZ n).toEuclideanLin v = q • v)
    (hZw : (totalZ n).toEuclideanLin w = q • w) :
    ∃ c : ℂ, H.toEuclideanLin v = c • v ∧ H.toEuclideanLin w = c • w := by
  let T : Subalgebra ℂ (Operator n) :=
    { carrier := {A | ∃ c : ℂ, A.toEuclideanLin v = c • v ∧ A.toEuclideanLin w = c • w}
      zero_mem' := ⟨0, by simp⟩
      one_mem' := ⟨1, by simp⟩
      add_mem' := by
        rintro A B ⟨a, av, aw⟩ ⟨b, bv, bw⟩
        exact ⟨a+b, by simp [av,bv,add_smul], by simp [aw,bw,add_smul]⟩
      mul_mem' := by
        rintro A B ⟨a,av,aw⟩ ⟨b,bv,bw⟩
        exact ⟨b*a, by simp [Matrix.toLpLin_mul_same,bv,av,smul_smul],
          by simp [Matrix.toLpLin_mul_same,bw,aw,smul_smul]⟩
      algebraMap_mem' c := ⟨c, by simp [Algebra.algebraMap_eq_smul_one],
        by simp [Algebra.algebraMap_eq_smul_one]⟩ }
  have hsub : liftedAlgebra bc n ≤ T := by
    unfold liftedAlgebra
    apply Algebra.adjoin_le
    intro M hM
    rcases hM with hB | hZ
    · obtain ⟨c,hc⟩ := bond_uniform_on_commonKernel hB
      exact ⟨c,hc v hv,hc w hw⟩
    · rcases Set.mem_singleton_iff.mp hZ with rfl
      exact ⟨q,hZv,hZw⟩
  exact hsub hH

/-- The charge sector supported by a vector exactly specifies its total-Z
eigenvalue; the implication also holds at coordinates where it vanishes. -/
theorem weight_eigen_of_support {n : ℕ} (v : Config n → ℂ) (q : ℂ)
    (hv : ∀ s, v s ≠ 0 → (∑ j : Fin n, spinZ (s j)) = q) :
    (totalZ n).toEuclideanLin (WithLp.toLp 2 v) =
      q • (WithLp.toLp 2 v : State n) := by
  apply WithLp.ofLp_injective 2
  change totalZ n *ᵥ v = q • v
  funext s
  rw [totalZ, Matrix.mulVec_diagonal]
  change (∑ j : Fin n, spinZ (s j)) * v s = q * v s
  by_cases h : v s = 0
  · simp [h]
  · rw [hv s h]

#print axioms official_lift_shares_charge
#print axioms weight_eigen_of_support
end
end PC3072OfficialBridge
