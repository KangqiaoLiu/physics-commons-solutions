import OfficialBondCompletion
import ExactRange

open PC003072 Matrix
open scoped Matrix
namespace PC3072OfficialBridge
open PC3072BlockTensor AKLTSingleLiftAux

noncomputable section

def kernelScalars {n : ℕ} (K : Submodule ℂ (State n)) : Subalgebra ℂ (Operator n) where
  carrier := {A | ∃ c : ℂ, ∀ v ∈ K, A.toEuclideanLin v = c • v}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨1, by simp⟩
  add_mem' := by
    rintro A B ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a+b, fun v hv => by
      rw [map_add, LinearMap.add_apply, ha v hv, hb v hv, add_smul]⟩
  mul_mem' := by
    rintro A B ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨b*a, fun v hv => by
      rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, hb v hv, map_smul, ha v hv, smul_smul]⟩
  algebraMap_mem' c := ⟨c, fun v _ => by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply]
    simp⟩

theorem compressed_kill_kernel {n k : ℕ} (j : Fin n) (hk : k ≤ n)
    (P : Operator k) {G : Operator n} (hg : G ∈ compressedAt j P)
    (v : State n) (hv : (embedBlock j P).toEuclideanLin v = 0) :
    G.toEuclideanLin v = 0 := by
  obtain ⟨h, _, rfl⟩ := hg
  simp only [embedBlock_mul j hk, Matrix.toLpLin_mul_same, LinearMap.comp_apply, hv, map_zero]

theorem commonKernel_annihilate {bc : Boundary} {n : ℕ} {v : State n}
    (hv : v ∈ officialCommonKernel bc n) (q : BondConstraint bc n) :
    (constraintOperator q).toEuclideanLin v = 0 :=
  LinearMap.mem_ker.mp
    ((iInf_le (fun q : BondConstraint bc n => LinearMap.ker (constraintOperator q).toEuclideanLin) q) hv)

theorem bond_uniform_on_commonKernel {bc : Boundary} {n : ℕ}
    {A : Operator n} (ha : A ∈ bondAlgebra bc n) :
    ∃ c : ℂ, ∀ v ∈ officialCommonKernel bc n, A.toEuclideanLin v = c • v := by
  have hle : bondAlgebra bc n ≤ kernelScalars (officialCommonKernel bc n) := by
    unfold bondAlgebra
    apply Algebra.adjoin_le
    intro G hG
    refine ⟨0, fun v hv => ?_⟩
    rw [zero_smul]
    rcases hG with ⟨j,fit,h⟩ | h
    · exact compressed_kill_kernel j fit.1 bulkProjector h v
        (commonKernel_annihilate hv (.bulk j fit))
    · by_cases hbc : bc = .openEnds
      · subst bc
        have he : G ∈ endGenerators n := by simpa using h
        obtain ⟨htwo,j,⟨hle,hg⟩ | ⟨hright,hg⟩⟩ := he
        · exact compressed_kill_kernel j htwo leftProjector hg v
            (commonKernel_annihilate hv (.edge rfl htwo j false hle))
        · exact compressed_kill_kernel j htwo rightProjector hg v
            (commonKernel_annihilate hv (.edge rfl htwo j true hright))
      · simpa [hbc] using h
  exact hle ha

theorem official_affine_implies_target {bc : Boundary} {n r : ℕ}
    (hn : 3 ≤ n) (hr : 0 < r) (hfit : r ≤ n) {H : Operator n}
    (hH : H.IsHermitian) (hlocal : IsLocal bc r H) (a c : ℝ)
    (haffine : ∀ v ∈ officialCommonKernel bc n,
      H.toEuclideanLin v = (a : ℂ) • v + (c : ℂ) • (totalZ n).toEuclideanLin v) :
    ∃ (c : ℝ) (K : Operator n), K.IsHermitian ∧ IsLocal bc r K ∧
        K ∈ bondAlgebra bc n ∧ H = (c : ℂ) • totalZ n + K := by
  let D := H - (c : ℂ) • totalZ n - (a : ℂ) • 1
  have hD : D.IsHermitian := by
    change (H - (c : ℂ) • totalZ n - (a : ℂ) • 1).conjTranspose = _
    have hc : star (c : ℂ) = (c : ℂ) := Complex.conj_ofReal c
    have ha : star (a : ℂ) = (a : ℂ) := Complex.conj_ofReal a
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, hc, ha, hH.eq,
      (totalZ_hermitian_aux n).eq, Matrix.conjTranspose_one]
  have hkill : officialCommonKernel bc n ≤ LinearMap.ker D.toEuclideanLin := by
    intro v hv
    apply LinearMap.mem_ker.mpr
    unfold D
    rw [map_sub, LinearMap.sub_apply, map_sub, LinearMap.sub_apply, map_smul,
      LinearMap.smul_apply, map_smul, LinearMap.smul_apply, haffine v hv]
    simp
  have hm := official_kill_commonKernel_mem hn D hD hkill
  have ha : (a : ℂ) • (1 : Operator n) ∈ bondAlgebra bc n :=
    (bondAlgebra bc n).smul_mem (bondAlgebra bc n).one_mem _
  have e : H - (c : ℂ) • totalZ n = D + (a : ℂ) • 1 := by dsimp [D]; abel
  exact assembly_from_bond_membership hH hlocal hr hfit c
    (e ▸ (bondAlgebra bc n).add_mem hm ha)

#print axioms bond_uniform_on_commonKernel
#print axioms official_affine_implies_target
end
end PC3072OfficialBridge
