import OfficialChargeFilter
import OfficialGroundFibers
import OfficialEndRankOne
import OfficialLiftWeights

open PC003072 Matrix
open scoped Matrix InnerProductSpace
namespace PC3072OfficialBridge
open PC3072BlockTensor AKLTSingleLiftAux

noncomputable section

theorem embed_totalZ_commute {n k : ℕ} (j : Fin n) (hk : k ≤ n) (A : Operator k)
    (h : Commute (totalZ k) A) : Commute (totalZ n) (embedBlock j A) := by
  apply (charge_zero_off_weight_iff _).mpr
  intro s t hst
  classical
  unfold embedBlock
  split
  next hout =>
    apply (charge_zero_off_weight_iff A).mp h
    intro he
    apply hst
    rw [charge_decomp j hk s, charge_decomp j hk t, he]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [hout i.val i.property]
  next => rfl

theorem totalZ_lin_symmetric (n : ℕ) : (totalZ n).toEuclideanLin.IsSymmetric := by
  apply (LinearMap.isSymmetric_iff_isSelfAdjoint _).mpr
  apply LinearMap.isSelfAdjoint_iff'.mpr
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, (totalZ_hermitian_aux n).eq]

theorem symmetric_orthogonal_stable {n : ℕ} (S : (State n) →ₗ[ℂ] State n) (K : Submodule ℂ (State n))
    (hs : S.IsSymmetric) (hK : ∀ v ∈ K, S v ∈ K) :
    ∀ v ∈ Kᗮ, S v ∈ Kᗮ := by
  intro v hv w hw
  rw [← hs]
  exact hv (S w) (hK w hw)

theorem totalZ_projector_commute {n : ℕ} (K : Submodule ℂ (State n))
    (hK : ∀ v ∈ K, (totalZ n).toEuclideanLin v ∈ K) :
    Commute (totalZ n) (projector K) := by
  let S := (totalZ n).toEuclideanLin
  have ho := symmetric_orthogonal_stable S K (totalZ_lin_symmetric n) hK
  change totalZ n * projector K = projector K * totalZ n
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same]
  simp only [projector, LinearEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro v
  change S (K.starProjection v) = K.starProjection (S v)
  symm
  apply K.eq_starProjection_of_mem_orthogonal (hK _ (Submodule.coe_mem _))
  rw [← map_sub]
  exact ho _ (K.sub_starProjection_mem_orthogonal v)

theorem totalZ_stable_span_of_eigen {n : ℕ} (G : Set (State n))
    (hg : ∀ v ∈ G, ∃ c : ℂ, (totalZ n).toEuclideanLin v = c • v) :
    ∀ v ∈ Submodule.span ℂ G, (totalZ n).toEuclideanLin v ∈ Submodule.span ℂ G := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c,hc⟩ := hg x hx
    rw [hc]
    exact (Submodule.span ℂ G).smul_mem c (Submodule.subset_span hx)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact (Submodule.span ℂ G).add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact (Submodule.span ℂ G).smul_mem c hx

theorem ket2_charge (a b : Spin) :
    (totalZ 2).toEuclideanLin (ket₂ a b) = (spinZ a + spinZ b) • ket₂ a b := by
  apply WithLp.ofLp_injective 2
  change totalZ 2 *ᵥ (ket₂ a b).ofLp = (spinZ a + spinZ b) • (ket₂ a b).ofLp
  classical
  unfold ket₂
  rw [PiLp.ofLp_single, totalZ, Matrix.diagonal_mulVec_single]
  simp [Fin.sum_univ_two]
  funext s
  by_cases h : s = (![a,b] : Config 2) <;> simp [Pi.single_apply, h]

theorem spinTwo_charge_stable :
    ∀ v ∈ spinTwoSpace, (totalZ 2).toEuclideanLin v ∈ spinTwoSpace := by
  unfold spinTwoSpace
  apply totalZ_stable_span_of_eigen
  intro v hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact ⟨2, by norm_num [spinZ] at *; convert ket2_charge .plus .plus using 1 <;> norm_num [spinZ]⟩
  · exact ⟨1, by simp [map_add, ket2_charge, spinZ]⟩
  · exact ⟨0, by simp [map_add, map_smul, ket2_charge, spinZ]⟩
  · exact ⟨-1, by simp [map_add, ket2_charge, spinZ, smul_add]⟩
  · exact ⟨-2, by convert ket2_charge .minus .minus using 1 <;> norm_num [spinZ]⟩

theorem end_charge_stable (right : Bool) :
    ∀ v ∈ endAllowed right, (totalZ 2).toEuclideanLin v ∈ endAllowed right := by
  unfold endAllowed
  apply totalZ_stable_span_of_eigen
  intro v hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl
  · exact ⟨1, by simp [map_sub,ket2_charge,spinZ]⟩
  · exact ⟨0, by cases right <;> simp [map_sub,ket2_charge,spinZ]⟩
  · exact ⟨2, by norm_num [spinZ] at *; convert ket2_charge .plus .plus using 1 <;> norm_num [spinZ]⟩

theorem ground_charge_stable :
    ∀ v ∈ threeSiteGround, (totalZ 3).toEuclideanLin v ∈ threeSiteGround := by
  intro v hv
  let A := embedBlock (0 : Fin 3) (projector spinTwoSpace)
  let B := embedBlock (1 : Fin 3) (projector spinTwoSpace)
  have hl := totalZ_projector_commute spinTwoSpace spinTwo_charge_stable
  have ha := embed_totalZ_commute (0 : Fin 3) (by decide) _ hl
  have hb := embed_totalZ_commute (1 : Fin 3) (by decide) _ hl
  have hc : Commute (totalZ 3) (A + B) := ha.add_right hb
  have he : ((A+B).toEuclideanLin ∘ₗ (totalZ 3).toEuclideanLin) =
      (totalZ 3).toEuclideanLin ∘ₗ (A+B).toEuclideanLin := by
    rw [← Matrix.toLpLin_mul_same, ← Matrix.toLpLin_mul_same, hc.eq]
  have hz : (A+B).toEuclideanLin v = 0 := LinearMap.mem_ker.mp hv
  apply LinearMap.mem_ker.mpr
  change ((A+B).toEuclideanLin ∘ₗ (totalZ 3).toEuclideanLin) v = 0
  rw [he, LinearMap.comp_apply, hz, map_zero]


theorem raising_charge_support (s t : Config 3)
    (h : chainCharge s ≠ chainCharge t + 2) : tripleRaising s t = 0 := by
  classical
  simp only [tripleRaising, Matrix.sum_apply, Matrix.smul_apply]
  apply Finset.sum_eq_zero
  intro j _
  change _ * embedBlock j raiseSquared s t = 0
  suffices e : embedBlock j raiseSquared s t = 0 by simp [e]
  unfold embedBlock
  split
  next hout =>
    unfold raiseSquared
    split
    next he =>
      exfalso
      apply h
      have H : (∑ i : Outside (k:=1) j, spinZ (s i.val)) =
          ∑ i : Outside (k:=1) j, spinZ (t i.val) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hout i.val i.property]
      rw [charge_decomp j (by decide : 1 ≤ 3) s, charge_decomp j (by decide : 1 ≤ 3) t, H]
      rcases he with ⟨ha,hb⟩
      simp [chainCharge, Fin.sum_univ_one, ha,hb,spinZ]
      ring
    next => rfl
  next => rfl

theorem raising_weight_commutator :
    totalZ 3 * tripleRaising = tripleRaising * totalZ 3 + (2 : ℂ) • tripleRaising := by
  classical
  ext s t
  change (Matrix.diagonal (chainCharge (n:=3)) * tripleRaising : Operator 3) s t =
    (tripleRaising * Matrix.diagonal (chainCharge (n:=3)) + (2 : ℂ) • tripleRaising : Operator 3) s t
  rw [Matrix.diagonal_mul, Matrix.add_apply, Matrix.mul_diagonal, Matrix.smul_apply]
  change chainCharge s * tripleRaising s t =
    tripleRaising s t * chainCharge t + 2 * tripleRaising s t
  by_cases hs : chainCharge s = chainCharge t + 2
  · rw [hs]; ring
  · rw [raising_charge_support s t hs]; simp

theorem raising_pow_weight_commutator (m : ℕ) :
    totalZ 3 * tripleRaising ^ m =
      tripleRaising ^ m * totalZ 3 + (2 * (m : ℂ)) • tripleRaising ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, ih, add_mul, Matrix.smul_mul, mul_assoc _ (totalZ 3),
      raising_weight_commutator, mul_add, ← mul_assoc, Matrix.mul_smul, add_assoc, ← add_smul]
    push_cast
    congr 1
    ring

theorem scar_charge_stable :
    ∀ v ∈ tripleScarSpace, (totalZ 3).toEuclideanLin v ∈ tripleScarSpace := by
  have h : tripleScarSpace.map (totalZ 3).toEuclideanLin ≤ tripleScarSpace := by
    unfold tripleScarSpace
    rw [Submodule.map_iSup]
    apply iSup_le
    intro m
    rintro x ⟨y,⟨u,hu,rfl⟩,rfl⟩
    have e := congrArg (fun A : Operator 3 => A.toEuclideanLin u) (raising_pow_weight_commutator m)
    simp only [Matrix.toLpLin_mul_same, LinearMap.comp_apply, map_add, LinearMap.add_apply,
      map_smul, LinearMap.smul_apply] at e
    rw [e]
    have hin : threeSiteGround.map (tripleRaising ^ m).toEuclideanLin ≤
        ⨆ k : ℕ, threeSiteGround.map (tripleRaising ^ k).toEuclideanLin :=
      le_iSup (fun k : ℕ => threeSiteGround.map (tripleRaising ^ k).toEuclideanLin) m
    exact Submodule.add_mem _ (hin (Submodule.mem_map_of_mem (ground_charge_stable u hu)))
      (Submodule.smul_mem _ _ (hin (Submodule.mem_map_of_mem hu)))
  intro v hv
  exact h (Submodule.mem_map_of_mem hv)

theorem bulk_charge_commute : Commute (totalZ 3) bulkProjector :=
  totalZ_projector_commute _ (symmetric_orthogonal_stable _ _ (totalZ_lin_symmetric 3)
    scar_charge_stable)

theorem end_projector_charge_commute (r : Bool) :
    Commute (totalZ 2) (projector (endAllowed r)ᗮ) :=
  totalZ_projector_commute _ (symmetric_orthogonal_stable _ _ (totalZ_lin_symmetric 2)
    (end_charge_stable r))

theorem all_constraints_charge_commute {bc : Boundary} {n : ℕ} (q : BondConstraint bc n) :
    Commute (totalZ n) (constraintOperator q) := by
  cases q with
  | bulk j h => exact embed_totalZ_commute j h.1 _ bulk_charge_commute
  | edge e hk j r f => exact embed_totalZ_commute j hk _ (end_projector_charge_commute r)

theorem commonKernel_weightPart {bc : Boundary} {n : ℕ} {v : State n}
    (hv : v ∈ officialCommonKernel bc n) (w : ℂ) :
    WithLp.toLp 2 (weightPart w v.ofLp) ∈ officialCommonKernel bc n := by
  apply (Submodule.mem_iInf (fun q : BondConstraint bc n =>
    LinearMap.ker (constraintOperator q).toEuclideanLin)).mpr
  intro q
  apply LinearMap.mem_ker.mpr
  apply WithLp.ofLp_injective 2
  change constraintOperator q *ᵥ weightPart w v.ofLp = 0
  rw [weightPart_mulVec_of_commute _ (all_constraints_charge_commute q)]
  have hz : constraintOperator q *ᵥ v.ofLp = 0 := congrArg WithLp.ofLp (commonKernel_annihilate hv q)
  rw [hz]
  funext s
  simp [weightPart]

#print axioms commonKernel_weightPart

#print axioms totalZ_projector_commute
#print axioms spinTwo_charge_stable
#print axioms end_charge_stable
#print axioms ground_charge_stable
end
end PC3072OfficialBridge
