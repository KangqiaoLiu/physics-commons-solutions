import OfficialGroundRows

open PC003072 Matrix
open scoped Matrix InnerProductSpace ComplexStarModule

namespace PC3072OfficialBridge
open PC3072BlockTensor

theorem spinTwo_eq_span_enum :
    spinTwoSpace = Submodule.span ℂ (Set.range spinTwoKet) := by
  unfold spinTwoSpace
  congr 1
  ext x
  constructor
  · intro h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact ⟨4,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨0,rfl⟩
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp [spinTwoKet]

/-- Vanishing of the five physical spin-two bras is sufficient. -/
theorem spinTwo_orthogonal_of_bras (w : State 2)
    (h : ∀ k : Fin 5, star (spinTwoKet k).ofLp ⬝ᵥ w.ofLp = 0) :
    w ∈ spinTwoSpaceᗮ := by
  apply (Submodule.mem_orthogonal _ _).mpr
  intro u hu
  rw [spinTwo_eq_span_enum] at hu
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    exact (dotProduct_comm _ _).trans (h i)
  | zero => simp
  | add x y hx hy ihx ihy => simp [inner_add_left, ihx, ihy]
  | smul a x hx ih => simp [inner_smul_left, ih]

/-- A triple is an official ground state if every two-site fiber is orthogonal
to the spin-two allowed range, for both exact official bonds. -/
theorem ground_of_fiber_bras (v : State 3)
    (h : ∀ (j : Fin 3), (j = 0 ∨ j = 1) →
      ∀ (o : Outside (k := 2) j → Spin) (b : Fin 5),
        star (spinTwoKet b).ofLp ⬝ᵥ fiber j (by decide) v.ofLp o = 0) :
    v ∈ threeSiteGround := by
  have hf (j : Fin 3) (hj : j = 0 ∨ j = 1) :
      embedBlock j (projector spinTwoSpace) *ᵥ v.ofLp = 0 := by
    funext cfg
    let e := coord (k := 2) j (by decide)
    let x := e cfg
    let w : State 2 := WithLp.toLp 2 (fiber j (by decide) v.ofLp x.2)
    have hw : w ∈ spinTwoSpaceᗮ := spinTwo_orthogonal_of_bras w (h j hj x.2)
    have hp : spinTwoSpace.starProjection w = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff _).mpr hw
    have hp' : (projector spinTwoSpace).toEuclideanLin w = 0 := by
      simpa only [projector, LinearEquiv.apply_symm_apply, ContinuousLinearMap.coe_coe] using hp
    have hm : projector spinTwoSpace *ᵥ fiber j (by decide) v.ofLp x.2 = 0 :=
      congrArg WithLp.ofLp hp'
    have ee := congrFun hm x.1
    rw [← embedBlock_mulVec_fiber] at ee
    change (embedBlock j (projector spinTwoSpace) *ᵥ v.ofLp) (e.symm x) = 0 at ee
    simpa [x] using ee
  apply LinearMap.mem_ker.mpr
  change WithLp.toLp 2 ((embedBlock (0 : Fin 3) (projector spinTwoSpace) +
    embedBlock (1 : Fin 3) (projector spinTwoSpace)) *ᵥ v.ofLp) = 0
  rw [Matrix.add_mulVec, hf 0 (Or.inl rfl), hf 1 (Or.inr rfl), add_zero]
  rfl

#print axioms spinTwo_orthogonal_of_bras
#print axioms ground_of_fiber_bras
end PC3072OfficialBridge
