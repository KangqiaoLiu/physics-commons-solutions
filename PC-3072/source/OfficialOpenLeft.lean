import OfficialOpenRows
import OfficialKernelScalars
import OfficialCoherentTrace

open PC003072 Matrix
open scoped Matrix
namespace PC3072OfficialBridge
open PC3072BlockTensor PC3072CyclicGeometry PC3072WordReduction
open PC3072WordReduction.Letter OpenChain

noncomputable section
variable {n : ℕ} (hn : 3 ≤ n) (v : State n)
  (hv : v ∈ officialCommonKernel .openEnds n)

include hn hv in
theorem left_end_fiber_in_span (o : Outside (k:=2) (⟨0, by omega⟩ : Fin n) → Spin) :
    WithLp.toLp 2 (fiber (⟨0, by omega⟩ : Fin n) (by omega : 2 ≤ n) v.ofLp o)
      ∈ endAllowed false := by
  let j : Fin n := ⟨0, by omega⟩
  let p : State 2 := WithLp.toLp 2 (fiber j (by omega : 2 ≤ n) v.ofLp o)
  have h := commonKernel_annihilate hv (.edge rfl (by omega) j false rfl)
  change (embedBlock j (projector (endAllowed false)ᗮ)).toEuclideanLin v = 0 at h
  have hz : (embedBlock j (projector (endAllowed false)ᗮ)) *ᵥ v.ofLp = 0 :=
    congrArg WithLp.ofLp h
  have hlocal : projector (endAllowed false)ᗮ *ᵥ p.ofLp = 0 := by
    funext a
    change (projector (endAllowed false)ᗮ *ᵥ fiber j (by omega : 2 ≤ n) v.ofLp o) a = 0
    rw [← embedBlock_mulVec_fiber, hz]
    rfl
  have hp : (endAllowed false)ᗮ.starProjection p = 0 := by
    have h' := congrArg (WithLp.toLp 2) hlocal
    simpa only [projector, LinearEquiv.apply_symm_apply, ContinuousLinearMap.coe_coe] using
      (show (projector (endAllowed false)ᗮ).toEuclideanLin p = 0 from h')
  simpa using (Submodule.starProjection_apply_eq_zero_iff _).mp hp

theorem left_span_equations (p : State 2) (hp : p ∈ endAllowed false) :
    (∀ x : Spin, p.ofLp ![.minus,x] = 0) ∧
    p.ofLp ![.zero,.minus] = 0 ∧ p.ofLp ![.plus,.minus] = -p.ofLp ![.zero,.zero] := by
  unfold endAllowed at hp
  induction hp using Submodule.span_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Bool.false_eq_true, if_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals
      refine ⟨?_, ?_, ?_⟩
      · intro s
        cases s <;> simp [ket₂, PiLp.ofLp_single, Pi.single_apply, Matrix.cons_val_zero]
      · simp [ket₂, PiLp.ofLp_single, Pi.single_apply, Matrix.cons_val_zero]
      · simp [ket₂, PiLp.ofLp_single, Pi.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  | zero => simp
  | add x y _ _ hx hy =>
    refine ⟨fun s => ?_, ?_, ?_⟩
    · change x.ofLp ![.minus,s] + y.ofLp ![.minus,s] = 0
      rw [hx.1, hy.1]; simp
    · change x.ofLp ![.zero,.minus] + y.ofLp ![.zero,.minus] = 0
      rw [hx.2.1, hy.2.1]; simp
    · change x.ofLp ![.plus,.minus] + y.ofLp ![.plus,.minus] =
        -(x.ofLp ![.zero,.zero] + y.ofLp ![.zero,.zero])
      rw [hx.2.2, hy.2.2, neg_add]
  | smul c x _ hx =>
    refine ⟨fun s => ?_, ?_, ?_⟩
    · change c * x.ofLp ![.minus,s] = 0
      rw [hx.1, mul_zero]
    · change c * x.ofLp ![.zero,.minus] = 0
      rw [hx.2.1, mul_zero]
    · change c * x.ofLp ![.plus,.minus] = -(c * x.ofLp ![.zero,.zero])
      rw [hx.2.2, mul_neg]

theorem pair_at_front {w : Word} (hw : w.length+2 = n) (a b : Letter)
    (j : Fin n) (hj : j.val = 0) :
    ∀ k : Fin 2, cutConfig 0 (a::b::w) (by simpa using hw) (blockSite j k) =
      ![letterSpin a,letterSpin b] k := by
  intro k
  have hk : k.val < n := by have := k.isLt; omega
  have hi : blockSite j k = position 0 (⟨k.val,hk⟩ : Fin n) := by
    apply Fin.ext
    simp [blockSite, position, hj]
  rw [hi]
  unfold cutConfig
  rw [readSite_position]
  fin_cases k <;> rfl

include hn hv in
theorem official_leftBoundary :
    LeftBoundary (cutAmp v.ofLp 0) := by
  have helper (w : Word) (hw : w.length+2 = n) :
      ∃ o : Outside (k:=2) (⟨0, by omega⟩ : Fin n) → Spin, ∀ a b : Letter,
        fiber (⟨0, by omega⟩ : Fin n) (by omega : 2 ≤ n) v.ofLp o ![letterSpin a,letterSpin b] =
          cutAmp v.ofLp 0 (a::b::w) := by
    let j : Fin n := ⟨0, by omega⟩
    let e := coord (k:=2) j (by omega : 2 ≤ n)
    let p := cutConfig 0 (plus::plus::w) (by simpa using hw)
    refine ⟨fun i => p i.val, ?_⟩
    intro a b
    have hlen : (a::b::w).length = n := by simpa using hw
    let q := cutConfig 0 (a::b::w) hlen
    have he : e q = (![letterSpin a,letterSpin b],fun i => p i.val) := by
      apply Prod.ext
      · funext k
        exact pair_at_front hw a b j rfl k
      · funext i
        change q i.val = p i.val
        unfold q p cutConfig
        apply congrArg letterSpin
        change readSite 0 ([a,b] ++ w) _ i.val =
          readSite 0 ([plus,plus] ++ w) _ i.val
        apply readSite_same_exterior
        intro k hk he
        have hk' : k.val < 2 := by simpa using hk
        have he' : blockSite (k:=2) j ⟨k.val,hk'⟩ = position 0 k := by
          apply Fin.ext
          rfl
        exact i.property ⟨⟨k.val,hk'⟩, he'.trans he.symm⟩
    have hq := e.symm_apply_eq.mpr he.symm
    rw [cutAmp,dif_pos hlen]
    exact congrArg v.ofLp hq
  constructor
  · intro a w
    by_cases h : w.length+2 = n
    · obtain ⟨o,ho⟩ := helper w h
      have e := left_span_equations _ (left_end_fiber_in_span hn v hv o)
      have ep := e.1 (letterSpin a)
      change fiber _ _ v.ofLp o ![letterSpin minus,letterSpin a] = 0 at ep
      rwa [ho] at ep
    · simp [cutAmp,h]
  · intro w
    by_cases h : w.length+2 = n
    · obtain ⟨o,ho⟩ := helper w h
      have ep := (left_span_equations _ (left_end_fiber_in_span hn v hv o)).2.1
      change fiber _ _ v.ofLp o ![letterSpin zero,letterSpin minus] = 0 at ep
      rwa [ho] at ep
    · simp [cutAmp,h]
  · intro w
    by_cases h : w.length+2 = n
    · obtain ⟨o,ho⟩ := helper w h
      have ep := (left_span_equations _ (left_end_fiber_in_span hn v hv o)).2.2
      change fiber _ _ v.ofLp o ![letterSpin plus,letterSpin minus] =
        -fiber _ _ v.ofLp o ![letterSpin zero,letterSpin zero] at ep
      simpa only [ho] using ep
    · simp [cutAmp,h]

include hn hv in
theorem official_open_word_support (w : Word) (hw : w.length = n)
    (h : cutAmp v.ofLp 0 w ≠ 0) :
    w = List.replicate n plus ∨
      ∃ i j : ℕ, i+j+1 = n ∧ w = List.replicate i plus ++ zero :: List.replicate j plus := by
  have hb (j : Fin n) (hj : j.val + 3 ≤ n) : embedBlock j bulkProjector *ᵥ v.ofLp = 0 :=
    congrArg WithLp.ofLp (commonKernel_annihilate hv (.bulk j ⟨hn, fun _ => hj⟩))
  obtain ⟨r,z,m⟩ := official_open_rules hn v hb
  exact open_support_cases (official_leftBoundary hn v hv) r z m n (by omega) w hw h

#print axioms official_leftBoundary
#print axioms official_open_word_support
end
end PC3072OfficialBridge
