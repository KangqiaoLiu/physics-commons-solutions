import OfficialMPSColumns
import OfficialCutGeometry
import MPSCutTrace

open PC003072 Matrix
open scoped Matrix
namespace PC3072OfficialBridge
open PC3072BlockTensor PC3072CyclicGeometry PC3072WordReduction PC3072IntegerMPS
noncomputable section

def wordOfConfig {n : ℕ} (s : Config n) : Word :=
  List.ofFn (letterSpin.symm ∘ s)

def coherentTrace {n : ℕ} (s : Config n) : ℂ :=
  (Matrix.trace (wordProduct true (wordOfConfig s)) : ℤ)

theorem wordOf_cutConfig {n : ℕ} (j : ℕ) (w : Word) (h : w.length = n) :
    wordOfConfig (cutConfig j w h) = physical j w := by
  subst n
  apply List.ext_get
  · simp [wordOfConfig]
  · intro i hl hr
    simp [wordOfConfig, cutConfig, readSite, List.get_eq_getElem]

theorem trace_rotate_at (w : Word) (j : ℕ) (hj : j ≤ w.length)
    (he : Even w.length) :
    Matrix.trace (wordProduct true w) =
      Matrix.trace (wordProduct (phaseAfter true j) (w.rotate j)) := by
  have hl : (w.take j).length = j := by simp [Nat.min_eq_left hj]
  have hw : w.take j ++ w.drop j = w := List.take_append_drop j w
  have hrot : w.rotate j = w.drop j ++ w.take j := by
    calc
      w.rotate j = (w.take j ++ w.drop j).rotate j := congrArg (fun l : Word => l.rotate j) hw.symm
      _ = w.drop j ++ w.take j := by
        simpa only [hl] using List.rotate_append_length_eq (w.take j) (w.drop j)
  simpa only [hw, hl, ← hrot] using
    (trace_word_cut true (w.take j) (w.drop j) (hw.symm ▸ he))

theorem coherent_at_cut {n : ℕ} (he : Even n) (j : Fin n) (w : Word)
    (h : w.length = n) :
    coherentTrace (cutConfig j.val w h) =
      (Matrix.trace (wordProduct (phaseAfter true j.val) w) : ℤ) := by
  unfold coherentTrace
  rw [wordOf_cutConfig]
  exact congrArg (fun x : ℤ => (x : ℂ)) (by
    simpa only [physical_rotate] using
      (trace_rotate_at (physical j.val w) j.val
        (by simpa [h] using j.isLt.le) (by simpa [h] using he)))

theorem tripleWord_cert (s : Config 3) : tripleWord s = triple (certIndex s) := by
  have h (a b c : Spin) : tripleWord (![a,b,c] : Config 3) = triple (certIndex ![a,b,c]) := by
    cases a <;> cases b <;> cases c <;> decide
  have hs : (![s 0,s 1,s 2] : Config 3) = s := by
    funext i; fin_cases i <;> rfl
  simpa only [hs] using h (s 0) (s 1) (s 2)

theorem wordAtCut {n : ℕ} (j : ℕ) (s : Config n) :
    ∃ (w : Word) (h : w.length = n), cutConfig j w h = s := by
  let w := (wordOfConfig s).rotate j
  have h : w.length = n := by simp [w, wordOfConfig]
  refine ⟨w,h,?_⟩
  funext i
  have hp : physical j w = wordOfConfig s := rotate_physical _ _
  simp [cutConfig, readSite, List.get_eq_getElem, hp, wordOfConfig]

theorem tripleWord_at (s : Config 3) (i : Fin (tripleWord s).length) :
    (tripleWord s).get i = letterSpin.symm (s ⟨i.val, by simpa using i.isLt⟩) :=
  List.get_ofFn (letterSpin.symm ∘ s) i

theorem outside_cast_val {n k : ℕ} {a b : Fin n} (h : a = b)
    (i : Outside (k := k) a) : ((h ▸ i : Outside (k := k) b) : Fin n) = i.val := by
  subst b
  rfl

theorem scalarExterior {n : ℕ} (hn : 3 ≤ n) (j : Fin n)
    (o : Outside (k:=3) j → Spin) :
    ∃ w : Word, ∀ s : Config 3, ∃ h : (tripleWord s ++ w).length = n,
      (coord j hn).symm (s,o) = cutConfig j.val (tripleWord s ++ w) h := by
  let e := coord (k:=3) j hn
  let t : Config 3 := fun _ => .plus
  obtain ⟨u,hu,hmatch⟩ := wordAtCut j.val (e.symm (t,o))
  have htake : u.take 3 = tripleWord t := by
    apply List.ext_get
    · simp [hu, Nat.min_eq_left hn]
    · intro k h₁ h₂
      let i : Fin 3 := ⟨k, by simpa using h₂⟩
      have hb := cutBlockSite (by omega : 0 < n) j.val i (by have := i.isLt; omega)
      have jEq : cutSite (by omega : 0 < n) j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
      rw [jEq] at hb
      have hpos := readSite_position j.val u hu (⟨i.val, by have := i.isLt; omega⟩ : Fin n)
      have hx := congrFun hmatch (blockSite j i)
      change letterSpin (readSite j.val u hu (blockSite j i)) =
        (e.symm (t,o)) (blockSite j i) at hx
      rw [hb, hpos] at hx
      have ht : (e.symm (t,o)) (blockSite j i) = t i := by
        have ee := congrArg Prod.fst (e.apply_symm_apply (t,o))
        exact congrFun ee i
      rw [hb] at ht
      rw [ht] at hx
      have hy := congrArg letterSpin.symm hx
      rw [tripleWord_at]
      simpa only [List.get_eq_getElem, List.getElem_take, Equiv.symm_apply_apply,
        Function.comp_apply, i] using hy
  have hsplit : tripleWord t ++ u.drop 3 = u := by rw [← htake, List.take_append_drop]
  refine ⟨u.drop 3, ?_⟩
  intro s
  have ht : (tripleWord t ++ u.drop 3).length = n := hsplit ▸ hu
  have hs : (tripleWord s ++ u.drop 3).length = n := by
    simpa using ht
  have ht' : cutConfig j.val (tripleWord t ++ u.drop 3) ht = e.symm (t,o) := by
    exact (congrArg (fun p : {u : Word // u.length = n} => cutConfig j.val p.val p.property)
      (show (⟨tripleWord t ++ u.drop 3, ht⟩ : {u : Word // u.length = n}) = ⟨u, hu⟩ from
        Subtype.ext hsplit)).trans hmatch
  have jEq : cutSite (by omega : 0 < n) j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  refine ⟨hs, e.symm_apply_eq.mpr ?_⟩
  symm
  apply Prod.ext
  · funext k
    have h := front_loc hn j.val s (u.drop 3) hs k
    change cutConfig j.val (tripleWord s ++ u.drop 3) hs (blockSite j k) = s k
    simpa only [jEq] using h
  · funext i
    have h := front_outside hn j.val s t (u.drop 3) hs ht
    have hi := congrArg Prod.snd (e.apply_symm_apply (t,o))
    have out := congrFun hi i
    change (e.symm (t,o)) i.val = o i at out
    specialize h (jEq.symm ▸ i)
    rw [outside_cast_val jEq.symm i, ht', out] at h
    exact h

theorem coherent_fiber_official {n : ℕ} (hn : 3 ≤ n) (he : Even n)
    (j : Fin n) (o : Outside (k:=3) j → Spin) :
    WithLp.toLp 2 (fiber j hn coherentTrace o) ∈ tripleScarSpace := by
  obtain ⟨w,hw⟩ := scalarExterior hn j o
  let phase := phaseAfter true j.val
  let X := wordProduct (phaseAfter phase 3) w
  let A : Matrix (Fin 4) (Fin 1) ℤ := fun b _ => exteriorCoeffs X b
  have h : WithLp.toLp 2 (fiber j hn coherentTrace o) =
      physicalColumn (W phase * A) (0 : Fin 1) := by
    apply WithLp.ofLp_injective 2
    funext s
    obtain ⟨hs,heq⟩ := hw s
    change coherentTrace ((coord j hn).symm (s,o)) = (((W phase * A) (certIndex s) 0 : ℤ) : ℂ)
    rw [heq, coherent_at_cut he j _ hs, wordProduct_append, tripleWord_length, tripleWord_cert]
    change ((Matrix.trace (wordProduct phase (triple (certIndex s)) * X) : ℤ) : ℂ) = _
    rw [trace_coherent_fiber]
    rfl
  rw [h]
  exact coherent_combination_mem phase A 0

theorem official_bulk_of_all_fibers {n : ℕ} (hn : 3 ≤ n) (j : Fin n) (v : Config n → ℂ)
    (h : ∀ o, WithLp.toLp 2 (fiber j hn v o) ∈ tripleScarSpace) :
    embedBlock j bulkProjector *ᵥ v = 0 := by
  funext s
  let e := coord (k:=3) j hn
  have w := embedBlock_mulVec_fiber j hn bulkProjector v (e s).2 (e s).1
  change (embedBlock j bulkProjector *ᵥ v) (e.symm ((e s).1,(e s).2)) =
    (bulkProjector *ᵥ fiber j hn v (e s).2) (e s).1 at w
  rw [e.symm_apply_apply] at w
  rw [w]
  let p : State 3 := WithLp.toLp 2 (fiber j hn v (e s).2)
  have hproj : tripleScarSpaceᗮ.starProjection p = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff _).mpr (by simpa using h (e s).2)
  have hlin : bulkProjector.toEuclideanLin p = 0 := by
    simpa only [bulkProjector, projector, LinearEquiv.apply_symm_apply,
      ContinuousLinearMap.coe_coe] using hproj
  exact congrArg (fun t : State 3 => t.ofLp (e s).1) hlin

theorem periodic_coherent_annihilation {n : ℕ} (hn : 3 ≤ n) (he : Even n)
    (j : Fin n) : embedBlock j bulkProjector *ᵥ coherentTrace = 0 :=
  official_bulk_of_all_fibers hn j _ (coherent_fiber_official hn he j)

#print axioms periodic_coherent_annihilation
#print axioms coherent_at_cut
#print axioms scalarExterior
#print axioms coherent_fiber_official
end
end PC3072OfficialBridge
