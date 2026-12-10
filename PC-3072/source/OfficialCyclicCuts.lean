import OfficialCutGeometry

open PC003072
open scoped Matrix
namespace PC3072OfficialBridge
open PC3072WordReduction PC3072WordReduction.Letter PC3072WordReduction.PeriodicSeam

@[simp] theorem tripleWord_vec (a b c : Spin) :
    tripleWord ![a,b,c] = [letterSpin.symm a, letterSpin.symm b, letterSpin.symm c] := by
  simp [tripleWord, List.ofFn_succ, Function.comp_def]

@[simp] theorem letterSpin_symm_minus : letterSpin.symm Spin.minus = minus := rfl
@[simp] theorem letterSpin_symm_zero : letterSpin.symm Spin.zero = zero := rfl
@[simp] theorem letterSpin_symm_plus : letterSpin.symm Spin.plus = plus := rfl

variable {n : ℕ} (hn : 3 ≤ n) (v : Config n → ℂ)
  (hv : ∀ j : Fin n, embedBlock j bulkProjector *ᵥ v = 0)

include hn hv in
private theorem pair_front (j : ℕ) (w : Word) :
    cutAmp v j ([minus,minus] ++ w) = 0 ∧
    cutAmp v j ([minus,zero] ++ w) = -cutAmp v j ([zero,minus] ++ w) ∧
    cutAmp v j ([plus,minus] ++ w) + cutAmp v j ([minus,plus] ++ w) +
      2 * cutAmp v j ([zero,zero] ++ w) = 0 := by
  rcases w with - | ⟨x,w⟩
  · have he : 2 ≠ n := by omega
    simp [cutAmp, he]
  · simp only [List.cons_append, List.nil_append]
    cases x
    · have e0 := official_front_cut_tests hn v hv j w 2
      have e1 := official_front_cut_tests hn v hv j w 8
      have e2 := official_front_cut_tests hn v hv j w 14
      simp [testPattern] at e0 e1 e2
      refine ⟨e0, ?_, ?_⟩
      · linear_combination e1
      · linear_combination e2
    · have e0 := official_front_cut_tests hn v hv j w 1
      have e1 := official_front_cut_tests hn v hv j w 7
      have e2 := official_front_cut_tests hn v hv j w 13
      simp [testPattern] at e0 e1 e2
      refine ⟨e0, ?_, ?_⟩
      · linear_combination e1
      · linear_combination e2
    · have e0 := official_front_cut_tests hn v hv j w 0
      have e1 := official_front_cut_tests hn v hv j w 6
      have e2 := official_front_cut_tests hn v hv j w 12
      simp [testPattern] at e0 e1 e2
      refine ⟨e0, ?_, ?_⟩
      · linear_combination e1
      · linear_combination e2

include hn hv in
private theorem triple_front (j : ℕ) (w : Word) :
    cutAmp v j ([minus,plus,plus] ++ w) = cutAmp v j ([plus,plus,minus] ++ w) ∧
    cutAmp v j ([minus,plus,zero] ++ w) = cutAmp v j ([zero,minus,plus] ++ w) ∧
    cutAmp v j ([minus,plus,minus] ++ w) = 2 * cutAmp v j ([zero,minus,zero] ++ w) ∧
    cutAmp v j ([zero,plus,plus] ++ w) = -cutAmp v j ([plus,plus,zero] ++ w) ∧
    2 * cutAmp v j ([zero,plus,zero] ++ w) + cutAmp v j ([plus,plus,minus] ++ w) -
      cutAmp v j ([plus,minus,plus] ++ w) = 0 ∧
    cutAmp v j ([zero,plus,minus] ++ w) = cutAmp v j ([plus,minus,zero] ++ w) ∧
    cutAmp v j ([plus,zero,zero] ++ w) = cutAmp v j ([zero,zero,plus] ++ w) := by
  have e18 := official_front_cut_tests hn v hv j w 18
  have e19 := official_front_cut_tests hn v hv j w 19
  have e20 := official_front_cut_tests hn v hv j w 20
  have e21 := official_front_cut_tests hn v hv j w 21
  have e22 := official_front_cut_tests hn v hv j w 22
  have e23 := official_front_cut_tests hn v hv j w 23
  have e24 := official_front_cut_tests hn v hv j w 24
  simp [testPattern] at e18 e19 e20 e21 e22 e23 e24
  simp only [List.cons_append, List.nil_append]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination -e19
  · linear_combination -e21
  · linear_combination e23
  · linear_combination e20
  · linear_combination e24
  · linear_combination e22
  · linear_combination -e18

private theorem cutAmp_context (j : ℕ) (u p w : Word) :
    cutAmp v j (u ++ p ++ w) = cutAmp v (j+u.length) (p ++ (w ++ u)) := by
  simpa only [List.append_assoc] using cutAmp_rotate v j u (p ++ w)

include hn hv in
/-- Physical ring amplitudes in the common kernel obey the verified
cut-coordinate interface. No spatial translation symmetry of the state is assumed. -/
theorem official_cyclicCuts : CyclicCuts n (cutAmp v) := by
  refine ⟨fun j a b _ => cutAmp_rotate v j a b, ?_, ?_, ?_, ?_⟩
  · intro j
    constructor
    · intro u w
      rw [cutAmp_context v j u]
      exact (pair_front hn v hv _ _).1
    · intro u w
      rw [cutAmp_context v j u, cutAmp_context v j u]
      exact (pair_front hn v hv _ _).2.1
    · intro u w
      rw [cutAmp_context v j u, cutAmp_context v j u]
      exact (triple_front hn v hv _ _).1
    · intro u w
      rw [cutAmp_context v j u, cutAmp_context v j u]
      exact (triple_front hn v hv _ _).2.1
    · intro u w
      rw [cutAmp_context v j u, cutAmp_context v j u]
      exact (triple_front hn v hv _ _).2.2.1
  · intro j
    constructor
    · intro u w
      rw [cutAmp_context v j u, cutAmp_context v j u]
      exact (triple_front hn v hv _ _).2.2.2.1
    · intro u w
      rw [cutAmp_context v j u, cutAmp_context v j u, cutAmp_context v j u]
      exact (pair_front hn v hv _ _).2.2
    · intro u w
      rw [cutAmp_context v j u, cutAmp_context v j u, cutAmp_context v j u]
      exact (triple_front hn v hv _ _).2.2.2.2.1
  · intro j
    constructor
    intro u w
    rw [cutAmp_context v j u, cutAmp_context v j u]
    exact (triple_front hn v hv _ _).2.2.2.2.2.1
  · intro j u w
    rw [cutAmp_context v j u, cutAmp_context v j u]
    exact (triple_front hn v hv _ _).2.2.2.2.2.2

#print axioms official_cyclicCuts
end PC3072OfficialBridge
