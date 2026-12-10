import OfficialCyclicCuts
import OpenChain

open PC003072 Matrix
open scoped Matrix
namespace PC3072OfficialBridge
open PC3072BlockTensor PC3072WordReduction PC3072WordReduction.Letter

noncomputable section
variable {n : ℕ} (hn : 3 ≤ n) (v : State n)
  (hv : ∀ j : Fin n, j.val+3 ≤ n → embedBlock j bulkProjector *ᵥ v.ofLp = 0)

include hn hv in
theorem official_open_row (u w : Word) (i : Fin 25) :
    ((testPattern i).map fun (s,c) => (c : ℂ) * cutAmp v.ofLp 0 (u ++ tripleWord s ++ w)).sum = 0 := by
  by_cases h : u.length + 3 + w.length = n
  · let j := cutSite (by omega : 0 < n) u.length
    have hj : j.val = u.length := Nat.mod_eq_of_lt (by omega)
    have hvanish : embedBlock j bulkProjector *ᵥ v.ofLp = 0 :=
      hv j (by omega)
    obtain ⟨o,ho⟩ := front_fiber hn u.length v.ofLp (w ++ u) (by simp; omega)
    have he := official_bulk_pattern (cutSite (by omega : 0 < n) u.length) hn v.ofLp hvanish o i
    simp_rw [ho] at he
    have hc (s : Config 3) : cutAmp v.ofLp 0 (u ++ tripleWord s ++ w) =
        cutAmp v.ofLp u.length (tripleWord s ++ (w ++ u)) := by
      simpa only [List.append_assoc, Nat.zero_add] using
        cutAmp_rotate v.ofLp 0 u (tripleWord s ++ w)
    simpa only [hc] using he
  · have he (s : Config 3) : cutAmp v.ofLp 0 (u ++ tripleWord s ++ w) = 0 := by
      rw [cutAmp,dif_neg]
      simp only [List.length_append,tripleWord_length]
      exact h
    simp only [← List.append_assoc, he,mul_zero]
    induction testPattern i <;> simp_all

include hn hv in
private theorem open_pair (u w : Word) :
    cutAmp v.ofLp 0 (u ++ [minus,minus] ++ w) = 0 ∧
    cutAmp v.ofLp 0 (u ++ [minus,zero] ++ w) = -cutAmp v.ofLp 0 (u ++ [zero,minus] ++ w) ∧
    cutAmp v.ofLp 0 (u ++ [plus,minus] ++ w) + cutAmp v.ofLp 0 (u ++ [minus,plus] ++ w) +
      2 * cutAmp v.ofLp 0 (u ++ [zero,zero] ++ w) = 0 := by
  cases w with
  | cons x w =>
    cases x
    · have e0 := official_open_row hn v hv u w 2
      have e1 := official_open_row hn v hv u w 8
      have e2 := official_open_row hn v hv u w 14
      simp [testPattern] at e0 e1 e2
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      refine ⟨e0, ?_, ?_⟩
      · linear_combination e1
      · linear_combination e2
    · have e0 := official_open_row hn v hv u w 1
      have e1 := official_open_row hn v hv u w 7
      have e2 := official_open_row hn v hv u w 13
      simp [testPattern] at e0 e1 e2
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      refine ⟨e0, ?_, ?_⟩
      · linear_combination e1
      · linear_combination e2
    · have e0 := official_open_row hn v hv u w 0
      have e1 := official_open_row hn v hv u w 6
      have e2 := official_open_row hn v hv u w 12
      simp [testPattern] at e0 e1 e2
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      refine ⟨e0, ?_, ?_⟩
      · linear_combination e1
      · linear_combination e2
  | nil =>
    induction u using List.reverseRecOn with
    | nil =>
      have he : 2 ≠ n := by omega
      simp [cutAmp, he]
    | append_singleton u x ih =>
      cases x
      · have e0 := official_open_row hn v hv u [] 5
        have e1 := official_open_row hn v hv u [] 11
        have e2 := official_open_row hn v hv u [] 17
        simp [testPattern] at e0 e1 e2
        simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
        refine ⟨e0, ?_, ?_⟩
        · linear_combination e1
        · linear_combination e2
      · have e0 := official_open_row hn v hv u [] 4
        have e1 := official_open_row hn v hv u [] 10
        have e2 := official_open_row hn v hv u [] 16
        simp [testPattern] at e0 e1 e2
        simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
        refine ⟨e0, ?_, ?_⟩
        · linear_combination e1
        · linear_combination e2
      · have e0 := official_open_row hn v hv u [] 3
        have e1 := official_open_row hn v hv u [] 9
        have e2 := official_open_row hn v hv u [] 15
        simp [testPattern] at e0 e1 e2
        simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
        refine ⟨e0, ?_, ?_⟩
        · linear_combination e1
        · linear_combination e2

include hn hv in
private theorem open_triple (u w : Word) :
    cutAmp v.ofLp 0 (u ++ [minus,plus,plus] ++ w) = cutAmp v.ofLp 0 (u ++ [plus,plus,minus] ++ w) ∧
    cutAmp v.ofLp 0 (u ++ [minus,plus,zero] ++ w) = cutAmp v.ofLp 0 (u ++ [zero,minus,plus] ++ w) ∧
    cutAmp v.ofLp 0 (u ++ [minus,plus,minus] ++ w) = 2 * cutAmp v.ofLp 0 (u ++ [zero,minus,zero] ++ w) ∧
    cutAmp v.ofLp 0 (u ++ [zero,plus,plus] ++ w) = -cutAmp v.ofLp 0 (u ++ [plus,plus,zero] ++ w) ∧
    2 * cutAmp v.ofLp 0 (u ++ [zero,plus,zero] ++ w) + cutAmp v.ofLp 0 (u ++ [plus,plus,minus] ++ w) -
      cutAmp v.ofLp 0 (u ++ [plus,minus,plus] ++ w) = 0 ∧
    cutAmp v.ofLp 0 (u ++ [zero,plus,minus] ++ w) = cutAmp v.ofLp 0 (u ++ [plus,minus,zero] ++ w) ∧
    cutAmp v.ofLp 0 (u ++ [plus,zero,zero] ++ w) = cutAmp v.ofLp 0 (u ++ [zero,zero,plus] ++ w) := by
  have e18 := official_open_row hn v hv u w 18
  have e19 := official_open_row hn v hv u w 19
  have e20 := official_open_row hn v hv u w 20
  have e21 := official_open_row hn v hv u w 21
  have e22 := official_open_row hn v hv u w 22
  have e23 := official_open_row hn v hv u w 23
  have e24 := official_open_row hn v hv u w 24
  simp [testPattern] at e18 e19 e20 e21 e22 e23 e24
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination -e19
  · linear_combination -e21
  · linear_combination e23
  · linear_combination e20
  · linear_combination e24
  · linear_combination e22
  · linear_combination -e18


include hn hv in
theorem official_open_rules :
    Rules (cutAmp v.ofLp 0) ∧ ZeroRules (cutAmp v.ofLp 0) ∧ OneMinusRules (cutAmp v.ofLp 0) := by
  refine ⟨⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_⟩⟩
  · exact fun u w => (open_pair hn v hv u w).1
  · exact fun u w => (open_pair hn v hv u w).2.1
  · exact fun u w => (open_triple hn v hv u w).1
  · exact fun u w => (open_triple hn v hv u w).2.1
  · exact fun u w => (open_triple hn v hv u w).2.2.1
  · exact fun u w => (open_triple hn v hv u w).2.2.2.1
  · exact fun u w => (open_pair hn v hv u w).2.2
  · exact fun u w => (open_triple hn v hv u w).2.2.2.2.1
  · exact fun u w => (open_triple hn v hv u w).2.2.2.2.2.1
#print axioms official_open_rules
end
end PC3072OfficialBridge
