import EnergySpacing

namespace PC3072Energy

/-- The slack in the final passive block does not change the alternating labels. -/
theorem layout_active_at (r M extra i : ℕ) (hi : i < (layout r M extra).length) :
    ((layout r M extra)[i]).active.isSome = decide (i % 2 = 0) := by
  induction M generalizing extra i with
  | zero => simp [layout] at hi
  | succ M ih =>
    have hlen := layout_count r M 0
    simp only [layout] at hi ⊢
    by_cases h : i < (layout r M 0).length
    · rw [List.getElem_append_left h]
      exact ih 0 i h
    · have hp : i = 2*M ∨ i = 2*M+1 := by
        simp only [List.length_append, hlen, List.length_cons, List.length_nil] at hi
        omega
      rw [List.getElem_append_right (Nat.le_of_not_gt h)]
      rcases hp with rfl | rfl
      · simp only [hlen, Nat.sub_self, List.getElem_cons_zero, Option.isSome_some]
        simp
      · have he : 2 * M + 1 - (layout r M 0).length = 1 := by omega
        simp only [he, List.getElem_cons_succ, List.getElem_cons_zero, Option.isSome_none]
        simp [show (2*M+1)%2 ≠ 0 by omega]

/-- Any pair exposed by a block-aligned cyclic cut contains a passive block. -/
theorem layout_cyclic_passive {r M extra : ℕ} (pre post rest : List Block) (a b : Block)
    (hbs : layout r M extra = pre++post) (hlab : post++pre = a::b::rest) :
    a.active = none ∨ b.active = none := by
  have hlen : pre.length+post.length = 2*M := by
    have h := congrArg List.length hbs
    simpa only [layout_count, List.length_append] using h.symm
  have eq_of_false (x : Option ℕ) : x.isSome = false → x = none := by cases x <;> simp
  cases post with
  | nil =>
    simp only [List.nil_append] at hlab
    have hb : 1 < (layout r M extra).length := by rw [hbs, List.append_nil, hlab]; simp
    have hc := layout_active_at r M extra 1 hb
    simp [hbs, hlab] at hc
    exact Or.inr hc
  | cons x tail =>
    have hx : x = a := by simpa [List.cons_append] using congrArg List.head? hlab
    subst x
    have ha : pre.length < (layout r M extra).length := by simp [hbs]
    have hA := layout_active_at r M extra pre.length ha
    have hA' : ((a.active).isSome) = decide (pre.length % 2 = 0) := by
      simpa [hbs, List.getElem_append_right] using hA
    by_cases hp : pre.length % 2 = 0
    · right
      apply eq_of_false
      cases tail with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at hlab
        simp only [List.length_cons,List.length_nil] at hlen
        omega
      | cons y ys =>
        have hy : y = b := by
          have hl : (y::ys)++pre = b::rest := (List.cons.inj hlab).2
          simpa [List.cons_append] using congrArg List.head? hl
        subst y
        have hb : pre.length+1 < (layout r M extra).length := by simp [hbs]
        have hB := layout_active_at r M extra (pre.length+1) hb
        simpa [hbs, List.getElem_append_right, show (pre.length+1)%2 ≠ 0 by omega] using hB
    · left
      exact eq_of_false _ (by simpa [hp] using hA')

#print axioms layout_cyclic_passive
end PC3072Energy
