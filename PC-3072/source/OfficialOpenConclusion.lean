import OfficialOpenWeights
import OfficialChargeSymmetry

open PC003072 Matrix
open scoped Matrix
namespace PC3072OfficialBridge
noncomputable section

theorem open_affine_action {n : ℕ} (hn : 3 ≤ n) {H : Operator n}
    (hH : H.IsHermitian) (hL : H ∈ liftedAlgebra .openEnds n) :
    ∃ a c : ℝ, ∀ v ∈ officialCommonKernel .openEnds n,
      H.toEuclideanLin v = (a : ℂ) • v + (c : ℂ) • (totalZ n).toEuclideanLin v := by
  obtain ⟨e,f⟩ := uniform_real_on_charge hH hL (n : ℂ)
  obtain ⟨d,g⟩ := uniform_real_on_charge hH hL ((n : ℂ)-1)
  let c := e-d
  let a := e-c*(n : ℝ)
  refine ⟨a,c,fun v hv => ?_⟩
  let u : State n := WithLp.toLp 2 (weightPart (n : ℂ) v.ofLp)
  let w : State n := WithLp.toLp 2 (weightPart ((n : ℂ)-1) v.ofLp)
  have hu := commonKernel_weightPart hv (n : ℂ)
  have hw := commonKernel_weightPart hv ((n : ℂ)-1)
  have hZu : (totalZ n).toEuclideanLin u = (n : ℂ) • u :=
    weight_eigen_of_support _ _ (fun s h => by
      by_contra ht
      exact h (if_neg ht))
  have hZw : (totalZ n).toEuclideanLin w = ((n : ℂ)-1) • w :=
    weight_eigen_of_support _ _ (fun s h => by
      by_contra ht
      exact h (if_neg ht))
  have hsep : (n : ℂ) ≠ (n : ℂ)-1 := by
    intro h
    have h' : (1 : ℂ) = 0 := by linear_combination h
    exact one_ne_zero h' 
  have hvuw : v = u+w := by
    apply WithLp.ofLp_injective 2
    funext s
    change v.ofLp s = weightPart (n : ℂ) v.ofLp s + weightPart ((n : ℂ)-1) v.ofLp s
    by_cases h : v.ofLp s = 0
    · simp [weightPart,h]
    · rcases open_charge_support hn hv s h with h | h
      · simp only [weightPart,h,if_true,if_neg hsep,add_zero]
      · simp only [weightPart,h,if_true,if_neg (Ne.symm hsep),zero_add]
  rw [hvuw, map_add, map_add, f u hu hZu,g w hw hZw,hZu,hZw,smul_add,smul_add,smul_smul,smul_smul]
  rw [add_add_add_comm, ← add_smul, ← add_smul]
  have e₁ : (a : ℂ) + (c : ℂ) * (n : ℂ) = (e : ℂ) := by
    simp only [a,c,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_natCast]; ring
  have e₂ : (a : ℂ) + (c : ℂ) * ((n : ℂ) - 1) = (d : ℂ) := by
    simp only [a,c,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_natCast]; ring
  rw [e₁,e₂]

theorem official_open_target {n r : ℕ} (hn : 3 ≤ n) (hr : 0 < r) (hfit : r ≤ n)
    {H : Operator n} (hH : H.IsHermitian) (hl : IsLocal .openEnds r H)
    (hL : H ∈ liftedAlgebra .openEnds n) :
    ∃ (c : ℝ) (K : Operator n), K.IsHermitian ∧ IsLocal .openEnds r K ∧
        K ∈ bondAlgebra .openEnds n ∧ H = (c : ℂ) • totalZ n + K := by
  obtain ⟨a,c,h⟩ := open_affine_action hn hH hL
  exact official_affine_implies_target hn hr hfit hH hl a c h

#print axioms official_open_target
end
end PC3072OfficialBridge
