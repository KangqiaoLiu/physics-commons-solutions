import Mathlib.Algebra.Ring.Divisibility.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset

/- The exponent in the locality bound: a sum of r commuting cube-zero
   operators is zero in power 2r+1. -/
namespace AKLTSingleLiftAux
open scoped BigOperators

theorem cube_zero_finite_sum {I R : Type*} [Semiring R]
    (s : Finset I) (D : I → R)
    (hc : ∀ i ∈ s, ∀ j ∈ s, Commute (D i) (D j))
    (hz : ∀ i ∈ s, D i ^ 3 = 0) :
    (∑ i ∈ s, D i) ^ (2*s.card+1) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hsi (j : I) (hj : j ∈ s) : j ∈ insert i s :=
      Finset.mem_insert_of_mem hj
    have hm : Commute (D i) (∑ j ∈ s, D j) :=
      Commute.sum_right s D (D i) (fun j hj => hc i (Finset.mem_insert_self ..) j (hsi j hj))
    have hsum : (∑ j ∈ s, D j) ^ (2*s.card+1) = 0 :=
      ih (fun j hj k hk => hc j (hsi j hj) k (hsi k hk)) (fun j hj => hz j (hsi j hj))
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    have hdiv : D i ^ 3 ∣ (D i + ∑ j ∈ s, D j) ^ (2*(s.card+1)+1) :=
      hm.pow_dvd_add_pow_of_pow_eq_zero_right (by omega) hsum
    rw [hz i (Finset.mem_insert_self ..), zero_dvd_iff] at hdiv
    exact hdiv

#print axioms cube_zero_finite_sum
end AKLTSingleLiftAux
