import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter Set
open scoped BigOperators Topology

namespace PC2675Pressure
noncomputable section

section Packing
variable {V I : Type*} [DecidableEq V]
variable {Hop : Type*} [Zero Hop]

/-- Disjoint physical site sets with no matrix entry connecting the two, in either direction. -/
def IsSeparated (hop : V → V → Hop) (s t : Finset V) : Prop :=
  Disjoint s t ∧ ∀ p ∈ s, ∀ q ∈ t, hop p q = 0 ∧ hop q p = 0

/-- A finite log pressure with the exact deletion penalty already removed.
The physical pressure must be shown to have these properties before using any limits. -/
structure SeparatedPressure (hop : V → V → Hop) where
  value : Finset V → ℝ
  empty_eq : value ∅ = 0
  mono : Monotone value
  union_eq : ∀ {s t}, IsSeparated hop s t → value (s ∪ t) = value s + value t

theorem SeparatedPressure.nonneg {hop : V → V → Hop} (P : SeparatedPressure hop)
    (s : Finset V) : 0 ≤ P.value s :=
  by simpa only [P.empty_eq] using P.mono (Finset.empty_subset s)

theorem SeparatedPressure.biUnion_eq_sum {hop : V → V → Hop} (P : SeparatedPressure hop)
    (labels : Finset I) (core : I → Finset V)
    (hclose : ∀ i ∈ labels, ∀ j ∈ labels, i ≠ j → IsSeparated hop (core i) (core j)) :
    P.value (labels.biUnion core) = ∑ i ∈ labels, P.value (core i) := by
  classical
  induction labels using Finset.induction_on with
  | empty => simp [P.empty_eq]
  | insert i J hi ih =>
    have hi' : i ∈ insert i J := Finset.mem_insert_self i J
    have hsub {j} (hj : j ∈ J) : j ∈ insert i J := Finset.mem_insert_of_mem hj
    have hpair (j) (hj : j ∈ J) : IsSeparated hop (core i) (core j) :=
      hclose i hi' j (hsub hj) (fun he => hi (he.symm ▸ hj))
    have hcross : IsSeparated hop (core i) (J.biUnion core) := by
      refine ⟨(Finset.disjoint_biUnion_right _ _ _).2 fun j hj => (hpair j hj).1, ?_⟩
      intro p hp q hq
      obtain ⟨j, hj, hqj⟩ := Finset.mem_biUnion.mp hq
      exact (hpair j hj).2 p hp q hqj
    rw [Finset.biUnion_insert, P.union_eq hcross, Finset.sum_insert hi]
    congr 1
    exact ih (fun j hj k hk hne => hclose j (hsub hj) k (hsub hk) hne)

/-- Each covered inner site belongs to a candidate cell of capacity §m§. Each cell has one
allowed core of pressure §p≥0§. An upper bound on cell capacity suffices; exact cell counts
are not needed to infer the normalized lower bound. -/
theorem pressure_ge_inner_fraction {hop : V → V → Hop} (P : SeparatedPressure hop)
    (S inner : Finset V) (labels : Finset I) (cell core : I → Finset V)
    (m : ℕ) (hm : 0 < m) (hS : S.Nonempty) (p : ℝ) (hp : 0 ≤ p)
    (hcover : inner ⊆ labels.biUnion cell)
    (hcapacity : ∀ i ∈ labels, (cell i).card ≤ m)
    (hplace : labels.biUnion core ⊆ S)
    (hclose : ∀ i ∈ labels, ∀ j ∈ labels, i ≠ j → IsSeparated hop (core i) (core j))
    (hweight : ∀ i ∈ labels, P.value (core i) = p) :
    (inner.card : ℝ) / (S.card : ℝ) * (p / (m : ℝ)) ≤ P.value S / (S.card : ℝ) := by
  classical
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hS' : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hS
  have hcount : (inner.card : ℝ) ≤ (labels.card : ℝ) * (m : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcover).trans
      (Finset.card_biUnion_le_card_mul labels cell m hcapacity)
  have hsum : (∑ i ∈ labels, P.value (core i)) = (labels.card : ℝ) * p := by
    rw [Finset.sum_congr rfl hweight]
    simp [nsmul_eq_mul]
  have hP : (labels.card : ℝ) * p ≤ P.value S := by
    rw [← hsum, ← P.biUnion_eq_sum labels core hclose]
    exact P.mono hplace
  calc
    (inner.card : ℝ) / (S.card : ℝ) * (p / (m : ℝ)) =
      ((inner.card : ℝ) / (m : ℝ) * p) / (S.card : ℝ) := by ring
    _ ≤ ((labels.card : ℝ) * p) / (S.card : ℝ) := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((div_le_iff₀ hm').2 hcount) hp) hS'.le
    _ ≤ _ := div_le_div_of_nonneg_right hP hS'.le

end Packing

section Limits

private theorem squeeze_by_buffered_tiles
    (value tiles upperWeight : ℕ → ℝ) (innerWeight : ℕ → ℕ → ℝ)
    (hUpperWeight : Tendsto upperWeight atTop (𝓝 1))
    (hInnerWeight : ∀ n, Tendsto (innerWeight n) atTop (𝓝 1))
    (hUpper : ∀ᶠ L in atTop, value L ≤ upperWeight L * sSup (Set.range tiles))
    (hLower : ∀ n, ∀ᶠ L in atTop, innerWeight n L * tiles n ≤ value L) :
    Tendsto value atTop (𝓝 (sSup (Set.range tiles))) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro r hr
    obtain ⟨_, ⟨n,rfl⟩, hn⟩ := exists_lt_of_lt_csSup (Set.range_nonempty tiles) hr
    have hconst : Tendsto (fun _ : ℕ => tiles n) atTop (𝓝 (tiles n)) := tendsto_const_nhds
    have ht : Tendsto (fun L => innerWeight n L * tiles n) atTop (𝓝 (tiles n)) := by
      simpa only [one_mul] using (hInnerWeight n).mul hconst
    filter_upwards [(tendsto_order.mp ht).1 r hn, hLower n] with L hlh hl
    exact hlh.trans_le hl
  · intro r hr
    have hconst : Tendsto (fun _ : ℕ => sSup (Set.range tiles)) atTop
        (𝓝 (sSup (Set.range tiles))) := tendsto_const_nhds
    have ht : Tendsto (fun L => upperWeight L * sSup (Set.range tiles)) atTop
        (𝓝 (sSup (Set.range tiles))) := by
      simpa only [one_mul] using hUpperWeight.mul hconst
    filter_upwards [hUpper, (tendsto_order.mp ht).2 r hr] with L hu hv
    exact hu.trans_lt hv

/-- Two comparisons suffice. The inputs encode the geometry of actual buffered tiles:
squares in both target shapes, and tilted cells back in asymptotically large squares.
§cutCapacityRatio L§ is pitched cut-cell capacity divided by physical rhombus cardinality.
No shape independence or limiting potential is assumed. -/
theorem equal_pressure_of_two_buffered_packs
    (axisValue cutValue axisTiles axisCapacityRatio cutCapacityRatio : ℕ → ℝ)
    (axisInAxis axisInCut cutInAxis : ℕ → ℕ → ℝ)
    (hAxisCapacity : Tendsto axisCapacityRatio atTop (𝓝 1))
    (hCutCapacity : Tendsto cutCapacityRatio atTop (𝓝 1))
    (hCutCapPos : ∀ L, 0 < cutCapacityRatio L)
    (hAxisInAxis : ∀ n, Tendsto (axisInAxis n) atTop (𝓝 1))
    (hAxisInCut : ∀ n, Tendsto (axisInCut n) atTop (𝓝 1))
    (hCutInAxis : ∀ L, Tendsto (cutInAxis L) atTop (𝓝 1))
    (hAxisUpper : ∀ᶠ L in atTop,
      axisValue L ≤ axisCapacityRatio L * sSup (Set.range axisTiles))
    (hSquareLower : ∀ n, ∀ᶠ L in atTop, axisInAxis n L * axisTiles n ≤ axisValue L)
    (hCutLower : ∀ n, ∀ᶠ L in atTop, axisInCut n L * axisTiles n ≤ cutValue L)
    (hReverse : ∀ L, ∀ᶠ M in atTop,
      cutInAxis L M * (cutValue L / cutCapacityRatio L) ≤ axisValue M) :
    Tendsto axisValue atTop (𝓝 (sSup (Set.range axisTiles))) ∧
    Tendsto cutValue atTop (𝓝 (sSup (Set.range axisTiles))) := by
  have hAxis := squeeze_by_buffered_tiles axisValue axisTiles axisCapacityRatio axisInAxis
    hAxisCapacity hAxisInAxis hAxisUpper hSquareLower
  have hCutUpper (L) : cutValue L ≤ cutCapacityRatio L * sSup (Set.range axisTiles) := by
    have hconst : Tendsto (fun _ : ℕ => cutValue L / cutCapacityRatio L)
        atTop (𝓝 (cutValue L / cutCapacityRatio L)) := tendsto_const_nhds
    have hg : Tendsto (fun M => cutInAxis L M * (cutValue L / cutCapacityRatio L))
        atTop (𝓝 (cutValue L / cutCapacityRatio L)) := by
      simpa only [one_mul] using (hCutInAxis L).mul hconst
    have hh := le_of_tendsto_of_tendsto hg hAxis (hReverse L)
    simpa only [mul_comm] using (div_le_iff₀ (hCutCapPos L)).mp hh
  exact ⟨hAxis, squeeze_by_buffered_tiles cutValue axisTiles cutCapacityRatio axisInCut
    hCutCapacity hAxisInCut (Eventually.of_forall hCutUpper) hCutLower⟩

end Limits

#print axioms SeparatedPressure.biUnion_eq_sum
#print axioms pressure_ge_inner_fraction
#print axioms equal_pressure_of_two_buffered_packs

end
end PC2675Pressure
