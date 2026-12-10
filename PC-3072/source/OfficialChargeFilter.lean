import BlockTensor
import ExactRange

open PC003072 Matrix
open scoped Matrix
namespace PC3072OfficialBridge
open PC3072BlockTensor

noncomputable section

def chainCharge {n : ℕ} (s : Config n) : ℂ := ∑ i, spinZ (s i)

def chargeFilter {n : ℕ} (A : Operator n) : Operator n :=
  fun s t => if chainCharge s = chainCharge t then A s t else 0

def weightPart {n : ℕ} (q : ℂ) (v : Config n → ℂ) : Config n → ℂ :=
  fun s => if chainCharge s = q then v s else 0

theorem chargeFilter_hermitian {n : ℕ} {A : Operator n} (hA : A.IsHermitian) :
    (chargeFilter A).IsHermitian := by
  ext s t
  change star (chargeFilter A t s) = chargeFilter A s t
  have e : star (A t s) = A s t := congrFun (congrFun hA.eq s) t
  by_cases h : chainCharge s = chainCharge t
  · rw [chargeFilter, if_pos h.symm, chargeFilter, if_pos h, e]
  · simp [chargeFilter, h, Ne.symm h]

theorem chargeFilter_preserves_eigen {n : ℕ} {A : Operator n} {v : Config n → ℂ}
    (q E : ℂ) (hq : ∀ s, v s ≠ 0 → chainCharge s = q) (he : A *ᵥ v = E • v) :
    chargeFilter A *ᵥ v = E • v := by
  funext s
  by_cases hs : chainCharge s = q
  · have same : (chargeFilter A *ᵥ v) s = (A *ᵥ v) s := by
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : v t = 0
      · simp [ht]
      · simp [chargeFilter,hs,hq t ht]
    rw [same, he]
  · have hz : v s = 0 := by by_contra h; exact hs (hq s h)
    have e : (chargeFilter A *ᵥ v) s = 0 := by
      unfold Matrix.mulVec dotProduct
      apply Finset.sum_eq_zero
      intro t _
      by_cases ht : v t = 0
      · simp [ht]
      · simp [chargeFilter,hq t ht,hs]
    simp [e,hz]

theorem charge_zero_off_weight_iff {n : ℕ} (A : Operator n) :
    Commute (totalZ n) A ↔ ∀ s t, chainCharge s ≠ chainCharge t → A s t = 0 := by
  classical
  constructor
  · intro h s t hst
    have e := congrFun (congrFun h.eq s) t
    change (Matrix.diagonal (chainCharge (n:=n)) * A : Operator n) s t =
      (A * Matrix.diagonal (chainCharge (n:=n)) : Operator n) s t at e
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at e
    by_contra hn
    exact hst (mul_right_cancel₀ hn (e.trans (mul_comm _ _)))
  · intro h
    apply Matrix.ext
    intro s t
    change (Matrix.diagonal (chainCharge (n:=n)) * A : Operator n) s t =
      (A * Matrix.diagonal (chainCharge (n:=n)) : Operator n) s t
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hst : chainCharge s = chainCharge t
    · rw [hst,mul_comm]
    · rw [h s t hst,zero_mul,mul_zero]

theorem weightPart_mulVec_of_commute {n : ℕ} (A : Operator n)
    (hA : Commute (totalZ n) A) (v : Config n → ℂ) (q : ℂ) :
    A *ᵥ weightPart q v = weightPart q (A *ᵥ v) := by
  funext s
  have h := (charge_zero_off_weight_iff A).mp hA
  by_cases hs : chainCharge s = q
  · change (∑ t, A s t * weightPart q v t) = if chainCharge s = q then (A *ᵥ v) s else 0
    rw [if_pos hs]
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : chainCharge t = q
    · simp [weightPart, ht]
    · have he : A s t = 0 := h s t (by rw [hs]; exact Ne.symm ht)
      simp [he]
  · change (∑ t, A s t * weightPart q v t) = if chainCharge s = q then (A *ᵥ v) s else 0
    rw [if_neg hs]
    apply Finset.sum_eq_zero
    intro t _
    by_cases ht : chainCharge t = q
    · rw [h s t (by rwa [ht]), zero_mul]
    · simp [weightPart, ht]


def sitesEquiv {n k : ℕ} (j : Fin n) (hk : k ≤ n) :
    (Fin k ⊕ Outside (k:=k) j) ≃ Fin n :=
  Equiv.ofBijective (Sum.elim (blockSite j) Subtype.val) (by
    constructor
    · intro a b h
      rcases a with a | a <;> rcases b with b | b
      · exact congrArg Sum.inl (blockSite_injective j hk h)
      · exact (b.property ⟨a,h⟩).elim
      · exact (a.property ⟨b,h.symm⟩).elim
      · exact congrArg Sum.inr (Subtype.ext h)
    · intro i
      by_cases e : i ∈ Set.range (blockSite (k:=k) j)
      · obtain ⟨a,rfl⟩ := e
        exact ⟨Sum.inl a,rfl⟩
      · exact ⟨Sum.inr ⟨i,e⟩,rfl⟩)

theorem charge_decomp {n k : ℕ} (j : Fin n) (hk : k ≤ n) (s : Config n) :
    chainCharge s = chainCharge (fun u : Fin k => s (blockSite j u)) +
      ∑ i : Outside (k:=k) j, spinZ (s i.val) := by
  classical
  unfold chainCharge
  rw [← (sitesEquiv j hk).sum_comp (fun i : Fin n => spinZ (s i))]
  rw [Fintype.sum_sum_type]
  rfl

theorem chargeFilter_embedBlock {n k : ℕ} (j : Fin n) (hk : k ≤ n) (A : Operator k) :
    chargeFilter (embedBlock j A) = embedBlock j (chargeFilter A) := by
  classical
  ext s t
  by_cases h : ∀ i, i ∉ Set.range (blockSite (k:=k) j) → s i = t i
  · have he : (∑ i : Outside (k:=k) j, spinZ (s i.val)) =
        ∑ i : Outside (k:=k) j, spinZ (t i.val) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [h i.val i.property]
    have heq : chainCharge s = chainCharge t ↔
        chainCharge (fun u : Fin k => s (blockSite j u)) =
          chainCharge (fun u : Fin k => t (blockSite j u)) := by
      rw [charge_decomp j hk s, charge_decomp j hk t, he, add_left_inj]
    simp only [chargeFilter, embedBlock, if_pos h, heq]
  · simp only [chargeFilter, embedBlock, if_neg h, ite_self]

theorem chargeFilter_linear {n : ℕ} : ∃ F : Operator n →ₗ[ℂ] Operator n, ∀ A, F A = chargeFilter A := by
  exact ⟨{
      toFun := chargeFilter
      map_add' := fun A B => by ext s t; by_cases h : chainCharge s = chainCharge t <;> simp [chargeFilter,h]
      map_smul' := fun c A => by ext s t; by_cases h : chainCharge s = chainCharge t <;> simp [chargeFilter,h]
    }, fun _ => rfl⟩

theorem chargeFilter_keeps_exact_range {n r : ℕ} (bc : Boundary) (hr : r ≤ n)
    {H : Operator n} (hH : IsLocal bc r H) : IsLocal bc r (chargeFilter H) := by
  obtain ⟨t,ht,rfl⟩ := hH
  refine ⟨fun j => chargeFilter (t j), fun j => ⟨chargeFilter_hermitian (ht j).1, ?_⟩, ?_⟩
  · intro h
    change chargeFilter (t j) = 0
    rw [(ht j).2 h]
    ext a b
    simp [chargeFilter]
  · obtain ⟨F,hF⟩ := chargeFilter_linear (n:=n)
    simp_rw [← chargeFilter_embedBlock _ hr, ← hF, map_sum]

#print axioms chargeFilter_keeps_exact_range
#print axioms chargeFilter_hermitian
#print axioms chargeFilter_preserves_eigen
#print axioms charge_zero_off_weight_iff
#print axioms weightPart_mulVec_of_commute
end
end PC3072OfficialBridge
