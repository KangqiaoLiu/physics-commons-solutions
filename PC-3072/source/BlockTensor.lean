import Challenge

open PC003072
open scoped Kronecker

namespace PC3072BlockTensor
noncomputable section

theorem blockSite_injective {n k : ℕ} (j : Fin n) (hk : k ≤ n) :
    Function.Injective (blockSite (k := k) j) := by
  intro a b h
  apply Fin.ext
  have hmod : (j.val + a.val) % n = (j.val + b.val) % n := congrArg Fin.val h
  have ha : j.val+a.val < 2*n := by omega
  have hb : j.val+b.val < 2*n := by omega
  have ja := j.isLt
  have aa := a.isLt
  have bb := b.isLt
  by_cases h₁ : j.val+a.val < n
  · rw [Nat.mod_eq_of_lt h₁] at hmod
    by_cases h₂ : j.val+b.val < n
    · rw [Nat.mod_eq_of_lt h₂] at hmod
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : n ≤ j.val+b.val),
        Nat.mod_eq_of_lt (by omega : j.val+b.val-n < n)] at hmod
      omega
  · rw [Nat.mod_eq_sub_mod (by omega : n ≤ j.val+a.val),
      Nat.mod_eq_of_lt (by omega : j.val+a.val-n < n)] at hmod
    by_cases h₂ : j.val+b.val < n
    · rw [Nat.mod_eq_of_lt h₂] at hmod
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : n ≤ j.val+b.val),
        Nat.mod_eq_of_lt (by omega : j.val+b.val-n < n)] at hmod
      omega

abbrev Outside {n k : ℕ} (j : Fin n) :=
  {i : Fin n // i ∉ Set.range (blockSite (k := k) j)}

/-- Splitting a spin configuration into block and complementary coordinates. -/
def coord {n k : ℕ} (j : Fin n) (hk : k ≤ n) :
    Config n ≃ Config k × (Outside (k := k) j → Spin) :=
  Equiv.ofBijective
    (fun s => ((fun a => s (blockSite j a)), (fun i => s i.1))) (by
    classical
    constructor
    · intro s t h
      funext i
      by_cases hi : i ∈ Set.range (blockSite (k := k) j)
      · obtain ⟨a, rfl⟩ := hi
        exact congrFun (congrArg Prod.fst h) a
      · exact congrFun (congrArg Prod.snd h) ⟨i,hi⟩
    · rintro ⟨s,t⟩
      let f : Config n := fun i =>
        if h : i ∈ Set.range (blockSite (k := k) j) then s (Classical.choose h) else t ⟨i,h⟩
      refine ⟨f, Prod.ext ?_ ?_⟩
      · funext a
        change f (blockSite j a) = s a
        have he : blockSite j a ∈ Set.range (blockSite (k := k) j) := ⟨a,rfl⟩
        have ha : Classical.choose he = a :=
          blockSite_injective j hk (Classical.choose_spec he)
        simp [f, ha]
      · funext i
        change f i.1 = t i
        change (if h : i.val ∈ Set.range (blockSite (k := k) j) then s (Classical.choose h) else t ⟨i.val,h⟩) = t i
        rw [dif_neg i.property])

theorem reindex_embedBlock {n k : ℕ} (j : Fin n) (hk : k ≤ n) (M : Operator k) :
    Matrix.reindex (coord j hk) (coord j hk) (embedBlock j M) =
      M ⊗ₖ (1 : Matrix (Outside (k := k) j → Spin) (Outside (k := k) j → Spin) ℂ) := by
  classical
  let e := coord j hk
  apply Matrix.ext
  intro ab cd
  let s := e.symm ab
  let t := e.symm cd
  have es : e s = ab := e.apply_symm_apply ab
  have et : e t = cd := e.apply_symm_apply cd
  have hs : (fun a : Fin k => s (blockSite j a)) = ab.1 := congrArg Prod.fst es
  have ht : (fun a : Fin k => t (blockSite j a)) = cd.1 := congrArg Prod.fst et
  have hso : (fun i : Outside (k := k) j => s i.1) = ab.2 := congrArg Prod.snd es
  have hto : (fun i : Outside (k := k) j => t i.1) = cd.2 := congrArg Prod.snd et
  have hh : (∀ i, i ∉ Set.range (blockSite (k := k) j) → s i = t i) ↔ ab.2 = cd.2 := by
    rw [← hso, ← hto]
    exact ⟨fun h => funext fun i => h i.1 i.2, fun h i hi => congrFun h ⟨i,hi⟩⟩
  change embedBlock j M s t = M ab.1 cd.1 * (1 : Matrix _ _ ℂ) ab.2 cd.2
  rw [embedBlock, hs, ht, Matrix.one_apply]
  simp only [hh]
  split_ifs <;> simp

/-- Exact registered embeddings preserve products on both wrapped and
non-wrapped blocks. No geometric approximation to the support is used. -/
theorem embedBlock_mul {n k : ℕ} (j : Fin n) (hk : k ≤ n)
    (M N : Operator k) :
    embedBlock j (M * N) = embedBlock j M * embedBlock j N := by
  classical
  let e := Matrix.reindexAlgEquiv ℂ ℂ (coord j hk)
  apply e.injective
  rw [map_mul]
  change Matrix.reindex (coord j hk) (coord j hk) (embedBlock j (M * N)) =
    Matrix.reindex (coord j hk) (coord j hk) (embedBlock j M) *
      Matrix.reindex (coord j hk) (coord j hk) (embedBlock j N)
  simp only [reindex_embedBlock, ← Matrix.mul_kronecker_mul, mul_one]

theorem embedBlock_one {n k : ℕ} (j : Fin n) (hk : k ≤ n) :
    embedBlock j (1 : Operator k) = 1 := by
  classical
  let e := Matrix.reindexAlgEquiv ℂ ℂ (coord j hk)
  apply e.injective
  rw [map_one]
  change Matrix.reindex (coord j hk) (coord j hk) (embedBlock j (1 : Operator k)) = 1
  rw [reindex_embedBlock, Matrix.one_kronecker_one]

theorem embedBlock_conjTranspose {n k : ℕ} (j : Fin n) (M : Operator k) :
    (embedBlock j M).conjTranspose = embedBlock j M.conjTranspose := by
  classical
  ext a b
  simp only [Matrix.conjTranspose_apply, embedBlock]
  have hs : (∀ i, i ∉ Set.range (blockSite (k := k) j) → b i = a i) ↔
      (∀ i, i ∉ Set.range (blockSite (k := k) j) → a i = b i) :=
    ⟨fun h i hi => (h i hi).symm, fun h i hi => (h i hi).symm⟩
  simp only [hs]
  split_ifs <;> simp

#print axioms embedBlock_one
#print axioms embedBlock_conjTranspose
#print axioms reindex_embedBlock
#print axioms embedBlock_mul
end
end PC3072BlockTensor

