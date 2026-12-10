import BlockTensor
import MatrixLocalBracket
import TowerRecurrence

open PC003072 Matrix
open scoped Kronecker
namespace PC3072OfficialBridge
open PC3072BlockTensor
noncomputable section

theorem blockSite_singleton {n : ℕ} (j : Fin n) (u : Fin 1) :
    blockSite j u = j := by
  have hu : u.val = 0 := by omega
  apply Fin.ext
  simp [blockSite, hu, Nat.mod_eq_of_lt j.isLt]

def outsideRaise {n k : ℕ} {j : Fin n} (i : Outside (k:=k) j) :
    Matrix (Outside (k:=k) j → Spin) (Outside (k:=k) j → Spin) ℂ := fun s t =>
  if s i = .plus ∧ t i = .minus ∧ ∀ u, u ≠ i → s u = t u then 2 else 0

theorem onsite_raise_entry {n : ℕ} (i : Fin n) (s t : Config n) :
    embedBlock i raiseSquared s t =
      if s i = .plus ∧ t i = .minus ∧ ∀ u, u ≠ i → s u = t u then 2 else 0 := by
  classical
  have h : Set.range (blockSite (k:=1) i) = {i} := by
    ext k
    simp [blockSite_singleton, eq_comm]
  simp only [embedBlock, h, Set.mem_singleton_iff, raiseSquared, blockSite_singleton]
  by_cases hh : ∀ u, ¬ u = i → s u = t u
  · rw [if_pos hh]
    by_cases hst : s i = .plus ∧ t i = .minus
    · rw [if_pos hst, if_pos (show s i = .plus ∧ t i = .minus ∧ ∀ u, u ≠ i → s u = t u from
          ⟨hst.1,hst.2,hh⟩)]
    · rw [if_neg hst, if_neg (show ¬ (s i = .plus ∧ t i = .minus ∧ ∀ u, u ≠ i → s u = t u) from
          fun e => hst ⟨e.1,e.2.1⟩)]
  · rw [if_neg hh, if_neg (show ¬ (s i = .plus ∧ t i = .minus ∧ ∀ u, u ≠ i → s u = t u) from
      fun e => hh e.2.2)]

/-- An off-block raising term is identity on all block coordinates, including at a seam. -/
theorem reindex_onsite_raise_outside {n k : ℕ} (j : Fin n) (hk : k ≤ n)
    (i : Outside (k:=k) j) :
    Matrix.reindex (coord j hk) (coord j hk) (embedBlock i.val raiseSquared) =
      (1 : Operator k) ⊗ₖ outsideRaise i := by
  classical
  let e := coord j hk
  ext a b
  let s := e.symm a
  let t := e.symm b
  have es : e s = a := e.apply_symm_apply a
  have et : e t = b := e.apply_symm_apply b
  have hs : (fun u : Fin k => s (blockSite j u)) = a.1 := congrArg Prod.fst es
  have ht : (fun u : Fin k => t (blockSite j u)) = b.1 := congrArg Prod.fst et
  have hso : (fun u : Outside (k:=k) j => s u.val) = a.2 := congrArg Prod.snd es
  have hto : (fun u : Outside (k:=k) j => t u.val) = b.2 := congrArg Prod.snd et
  have hoff : (∀ u, u ≠ i.val → s u = t u) ↔
      a.1 = b.1 ∧ (∀ u : Outside (k:=k) j, u ≠ i → a.2 u = b.2 u) := by
    rw [← hs, ← ht, ← hso, ← hto]
    constructor
    · intro h
      refine ⟨funext (fun u => h _ ?_), fun u hu => h _ (fun e => hu (Subtype.ext e))⟩
      intro he
      exact i.property ⟨u, he⟩
    · rintro ⟨hblock,hout⟩ u hu
      by_cases hh : u ∈ Set.range (blockSite (k:=k) j)
      · obtain ⟨v,rfl⟩ := hh
        exact congrFun hblock v
      · exact hout ⟨u,hh⟩ (fun h => hu (congrArg Subtype.val h))
  change embedBlock i.val raiseSquared s t = (1 : Operator k) a.1 b.1 * outsideRaise i a.2 b.2
  have hi₁ := congrFun hso i
  have hi₂ := congrFun hto i
  change s i.val = a.2 i at hi₁
  change t i.val = b.2 i at hi₂
  simp only [onsite_raise_entry, hoff, hi₁, hi₂]
  by_cases h : a.1 = b.1 <;> simp [Matrix.one_apply, outsideRaise, h]

theorem outside_raise_commute {n k : ℕ} {j i : Fin n} (hk : k ≤ n)
    (hi : i ∉ Set.range (blockSite (k:=k) j)) (A : Operator k) :
    Commute (embedBlock i raiseSquared) (embedBlock j A) := by
  classical
  let e := Matrix.reindexAlgEquiv ℂ ℂ (coord j hk)
  change embedBlock i raiseSquared * embedBlock j A = embedBlock j A * embedBlock i raiseSquared
  apply e.injective
  simp only [map_mul]
  change Matrix.reindex (coord j hk) (coord j hk) (embedBlock i raiseSquared) *
    Matrix.reindex (coord j hk) (coord j hk) (embedBlock j A) = _
  have he₁ : e (embedBlock i raiseSquared) = (1 : Operator k) ⊗ₖ outsideRaise ⟨i,hi⟩ :=
    reindex_onsite_raise_outside j hk ⟨i,hi⟩
  have he₂ : e (embedBlock j A) = A ⊗ₖ (1 : Matrix _ _ ℂ) := reindex_embedBlock j hk A
  change e (embedBlock i raiseSquared) * e (embedBlock j A) =
    e (embedBlock j A) * e (embedBlock i raiseSquared)
  simp only [he₁, he₂, ← Matrix.mul_kronecker_mul, one_mul, mul_one]

theorem raiseSquared_mul_raiseSquared : raiseSquared * raiseSquared = 0 := by
  ext s t
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro u _
  by_cases h : s 0 = .plus ∧ u 0 = .minus
  · have hu : ¬ (u 0 = .plus ∧ t 0 = .minus) := by simp [h.2]
    simp [raiseSquared, h, hu]
  · simp [raiseSquared, h]

def staggeredSite {n : ℕ} (i : Fin n) : Operator n :=
  (-1 : ℂ)^i.val • embedBlock i raiseSquared

def staggeredRaise (n : ℕ) : Operator n := ∑ i : Fin n, staggeredSite i

theorem staggeredSite_square {n : ℕ} (i : Fin n) :
    staggeredSite i * staggeredSite i = 0 := by
  unfold staggeredSite
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt)
  rw [smul_mul_assoc, mul_smul_comm, ← embedBlock_mul i hn, raiseSquared_mul_raiseSquared]
  have he : embedBlock i (0 : Operator 1) = 0 := by
    ext a b
    simp [embedBlock]
  rw [he]
  simp

theorem staggeredSite_pair {n : ℕ} (i j : Fin n) :
    Commute (staggeredSite i) (staggeredSite j) := by
  by_cases h : i = j
  · subst j; exact Commute.refl _
  · have hj : i ∉ Set.range (blockSite (k:=1) j) := by
      rintro ⟨a,ha⟩
      rw [blockSite_singleton] at ha
      exact h ha.symm
    have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt)
    exact ((outside_raise_commute hn hj raiseSquared).smul_left _).smul_right _

theorem local_bracket_zero {n r : ℕ} (hr : r ≤ n) (j : Fin n) (A : Operator r) :
    (PC3072LocalBracket.bracket (staggeredRaise n)^(2*r+1)) (embedBlock j A) = 0 := by
  classical
  let s : Finset (Fin n) := Finset.univ.map ⟨blockSite j, blockSite_injective j hr⟩
  apply PC3072LocalBracket.bracket_local_zero Finset.univ s (Finset.subset_univ s)
    staggeredSite (embedBlock j A) r
  · simp [s]
  · exact staggeredSite_pair
  · exact staggeredSite_square
  · intro i hi
    apply Commute.smul_left
    apply outside_raise_commute hr
    intro hii
    obtain ⟨a, rfl⟩ := hii
    exact (Finset.mem_sdiff.mp hi).2 (by simp [s])

theorem local_sum_bracket_zero {n r : ℕ} (hr : r ≤ n) (h : Fin n → Operator r) :
    (PC3072LocalBracket.bracket (staggeredRaise n)^(2*r+1)) (∑ j : Fin n, embedBlock j (h j)) = 0 := by
  rw [map_sum]
  exact Finset.sum_eq_zero (fun i _ => local_bracket_zero hr i (h i))

theorem vector_iterBracket {n : ℕ} (Q A : Operator n) (m : ℕ) :
    AKLTSingleLiftAux.iterBracket Q.mulVecLin A.mulVecLin m =
      ((PC3072LocalBracket.bracket Q ^ m) A).mulVecLin := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [AKLTSingleLiftAux.iterBracket, ih, pow_succ', Module.End.mul_apply,
      PC3072LocalBracket.bracket_apply]
    let X := (PC3072LocalBracket.bracket Q ^ m) A
    change X.mulVecLin.comp Q.mulVecLin - Q.mulVecLin.comp X.mulVecLin =
      Matrix.toLin' (X*Q-Q*X)
    rw [map_sub, Matrix.toLin'_mul, Matrix.toLin'_mul]
    rfl

theorem official_local_iterBracket_zero {n r : ℕ} (hr : r ≤ n) (bc : Boundary)
    (H : Operator n) (hH : IsLocal bc r H) :
    AKLTSingleLiftAux.iterBracket (staggeredRaise n).mulVecLin H.mulVecLin (2*r+1) = 0 := by
  obtain ⟨h, _, rfl⟩ := hH
  rw [vector_iterBracket, local_sum_bracket_zero hr, Matrix.mulVecLin_zero]

#print axioms official_local_iterBracket_zero
end
end PC3072OfficialBridge
