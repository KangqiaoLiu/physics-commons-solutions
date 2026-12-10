import OfficialDoubleMinus

open PC003072 Matrix
open scoped Matrix
namespace PC3072OfficialBridge

noncomputable section

def allMinus (n : ℕ) : Config n := fun _ => .minus

/-- Diagonal mask for an all-minus triple. -/
def tripPin {n : ℕ} (j : Fin n) : Config n → ℂ :=
  fun s => if ∀ a : Fin 3, s (blockSite j a) = .minus then 1 else 0

theorem doubleMinus_allMinus : doubleMinusConfig false .minus = allMinus 3 := by
  funext i
  fin_cases i <;> rfl

theorem embed_diagonal_triple {n : ℕ} (j : Fin n) (d : Config 3 → ℂ) :
    embedBlock j (Matrix.diagonal d) =
      Matrix.diagonal (fun s => d (fun a => s (blockSite j a))) := by
  classical
  ext s t
  by_cases e : s = t
  · subst t
    simp [embedBlock, Matrix.diagonal_apply]
  · have hn : (fun a : Fin 3 => s (blockSite j a)) ≠ (fun a => t (blockSite j a)) ∨
        ¬ (∀ i, i ∉ Set.range (blockSite (k := 3) j) → s i = t i) := by
      by_contra! h
      apply e
      funext i
      by_cases h' : i ∈ Set.range (blockSite (k := 3) j)
      · obtain ⟨a,rfl⟩ := h'
        exact congrFun h.1 a
      · exact h.2 i h'
    rcases hn with h | h
    · simp [embedBlock, Matrix.diagonal_apply, e, h]
    · rw [Matrix.diagonal_apply, if_neg e]
      unfold embedBlock
      rw [if_neg h]

theorem local_allMinus_unit_mem {n : ℕ} {bc : Boundary} (j : Fin n)
    (hj : blockFits bc j 3) : Matrix.diagonal (tripPin j) ∈ bondAlgebra bc n := by
  classical
  have h := official_doubleMinus_unit j hj false false .minus .minus
  rw [doubleMinus_allMinus] at h
  have he : Matrix.vecMulVec (EuclideanSpace.single (allMinus 3) (1 : ℂ)).ofLp
      (star (EuclideanSpace.single (allMinus 3) (1 : ℂ)).ofLp) =
      Matrix.diagonal (fun s : Config 3 => if s = allMinus 3 then (1 : ℂ) else 0) := by
    ext s t
    by_cases e : s = t
    · subst t
      by_cases b : s = allMinus 3 <;>
        simp [Matrix.diagonal_apply, Matrix.vecMulVec_apply, PiLp.ofLp_single, Pi.single_apply, b]
    · by_cases bs : s = allMinus 3
      · have bt : t ≠ allMinus 3 := by intro he; exact e (bs.trans he.symm)
        simp [Matrix.diagonal_apply, Matrix.vecMulVec_apply, PiLp.ofLp_single, Pi.single_apply, bs, bt, Ne.symm bt, e]
      · simp [Matrix.diagonal_apply, Matrix.vecMulVec_apply, PiLp.ofLp_single, Pi.single_apply, bs, e]
  rw [he, embed_diagonal_triple] at h
  have hh (s : Config n) :
      (fun a : Fin 3 => s (blockSite j a)) = allMinus 3 ↔ ∀ a : Fin 3, s (blockSite j a) = .minus :=
    ⟨fun e a => congrFun e a, fun e => funext e⟩
  change Matrix.diagonal (fun s : Config n => if ∀ a : Fin 3, s (blockSite j a) = .minus then (1 : ℂ) else 0) ∈ bondAlgebra bc n
  simpa only [hh] using h

/-- Every physical site belongs to a nonwrapping triple. -/
theorem covered_by_nonwrapping_triple {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    ∃ j : Fin n, j.val+3 ≤ n ∧ ∃ a : Fin 3, blockSite j a = i := by
  let j : Fin n := ⟨min i.val (n-3), by have := i.isLt; omega⟩
  have hj : j.val+3 ≤ n := by dsimp [j]; omega
  have ha : i.val - j.val < 3 := by
    have := i.isLt
    dsimp [j]
    omega
  refine ⟨j,hj,⟨i.val-j.val,ha⟩,Fin.ext ?_⟩
  have hle : j.val ≤ i.val := by dsimp [j]; omega
  change (j.val + (i.val-j.val)) % n = i.val
  rw [Nat.add_sub_of_le hle, Nat.mod_eq_of_lt i.isLt]

def safePin {n : ℕ} (j : Fin n) : Config n → ℂ :=
  if j.val+3 ≤ n then tripPin j else 1

theorem product_nonwrapping_pin {n : ℕ} (hn : 3 ≤ n) :
    ((List.finRange n).map (safePin (n := n))).prod =
      fun s => if s = allMinus n then (1 : ℂ) else 0 := by
  classical
  funext s
  rw [Pi.list_prod_apply, List.map_map]
  by_cases hs : s = allMinus n
  · subst s
    rw [if_pos rfl]
    apply List.prod_eq_one
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    change safePin j (allMinus n) = 1
    by_cases hj' : j.val + 3 ≤ n <;> simp [safePin, hj', tripPin, allMinus]
  · rw [if_neg hs]
    have he : ∃ i, s i ≠ Spin.minus := by
      by_contra! h
      apply hs
      funext i
      exact h i
    obtain ⟨i,hi⟩ := he
    obtain ⟨j,hj,a,ha⟩ := covered_by_nonwrapping_triple hn i
    apply List.prod_eq_zero
    apply List.mem_map.mpr
    refine ⟨j, by simp, ?_⟩
    have hf : ¬ ∀ b : Fin 3, s (blockSite j b) = Spin.minus := by
      intro h
      exact hi (ha ▸ h a)
    simp [safePin, hj, tripPin, hf]

/-- The single-configuration projector is in the original algebra. -/
theorem allMinus_projector_mem {n : ℕ} (bc : Boundary) (hn : 3 ≤ n) :
    Matrix.diagonal (fun s : Config n => if s = allMinus n then (1 : ℂ) else 0) ∈
      bondAlgebra bc n := by
  classical
  rw [← product_nonwrapping_pin hn]
  change Matrix.diagonalRingHom (Config n) ℂ (((List.finRange n).map (safePin (n := n))).prod)
    ∈ bondAlgebra bc n
  rw [map_list_prod, List.map_map]
  apply list_prod_mem
  intro M hM
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hM
  change Matrix.diagonal (safePin j) ∈ bondAlgebra bc n
  by_cases h : j.val+3 ≤ n
  · simpa [safePin, h] using local_allMinus_unit_mem (bc := bc) j ⟨hn, fun _ => h⟩
  · simp [safePin, h, Matrix.diagonal_one']

#print axioms allMinus_projector_mem
#print axioms local_allMinus_unit_mem
#print axioms covered_by_nonwrapping_triple
end
end PC3072OfficialBridge
