import OfficialBondSeed
import BondSweepGeometry

open PC003072 Matrix
open scoped Matrix
namespace PC3072OfficialBridge
open PC3072BlockTensor

noncomputable section

def pivotLinked {n : ℕ} (bc : Boundary) (w : Config n) : Prop :=
  Matrix.single w (allMinus n) (1 : ℂ) ∈ bondAlgebra bc n ∧
  Matrix.single (allMinus n) w (1 : ℂ) ∈ bondAlgebra bc n

theorem allMinus_pivotLinked {n : ℕ} (bc : Boundary) (hn : 3 ≤ n) :
    pivotLinked bc (allMinus n) := by
  classical
  have h := allMinus_projector_mem bc hn
  have he : (fun s : Config n => if s = allMinus n then (1 : ℂ) else 0) =
      Pi.single (allMinus n) (1 : ℂ) := by funext s; simp [Pi.single_apply]
  rw [he, Matrix.diagonal_single] at h
  exact ⟨h,h⟩

theorem local_doubleMinus_single {n : ℕ} {bc : Boundary} (j : Fin n)
    (hj : blockFits bc j 3) (r t : Bool) (s u : Spin) :
    embedBlock j (Matrix.single (doubleMinusConfig r s) (doubleMinusConfig t u) (1 : ℂ)) ∈
      bondAlgebra bc n := by
  simpa only [euclidean_single_pair_eq_matrix_single] using official_doubleMinus_unit j hj r t s u

theorem pivotLinked_left_step {n : ℕ} {bc : Boundary} (w : Config n)
    (a b : ℕ) (hab : a+3 ≤ b) (hb : b ≤ n) (hw : pivotLinked bc (sweepFill w a b)) :
    pivotLinked bc (sweepFill w (a+1) b) := by
  let j : Fin n := ⟨a,by omega⟩
  have hj : j.val = a := rfl
  have hfit : j.val+3 ≤ n := by omega
  have hk : 3 ≤ n := by omega
  let e := coord (k := 3) j hk
  let src : Config 3 := doubleMinusConfig false .minus
  let dst : Config 3 := doubleMinusConfig true (w j)
  obtain ⟨o,hi,ho⟩ := left_sweep_coords w a b hab hb j hj
  have heI : e.symm (src,o) = sweepFill w a b :=
    e.symm_apply_eq.mpr hi.symm
  have heO : e.symm (dst,o) = sweepFill w (a+1) b :=
    e.symm_apply_eq.mpr ho.symm
  have hG := local_doubleMinus_single (bc := bc) j ⟨hk,fun _ => hfit⟩ true false (w j) .minus
  have hG' := local_doubleMinus_single (bc := bc) j ⟨hk,fun _ => hfit⟩ false true .minus (w j)
  have hL := embed_single_action j hk dst src o (allMinus n)
  have hR := single_action_embed j hk dst src o (allMinus n)
  change _ * Matrix.single (e.symm (src,o)) (allMinus n) 1 =
    Matrix.single (e.symm (dst,o)) (allMinus n) 1 at hL
  change Matrix.single (allMinus n) (e.symm (src,o)) 1 * _ =
    Matrix.single (allMinus n) (e.symm (dst,o)) 1 at hR
  rw [heI,heO] at hL hR
  constructor
  · rw [← hL]
    exact (bondAlgebra bc n).mul_mem hG hw.1
  · rw [← hR]
    exact (bondAlgebra bc n).mul_mem hw.2 hG'

theorem pivotLinked_right_step {n : ℕ} {bc : Boundary} (w : Config n)
    (a b : ℕ) (hab : a+3 ≤ b) (hb : b ≤ n) (hw : pivotLinked bc (sweepFill w a b)) :
    pivotLinked bc (sweepFill w a (b-1)) := by
  let j : Fin n := ⟨b-3,by omega⟩
  have hj : j.val = b-3 := rfl
  have hfit : j.val+3 ≤ n := by omega
  have hk : 3 ≤ n := by omega
  let x := w (blockSite j (2 : Fin 3))
  let e := coord (k := 3) j hk
  let src : Config 3 := doubleMinusConfig false .minus
  let dst : Config 3 := doubleMinusConfig false x
  obtain ⟨o,hi,ho⟩ := right_sweep_coords w a b hab hb j hj
  have heI : e.symm (src,o) = sweepFill w a b :=
    e.symm_apply_eq.mpr hi.symm
  have heO : e.symm (dst,o) = sweepFill w a (b-1) :=
    e.symm_apply_eq.mpr ho.symm
  have hG := local_doubleMinus_single (bc := bc) j ⟨hk,fun _ => hfit⟩ false false x .minus
  have hG' := local_doubleMinus_single (bc := bc) j ⟨hk,fun _ => hfit⟩ false false .minus x
  have hL := embed_single_action j hk dst src o (allMinus n)
  have hR := single_action_embed j hk dst src o (allMinus n)
  change _ * Matrix.single (e.symm (src,o)) (allMinus n) 1 =
    Matrix.single (e.symm (dst,o)) (allMinus n) 1 at hL
  change Matrix.single (allMinus n) (e.symm (src,o)) 1 * _ =
    Matrix.single (allMinus n) (e.symm (dst,o)) 1 at hR
  rw [heI,heO] at hL hR
  constructor
  · rw [← hL]
    exact (bondAlgebra bc n).mul_mem hG hw.1
  · rw [← hR]
    exact (bondAlgebra bc n).mul_mem hw.2 hG'

/-- Every configuration retaining one adjacent nonwrapping minus pair is
linked to the same all-minus pivot in both directions. -/
theorem official_sweep_to_pair {n : ℕ} (bc : Boundary) (hn : 3 ≤ n)
    (w : Config n) (p : ℕ) (hp : p+2 ≤ n)
    (hw : ∀ i : Fin n, i.val = p ∨ i.val = p+1 → w i = .minus) :
    pivotLinked bc w := by
  have hleft (k : ℕ) (hk : k ≤ p) : pivotLinked bc (sweepFill w k n) := by
    induction k with
    | zero =>
      rw [sweepFill_empty_exterior]
      exact allMinus_pivotLinked bc hn
    | succ k ih =>
      exact pivotLinked_left_step w k n (by omega) le_rfl (ih (by omega))
  have hright (k : ℕ) (hk : k ≤ n-(p+2)) : pivotLinked bc (sweepFill w p (n-k)) := by
    induction k with
    | zero => simpa using hleft p le_rfl
    | succ k ih =>
      have h := pivotLinked_right_step w p (n-k) (by omega) (by omega) (ih (by omega))
      simpa only [show n-(k+1) = n-k-1 by omega] using h
  have hf := hright (n-(p+2)) le_rfl
  have eh : n-(n-(p+2)) = p+2 := by omega
  simpa only [eh, sweepFill_pair_end w p hw] using hf

#print axioms pivotLinked_left_step
#print axioms pivotLinked_right_step
#print axioms official_sweep_to_pair
end
end PC3072OfficialBridge
