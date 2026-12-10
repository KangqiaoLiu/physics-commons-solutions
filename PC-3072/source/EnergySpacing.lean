import IntegerMPS
import DefectTransfer
import CommutingNilpotents
import TowerRecurrence
import Mathlib.Tactic

/- PC-3072, PROOF.md §§4–5. Independent of Challenge.lean.
   The physical-to-coordinate bridge is explicitly stated in the accompanying proof.
   Source draft: no Lean executable in the collaborating thread. -/
namespace PC3072Energy
open PC3072WordReduction (Letter Word)
open PC3072WordReduction.Letter
open PC3072IntegerMPS (Mat coherent wordProduct phaseAfter wordProduct_append zero_run)
open scoped BigOperators

section Markers

def P : Mat := !![0, 0; 0, 1]
def markedBlock (k : ℕ) (b : Bool) : Word :=
  if b then [minus, plus, plus, plus] ++ List.replicate (2*(k-1)) zero
  else [minus, plus] ++ List.replicate (2*k) zero

def blockScalar (b : Bool) : ℤ := if b then -4 else -2

theorem scalar_ne (b : Bool) : blockScalar b ≠ 0 := by cases b <;> decide

theorem block_length (k : ℕ) (hk : 1 ≤ k) (b : Bool) :
    (markedBlock k b).length = 2*(k+1) := by
  cases b <;> simp [markedBlock] <;> omega

theorem phase_even (p : Bool) (n : ℕ) : phaseAfter p (2*n) = p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1) = (2*n+1)+1 by omega]
    simpa only [phaseAfter, Bool.not_not] using ih

theorem block_product (k : ℕ) (b : Bool) :
    wordProduct true (markedBlock k b) = blockScalar b • P := by
  cases b
  · change coherent true minus * (coherent false plus *
       wordProduct true (List.replicate (2*k) zero)) = blockScalar false • P
    rw [zero_run, mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> decide
  · change coherent true minus * (coherent false plus * (coherent true plus *
       (coherent false plus * wordProduct true (List.replicate (2*(k-1)) zero)))) =
       blockScalar true • P
    rw [zero_run, mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> decide

theorem scaled_projectors (a b : ℤ) : (a • P) * (b • P) = (a*b) • P := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [P, Matrix.mul_apply, Fin.sum_univ_two, zsmul_eq_mul] <;> ring

theorem trace_scaled_projector (a : ℤ) : Matrix.trace (a • P) = a := by
  simp [P, Matrix.trace, Matrix.diag, Fin.sum_univ_two, zsmul_eq_mul]

theorem trace_cut (A : Mat) (c : ℤ) : Matrix.trace (A * (c • P)) = A 1 1 * c := by
  simp [P, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, zsmul_eq_mul] <;> ring

structure Block where
  k : ℕ
  active : Option ℕ
  deriving DecidableEq

def Block.bit (b : Block) (S : Finset ℕ) : Bool :=
  match b.active with
  | none => false
  | some i => decide (i ∈ S)

def Block.word (b : Block) (S : Finset ℕ) : Word := markedBlock b.k (b.bit S)
def Block.len (b : Block) : ℕ := 2*(b.k+1)
def Block.valid (b : Block) : Prop := 1 ≤ b.k

def blocksWord (bs : List Block) (S : Finset ℕ) : Word :=
  (bs.map (fun b => b.word S)).flatten

def span (bs : List Block) : ℕ := (bs.map Block.len).sum

def blockFactor (bs : List Block) (S : Finset ℕ) : ℤ :=
  (bs.map (fun b => blockScalar (b.bit S))).prod

theorem block_word_length (b : Block) (h : b.valid) (S : Finset ℕ) :
    (b.word S).length = b.len := block_length b.k h _

@[simp] theorem blocksWord_cons (b : Block) (bs : List Block) (S : Finset ℕ) :
    blocksWord (b::bs) S = b.word S ++ blocksWord bs S := rfl

theorem blocksWord_append (a b : List Block) (S : Finset ℕ) :
    blocksWord (a++b) S = blocksWord a S ++ blocksWord b S := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [ih, List.append_assoc]

theorem blocks_length (bs : List Block) (S : Finset ℕ) (h : ∀ b ∈ bs, b.valid) :
    (blocksWord bs S).length = span bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [blocksWord_cons, List.length_append, block_word_length b (h b (by simp)),
      ih (fun c hc => h c (by simp [hc]))]
    try rfl

theorem span_even (bs : List Block) : ∃ n, span bs = 2*n := by
  induction bs with
  | nil => exact ⟨0, rfl⟩
  | cons b bs ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨b.k+1+n, ?_⟩
    change b.len + span bs = _
    rw [hn]; simp [Block.len]; omega

theorem factor_ne (bs : List Block) (S : Finset ℕ) : blockFactor bs S ≠ 0 := by
  induction bs with
  | nil => simp [blockFactor]
  | cons b bs ih =>
    change blockScalar (b.bit S) * blockFactor bs S ≠ 0
    exact mul_ne_zero (scalar_ne _) ih

theorem blocks_product (bs : List Block) (S : Finset ℕ)
    (h : ∀ b ∈ bs, b.valid) (hn : bs ≠ []) :
    wordProduct true (blocksWord bs S) = blockFactor bs S • P := by
  induction bs with
  | nil => contradiction
  | cons b bs ih =>
    rw [blocksWord_cons, wordProduct_append, block_word_length b (h b (by simp))]
    change wordProduct true (b.word S) *
      wordProduct (phaseAfter true (2*(b.k+1))) (blocksWord bs S) = _
    rw [phase_even, Block.word, block_product]
    cases bs with
    | nil => simp [blocksWord, blockFactor, wordProduct]
    | cons c cs =>
      rw [ih (fun x hx => h x (by simp [hx])) (by simp), scaled_projectors]
      try rfl

theorem blocks_trace (bs : List Block) (S : Finset ℕ)
    (h : ∀ b ∈ bs, b.valid) (hn : bs ≠ []) :
    Matrix.trace (wordProduct true (blocksWord bs S)) = blockFactor bs S := by
  rw [blocks_product bs S h hn, trace_scaled_projector]

theorem blocks_trace_ne (bs : List Block) (S : Finset ℕ)
    (h : ∀ b ∈ bs, b.valid) (hn : bs ≠ []) :
    Matrix.trace (wordProduct true (blocksWord bs S)) ≠ 0 := by
  rw [blocks_trace bs S h hn]; exact factor_ne bs S

/-- An even-length cut can be moved across the coordinate seam. -/
theorem rotate_trace (u v : Word) (hu : ∃ n, u.length = 2*n)
    (hv : ∃ n, v.length = 2*n) :
    Matrix.trace (wordProduct true (u++v)) = Matrix.trace (wordProduct true (v++u)) := by
  obtain ⟨m, hm⟩ := hu; obtain ⟨n, hn⟩ := hv
  simp only [wordProduct_append, hm, hn, phase_even]
  exact Matrix.trace_mul_comm _ _

/-- A replacement in a region of even length preserves the phase of the exterior.
    The exterior product is rank one and cancels, also when the region includes
    a marker that is changed by the replacement. -/
theorem cut_ratio (u v : Word) (outside : List Block) (S : Finset ℕ)
    (h : ∀ b ∈ outside, b.valid) (hn : outside ≠ [])
    (hu : ∃ n, u.length = 2*n) (hv : v.length = u.length)
    (hd : wordProduct true u 1 1 ≠ 0) :
    ((Matrix.trace (wordProduct true (v ++ blocksWord outside S)) : ℤ) : ℂ) /
      ((Matrix.trace (wordProduct true (u ++ blocksWord outside S)) : ℤ) : ℂ) =
      (wordProduct true v 1 1 : ℂ) / (wordProduct true u 1 1 : ℂ) := by
  obtain ⟨n, hnlen⟩ := hu
  simp only [wordProduct_append, hv, hnlen, phase_even,
    blocks_product outside S h hn, trace_cut]
  push_cast
  have hc : (blockFactor outside S : ℂ) ≠ 0 := by exact_mod_cast factor_ne outside S
  have hd' : (wordProduct true u 1 1 : ℂ) ≠ 0 := by exact_mod_cast hd
  field_simp [hc, hd'] <;> ring

/-- List slicing at a cut: a window contained in u has the same row in u++v. -/
theorem take_cut {α : Type*} (u v : List α) (n : ℕ) (h : n ≤ u.length) :
    (u++v).take n = u.take n := by
  induction u generalizing n with
  | nil =>
    have hn : n = 0 := by simpa using h
    subst n
    rfl
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      change x :: (xs++v).take n = x :: xs.take n
      rw [ih n (by simpa using h)]

theorem drop_cut {α : Type*} (u v : List α) (n : ℕ) (h : n ≤ u.length) :
    (u++v).drop n = u.drop n ++ v := by
  induction u generalizing n with
  | nil =>
    have hn : n = 0 := by simpa using h
    subst n
    rfl
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      change (xs++v).drop n = xs.drop n ++ v
      exact ih n (by simpa using h)

def replace (u : Word) (offset width : ℕ) (v : Word) : Word :=
  u.take offset ++ v ++ u.drop (offset+width)

theorem replace_length (u v : Word) (offset width : ℕ)
    (h : offset+width ≤ u.length) (hv : v.length = width) :
    (replace u offset width v).length = u.length := by
  simp [replace, List.length_take, List.length_drop, hv] <;> omega

theorem replace_cut (u w v : Word) (offset width : ℕ) (h : offset+width ≤ u.length) :
    replace (u++w) offset width v = replace u offset width v ++ w := by
  unfold replace
  rw [take_cut u w offset (by omega), drop_cut u w (offset+width) h]
  simp [List.append_assoc]

theorem row_cut (u w : Word) (offset width : ℕ) (h : offset+width ≤ u.length) :
    ((u++w).drop offset).take width = (u.drop offset).take width := by
  rw [drop_cut u w offset (by omega)]
  apply take_cut
  simp; omega

/-- Every interval starting in one block and of width at most r stays in
    that block and the next, provided every block has length >=r. -/
theorem window_in_pair (first second : Block) (offset width r : ℕ)
    (ho : offset < first.len) (hw : width ≤ r) (hr : r ≤ second.len) :
    offset+width ≤ first.len+second.len := by omega

/-- A physical coordinate identifies its first block and offset. The next
    block is the next list element, or the first element across the seam. -/
theorem locate_block (bs : List Block) (j : ℕ) (hj : j < span bs) :
    ∃ pre b post offset, bs = pre ++ b::post ∧ j = span pre + offset ∧ offset < b.len := by
  induction bs generalizing j with
  | nil => simp [span] at hj
  | cons b bs ih =>
    change j < b.len + span bs at hj
    by_cases h : j < b.len
    · exact ⟨[], b, bs, j, rfl, by simp [span], h⟩
    · obtain ⟨pre,c,post,off,hlist,hj',hoff⟩ := ih (j-b.len) (by omega)
      refine ⟨b::pre,c,post,off,?_,?_,hoff⟩
      · simp [hlist]
      · change j = b.len + span pre + off
        omega

/-- Concrete alternating block index, including the seam 2M-1 -> 0. -/
def nextBlock (M j : ℕ) := (j+1) % (2*M)
def activeIndex (j : ℕ) : Option ℕ := if j%2=0 then some (j/2) else none

theorem alternating_pair (M j : ℕ) (hM : 0 < M) (hj : j < 2*M) :
    activeIndex j = none ∨ activeIndex (nextBlock M j) = none := by
  unfold activeIndex nextBlock
  by_cases he : j%2=0
  · right
    have hh : (j+1) < 2*M := by omega
    rw [Nat.mod_eq_of_lt hh]
    simp [show (j+1)%2 ≠ 0 by omega]
  · left; simp [he]

/-- For arbitrary even L at the bound in PROOF.md: use 2M equal even blocks
    of length 2(r+4), assigning the remaining even sites to the last passive
    block. This arithmetic decomposition is independent of any H. -/
theorem layout_size (L r : ℕ) (hL : L%2=0)
    (h : 4*(2*r+1)*(r+4) ≤ L) :
    ∃ extra, L = (2*(2*r+1))*(2*(r+4)) + 2*extra := by
  let base := (2*(2*r+1))*(2*(r+4))
  have hb : base = 4*(2*r+1)*(r+4) := by dsimp [base]; ring
  have hd : base ≤ L := by rwa [hb]
  have he : base%2=0 := by dsimp [base]; rw [show (2*(2*r+1))*(2*(r+4)) = 2*((2*r+1)*(2*(r+4))) by ring]; omega
  exact ⟨(L-base)/2, by omega⟩

/-- The normalized matrix row of an arbitrary local operator, in cut coordinates.
    The finite replacement set may include zero coefficients and need not assume
    Hermiticity, charge conservation, or translation invariance for this lemma. -/
noncomputable def regionRow (u : Word) (offset width : ℕ) (V : Finset Word)
    (h : Word → Word → ℂ) : ℂ :=
  ∑ v ∈ V, h ((u.drop offset).take width) v *
    ((wordProduct true (replace u offset width v) 1 1 : ℂ) /
      (wordProduct true u 1 1 : ℂ))

noncomputable def fullRow (u w : Word) (offset width : ℕ) (V : Finset Word)
    (h : Word → Word → ℂ) : ℂ :=
  ∑ v ∈ V, h (((u++w).drop offset).take width) v *
    (((Matrix.trace (wordProduct true (replace (u++w) offset width v)) : ℤ) : ℂ) /
      ((Matrix.trace (wordProduct true (u++w)) : ℤ) : ℂ))

theorem fullRow_eq_region (u : Word) (outside : List Block) (S : Finset ℕ)
    (offset width : ℕ) (V : Finset Word) (h : Word → Word → ℂ)
    (ho : ∀ b ∈ outside, b.valid) (hn : outside ≠ [])
    (hu : ∃ n, u.length=2*n) (hf : offset+width ≤ u.length)
    (hv : ∀ v ∈ V, v.length=width) (hd : wordProduct true u 1 1 ≠ 0) :
    fullRow u (blocksWord outside S) offset width V h = regionRow u offset width V h := by
  unfold fullRow regionRow
  apply Finset.sum_congr rfl
  intro v hmem
  rw [row_cut u _ offset width hf, replace_cut u _ v offset width hf,
    cut_ratio u (replace u offset width v) outside S ho hn hu
      (replace_length u v offset width hf (hv v hmem)) hd]

theorem pair_length (a b : Block) (ha : a.valid) (hb : b.valid) (S : Finset ℕ) :
    (a.word S ++ b.word S).length = 2*(a.k+1+b.k+1) := by
  rw [List.length_append, block_word_length a ha, block_word_length b hb]
  simp [Block.len] <;> omega

theorem pair_entry_ne (a b : Block) (ha : a.valid) (S : Finset ℕ) :
    wordProduct true (a.word S ++ b.word S) 1 1 ≠ 0 := by
  rw [wordProduct_append, block_word_length a ha]
  change (wordProduct true (a.word S) * wordProduct (phaseAfter true (2*(a.k+1))) (b.word S)) 1 1 ≠ 0
  simp only [phase_even, Block.word, block_product, scaled_projectors]
  simpa [P, zsmul_eq_mul] using mul_ne_zero (scalar_ne (a.bit S)) (scalar_ne (b.bit S))

theorem pair_word_dependence (a b : Block) (hab : a.active=none ∨ b.active=none) :
    (∀ S T : Finset ℕ, a.word S ++ b.word S = a.word T ++ b.word T) ∨
    ∃ i : ℕ, ∀ S T : Finset ℕ, (i∈S ↔ i∈T) →
      a.word S ++ b.word S = a.word T ++ b.word T := by
  rcases hab with ha | hb
  · cases h : b.active with
    | none => left; intro S T; simp [Block.word, Block.bit, ha, h]
    | some i =>
      right; refine ⟨i, ?_⟩; intro S T hST
      have hd : decide (i∈S) = decide (i∈T) := by simp [hST]
      simp [Block.word, Block.bit, ha, h, hd]
  · cases h : a.active with
    | none => left; intro S T; simp [Block.word, Block.bit, hb, h]
    | some i =>
      right; refine ⟨i, ?_⟩; intro S T hST
      have hd : decide (i∈S) = decide (i∈T) := by simp [hST]
      simp [Block.word, Block.bit, hb, h, hd]

/-- Main local theorem: the entire normalized row, not just its individual
    amplitude ratios, is constant or depends on membership of one active index.
    a,b,outside is the cyclically rotated list, with the window beginning in a.
    The same h is used at every S, but h can be different for every physical start. -/
theorem local_one_bit (a b : Block) (outside : List Block) (ha : a.valid) (hb : b.valid)
    (ho : ∀ c ∈ outside, c.valid) (hn : outside ≠ [])
    (hab : a.active=none ∨ b.active=none)
    (offset width r : ℕ) (hoff : offset<a.len) (hw : width≤r) (hr : r≤b.len)
    (V : Finset Word) (h : Word → Word → ℂ) (hv : ∀ v∈V, v.length=width) :
    let R := fun S : Finset ℕ => fullRow (a.word S ++ b.word S) (blocksWord outside S) offset width V h
    (∀ S T, R S = R T) ∨ ∃ i : ℕ, ∀ S T, (i∈S ↔ i∈T) → R S=R T := by
  dsimp only
  have H (S : Finset ℕ) := fullRow_eq_region (a.word S ++ b.word S) outside S offset width V h ho hn
    ⟨_, pair_length a b ha hb S⟩
    (by rw [List.length_append, block_word_length a ha, block_word_length b hb]; exact window_in_pair a b offset width r hoff hw hr)
    hv (pair_entry_ne a b ha S)
  rcases pair_word_dependence a b hab with hc | ⟨i, hi⟩
  · left; intro S T; rw [H S, H T, hc S T]
  · right; refine ⟨i, ?_⟩; intro S T hST; rw [H S, H T, hi S T hST]

/-- Concrete active/passive layout: only the final passive block receives
    the even slack. The recursive snoc construction lists active indices once. -/
def layout (r : ℕ) : ℕ → ℕ → List Block
  | 0, _ => []
  | m+1, extra => layout r m 0 ++ [⟨r+3,some m⟩, ⟨r+3+extra,none⟩]

theorem layout_count (r M extra : ℕ) : (layout r M extra).length = 2*M := by
  induction M generalizing extra with
  | zero => rfl
  | succ M ih => simp [layout,ih] <;> omega

theorem layout_span (r M extra : ℕ) :
    span (layout r M extra) = 4*M*(r+4) + (if M=0 then 0 else 2*extra) := by
  induction M generalizing extra with
  | zero => simp [layout,span]
  | succ M ih =>
    rw [layout, show span (layout r M 0 ++ [⟨r+3,some M⟩,⟨r+3+extra,none⟩]) =
      span (layout r M 0) + span [⟨r+3,some M⟩,⟨r+3+extra,none⟩] by simp [span,List.map_append,List.sum_append], ih]
    simp [span,Block.len] <;> ring

theorem layout_valid (r M extra : ℕ) (b : Block) (hb : b∈layout r M extra) :
    b.valid ∧ r≤b.len := by
  induction M generalizing extra with
  | zero => simp [layout] at hb
  | succ M ih =>
    simp only [layout,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with h|h|h
    · exact ih 0 h
    · subst b; simp [Block.valid,Block.len] <;> omega
    · subst b; simp [Block.valid,Block.len] <;> omega

def wordWeight (w : Word) : ℤ := (w.count plus : ℤ)-(w.count minus : ℤ)

theorem wordWeight_append (u v : Word) : wordWeight (u++v)=wordWeight u+wordWeight v := by
  simp [wordWeight,List.count_append,Nat.cast_add] <;> ring

theorem block_weight (b : Block) (S : Finset ℕ) : wordWeight (b.word S) = if b.bit S then 2 else 0 := by
  cases h : b.bit S <;> simp [Block.word,markedBlock,h,wordWeight,List.count_replicate] <;> ring

theorem layout_weight_sum (r M extra : ℕ) (S : Finset ℕ) :
    wordWeight (blocksWord (layout r M extra) S) = ∑ i∈Finset.range M, if i∈S then (2:ℤ) else 0 := by
  induction M generalizing extra with
  | zero => simp [layout,blocksWord,wordWeight]
  | succ M ih =>
    rw [layout,blocksWord_append,wordWeight_append,ih,Finset.sum_range_succ]
    simp only [blocksWord_cons,wordWeight_append,block_weight,Block.bit]
    by_cases h : M∈S <;> simp [h,blocksWord,wordWeight]

theorem layout_weight (r M extra : ℕ) (S : Finset ℕ) (hS : S⊆Finset.range M) :
    wordWeight (blocksWord (layout r M extra) S) = 2*(S.card:ℤ) := by
  rw [layout_weight_sum, ← Finset.sum_subset hS (f:=fun i => if i∈S then (2:ℤ) else 0)]
  · calc
      _ = ∑ _i∈S,(2:ℤ) := by apply Finset.sum_congr rfl; intro i hi; simp [hi]
      _ = _ := by simp [nsmul_eq_mul] <;> ring
  · intro i hi hn; simp [hn]

/-- Locate the first block, and rotate the block list to exhibit the next
    block, also at the last-to-first seam. The third block exists because
    there are at least three blocks. -/
theorem locate_cyclic_pair (bs : List Block) (j : ℕ) (hj : j<span bs) (hnum : 3≤bs.length) :
    ∃ pre post a b rest off, bs=pre++post ∧ post++pre=a::b::rest ∧
      j=span pre+off ∧ off<a.len ∧ rest≠[] := by
  obtain ⟨pre,a,post,off,hlist,hj',hoff⟩ := locate_block bs j hj
  cases post with
  | cons b rest =>
    refine ⟨pre,a::b::rest,a,b,rest++pre,off,hlist,by simp,hj',hoff,?_⟩
    intro he
    have hh := congrArg List.length he
    rw [hlist] at hnum
    simp only [List.length_append, List.length_cons, List.length_nil] at hh hnum
    omega
  | nil =>
    cases pre with
    | nil => simp [hlist] at hnum
    | cons b rest =>
      refine ⟨b::rest,[a],a,b,rest,off,hlist,by simp,hj',hoff,?_⟩
      intro he; subst rest; simp [hlist] at hnum

end Markers

section Initial

/-- A matrix eigenvector equation at one nonzero representative gives the
    sum of normalized local rows. All local numerator terms are retained. -/
theorem normalized_eigen_row {T : Type*} (terms : Finset T) (num : T→ℂ)
    (amp energy : ℂ) (hn : amp≠0) (h : (∑ t∈terms,num t)=energy*amp) :
    (∑ t∈terms,num t/amp)=energy := by
  rw [← Finset.sum_div,h]
  field_simp [hn] <;> ring


def OneBit (R : Finset ℕ → ℂ) : Prop :=
  (∀ S T, R S = R T) ∨ ∃ i : ℕ, ∀ S T, (i∈S ↔ i∈T) → R S=R T

theorem one_bit_expansion (R : Finset ℕ → ℂ) (h : OneBit R) (S : Finset ℕ) :
    R S = R ∅ + ∑ i∈S, (R {i}-R ∅) := by
  classical
  rcases h with h | ⟨j,hj⟩
  · have hsum : (∑ i∈S, (R {i}-R ∅)) = 0 := by
      apply Finset.sum_eq_zero; intro i hi; rw [h {i} ∅, sub_self]
    rw [hsum, add_zero]; exact h S ∅
  · have hzero (i : ℕ) (hne : i ≠ j) : R {i}-R ∅ = 0 := by
      rw [hj {i} ∅ (by simp [Ne.symm hne]), sub_self]
    by_cases hm : j∈S
    · have hsum : (∑ i∈S, (R {i}-R ∅)) = R {j}-R ∅ := by
        apply Finset.sum_eq_single j
        · intro i hi hij; exact hzero i hij
        · intro hjnot; exact (hjnot hm).elim
      rw [hsum, hj S {j} (by simp [hm])]; ring
    · have hsum : (∑ i∈S, (R {i}-R ∅)) = 0 := by
        apply Finset.sum_eq_zero; intro i hi
        exact hzero i (by intro e; subst i; exact hm hi)
      rw [hsum, add_zero]; exact hj S ∅ (by simp [hm])

/-- Finite family of inhomogeneous local rows; only the total is symmetric
    because it equals the eigenvalue at the weight determined by |S|. -/
theorem initial_affine {T : Type*} (terms : Finset T) (R : T → Finset ℕ → ℂ)
    (E : ℕ → ℂ) (M : ℕ) (hM : 1 ≤ M)
    (hlocal : ∀ t∈terms, OneBit (R t))
    (he : ∀ S ⊆ Finset.range M, (∑ t∈terms, R t S) = E S.card) :
    ∀ n≤M, E n = E 0 + (E 1-E 0)*(n:ℂ) := by
  classical
  have h0 : (∑ t∈terms, R t ∅) = E 0 := by simpa using he ∅ (by simp)
  intro n hn
  let S := Finset.range n
  have hS : S ⊆ Finset.range M := by
    intro i hi; simp [S] at hi; simp; omega
  have h1 (i : ℕ) (hi : i∈S) : (∑ t∈terms, R t {i}) = E 1 := by
    simpa using he {i} (by simpa using hS hi)
  have expand : (∑ t∈terms, R t S) =
      (∑ t∈terms, R t ∅) + ∑ i∈S, ((∑ t∈terms, R t {i})-(∑ t∈terms, R t ∅)) := by
    calc
      _ = ∑ t∈terms, (R t ∅ + ∑ i∈S, (R t {i}-R t ∅)) := by
        apply Finset.sum_congr rfl; intro t ht; exact one_bit_expansion _ (hlocal t ht) S
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_comm]; simp only [Finset.sum_sub_distrib]
  have heS := he S hS
  have hc : S.card=n := by simp [S]
  rw [hc] at heS
  rw [heS, h0] at expand
  have eqsum : (∑ i∈S, ((∑ t∈terms, R t {i})-E 0)) = ∑ _i∈S, (E 1-E 0) := by
    apply Finset.sum_congr rfl; intro i hi; rw [h1 i hi]
  rw [eqsum, Finset.sum_const, hc, nsmul_eq_mul] at expand
  calc E n = E 0 + (n:ℂ)*(E 1-E 0) := expand
       _ = _ := by ring

/-- Extend the original commuting-cube-zero result from the exact support
    cardinality to any upper bound r. -/
theorem support_nilpotence {I A : Type*} [Semiring A] (s : Finset I) (D : I→A) (r : ℕ)
    (hr : s.card≤r) (hc : ∀ i∈s, ∀ j∈s, Commute (D i) (D j))
    (hz : ∀ i∈s, D i^3=0) : (∑ i∈s, D i)^(2*r+1)=0 := by
  have H := AKLTSingleLiftAux.cube_zero_finite_sum s D hc hz
  rw [show 2*r+1 = (2*s.card+1)+(2*r+1-(2*s.card+1)) by omega, pow_add, H, zero_mul]

/-- Main tower conclusion. E is indexed by the raising level n, not physical
    weight 2n. The official bridge supplies eigenvectors and global commutator
    nilpotence using support_nilpotence on the local terms. -/
theorem tower_affine {T V : Type*} [AddCommGroup V] [Module ℂ V]
    (terms : Finset T) (R : T→Finset ℕ→ℂ) (Q H : V→ₗ[ℂ] V)
    (w : ℕ→V) (E : ℕ→ℂ) (r N : ℕ) (hr : 1≤r)
    (hlocal : ∀ t∈terms, OneBit (R t))
    (hrows : ∀ S ⊆ Finset.range (2*r+1), (∑ t∈terms, R t S)=E S.card)
    (hq : ∀ n, Q (w n)=w (n+1)) (he : ∀ n, H (w n)=E n • w n)
    (hnil : AKLTSingleLiftAux.iterBracket Q H (2*r+1)=0)
    (hnz : ∀ k≤N, w k≠0) :
    ∀ n≤N, E n = E 0+(E 1-E 0)*(n:ℂ) := by
  apply AKLTSingleLiftAux.nilpotent_commutator_forces_affine Q H w E hq he (2*r+1) N (by omega) hnil hnz
  intro n hn _
  exact initial_affine terms R E (2*r+1) (by omega) hlocal hrows n (by omega)

end Initial

section Defects
open PC3072Transfer (D M B transferWord letter plusPrefix parity countParity)

def cosine (j k : ℕ) : ℤ :=
  if k%4=j%4 then 1 else if k%2=j%2 then -1 else 0

def defectTrace (xs : List ℕ) (seam : Bool) : ℤ :=
  Matrix.trace ((xs.map D).prod * M seam seam false)

theorem D_mod4 (j k : ℕ) (h : j%4=k%4) : D j=D k := by
  unfold D
  have h2 : j%2=k%2 := by omega
  rw [h,h2]

theorem defect_same (left right : List ℕ) (j k : ℕ) (seam : Bool) (h : j%4=k%4) :
    defectTrace (left++k::right) seam=defectTrace (left++j::right) seam := by
  simp only [defectTrace, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
  rw [D_mod4 j k h]

theorem defect_two (left right : List ℕ) (j : ℕ) (seam : Bool) :
    defectTrace (left++(j+2)::right) seam = -defectTrace (left++j::right) seam := by
  simp only [defectTrace, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
  rw [PC3072Transfer.shift_two, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg]

/-- Ordered replacement, with no defect crossings. The left and right lists
    can be arbitrarily long. Reuse the verified trace and shift rules. -/
theorem defect_replacement (left right : List ℕ) (j k : ℕ) (seam : Bool)
    (hn : defectTrace (left++j::right) seam≠0) :
    defectTrace (left++k::right) seam=cosine j k * defectTrace (left++j::right) seam := by
  by_cases h4 : k%4=j%4
  · rw [defect_same left right j k seam h4.symm]; simp [cosine,h4]
  · by_cases h2 : k%2=j%2
    · have hk : (j+2)%4=k%4 := by omega
      rw [defect_same left right (j+2) k seam hk, defect_two]
      simp [cosine,h4,h2]
    · have hcases : (j+1)%4=k%4 ∨ (j+3)%4=k%4 := by omega
      have hz : defectTrace (left++(j+1)::right) seam=0 :=
        PC3072Transfer.replacement_one_vanishes left right j seam hn
      have hz' : defectTrace (left++(j+3)::right) seam=0 := by
        have H := defect_two left right (j+1) seam
        rw [hz, neg_zero] at H
        simpa [show j+1+2=j+3 by omega] using H
      rcases hcases with hk | hk
      · rw [defect_same left right (j+1) k seam hk,hz]; simp [cosine,h4,h2]
      · rw [defect_same left right (j+3) k seam hk,hz']; simp [cosine,h4,h2]

/-- Integer gauge versus the normalized monomial transfer. The diagonal
    rescaling G is not a physical basis change; it cancels in even words.
    No square roots are required. -/
def G : Mat := !![2,0;0,1]

def rawTransfer (j : ℕ) : List Bool → Mat
  | [] => 1
  | b::bs => coherent (j%2==0) (if b then zero else plus) * rawTransfer (j+1) bs

def plusCount : List Bool → ℕ
  | [] => 0
  | b::bs => (if b then 0 else 1) + plusCount bs

theorem raw_letter_plus (j : ℕ) : coherent (j%2==0) plus=G*letter (j+1) false := by
  by_cases h : j%2=0
  · have h' : (j+1)%2=1 := by omega
    ext i k; fin_cases i <;> fin_cases k <;>
      simp [coherent, PC3072Transfer.letter, B, PC3072Transfer.M, G, Matrix.mul_apply, Fin.sum_univ_two,h,h']
  · have h' : (j+1)%2=0 := by omega
    have h'' : j%2=1 := by omega
    ext i k; fin_cases i <;> fin_cases k <;>
      simp [coherent, PC3072Transfer.letter, B, PC3072Transfer.M, G, Matrix.mul_apply, Fin.sum_univ_two,h',h'']

theorem raw_letter_zero (j : ℕ) : coherent (j%2==0) zero=letter (j+1) true := by
  ext i k; fin_cases i <;> fin_cases k <;> simp [coherent, PC3072IntegerMPS.tensor, PC3072Transfer.letter, PC3072Transfer.M]

theorem zero_commutes_G (j : ℕ) : letter (j+1) true * G=G*letter (j+1) true := by
  ext i k; fin_cases i <;> fin_cases k <;> simp [PC3072Transfer.letter, PC3072Transfer.M, G, Matrix.mul_apply, Fin.sum_univ_two]

theorem G_plus_G (j : ℕ) : G * letter (j+1) false * G = (2:ℤ) • letter (j+1) false := by
  by_cases h : (j+1)%2=0
  · ext i k; fin_cases i <;> fin_cases k <;>
      simp [PC3072Transfer.letter,B,PC3072Transfer.M,G,Matrix.mul_apply,Fin.sum_univ_two,h]
  · have h' : (j+1)%2=1 := by omega
    ext i k; fin_cases i <;> fin_cases k <;>
      simp [PC3072Transfer.letter,B,PC3072Transfer.M,G,Matrix.mul_apply,Fin.sum_univ_two,h']

/-- Entrywise scalar-distribution identities; independent of library naming. -/
theorem mul_scale (A B : Mat) (c : ℤ) : A*(c•B)=c•(A*B) := by
  exact Matrix.mul_smul A c B

theorem scale_mul (A B : Mat) (c : ℤ) : (c•A)*B=c•(A*B) := by
  exact Matrix.smul_mul c A B

theorem raw_transfer (j : ℕ) (bs : List Bool) :
    rawTransfer j bs = (2:ℤ)^(plusCount bs/2) •
      (if plusCount bs%2=0 then transferWord j bs else G*transferWord j bs) := by
  induction bs generalizing j with
  | nil => simp [rawTransfer,plusCount,PC3072Transfer.transferWord]
  | cons b bs ih =>
    cases b
    · have h1 : plusCount (false::bs)=1+plusCount bs := rfl
      rw [rawTransfer, ih, h1, PC3072Transfer.transferWord]
      simp only [Bool.false_eq_true, if_false]
      rw [raw_letter_plus]
      by_cases h : plusCount bs%2=0
      · have hodd : (1+plusCount bs)%2≠0 := by omega
        have hdiv : (1+plusCount bs)/2=plusCount bs/2 := by omega
        simp only [h,hodd,if_true,if_false,hdiv]
        rw [mul_scale, Matrix.mul_assoc]
      · have heven : (1+plusCount bs)%2=0 := by omega
        have hdiv : (1+plusCount bs)/2=plusCount bs/2+1 := by omega
        simp only [h,heven,if_true,if_false,hdiv]
        rw [mul_scale, ← Matrix.mul_assoc, G_plus_G, scale_mul, smul_smul, pow_succ]
    · have h1 : plusCount (true::bs)=plusCount bs := by simp [plusCount]
      rw [rawTransfer, ih, h1, PC3072Transfer.transferWord]
      simp only [if_true]
      rw [raw_letter_zero, mul_scale]
      by_cases h : plusCount bs%2=0
      · simp [h]
      · simp only [h,if_false]
        rw [← Matrix.mul_assoc,zero_commutes_G,Matrix.mul_assoc]

theorem raw_trace_even (j : ℕ) (bs : List Bool) (h : plusCount bs%2=0) :
    Matrix.trace (rawTransfer j bs) = (2:ℤ)^(plusCount bs/2)*Matrix.trace (transferWord j bs) := by
  rw [raw_transfer, if_pos h]
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, zsmul_eq_mul] <;> ring

theorem raw_word (j : ℕ) (bs : List Bool) : rawTransfer j bs =
    wordProduct (j%2==0) (bs.map (fun b => if b then zero else plus)) := by
  induction bs generalizing j with
  | nil => rfl
  | cons b bs ih =>
    have hh : ((j+1)%2==0) = !(j%2==0) := by
      by_cases h : j%2=0
      · have h' : (j+1)%2=1 := by omega
        rw [h,h']
        rfl
      · have h' : (j+1)%2=0 := by omega
        have h'' : j%2=1 := by omega
        rw [h',h'']
        rfl
    simp only [rawTransfer,List.map_cons,wordProduct,ih,hh]

theorem transfer_trace (bs : List Bool) (h : bs.length%2=0) :
    Matrix.trace (transferWord 0 bs) =
      defectTrace (PC3072Transfer.positions 0 bs) (decide (bs.length%4=2)) := by
  have H := PC3072Transfer.transfer_word bs 0
  rw [PC3072Transfer.prefix_zero,one_mul,Nat.zero_add,PC3072Transfer.seam _ h,
      PC3072Transfer.insertion_word_positions] at H
  rw [H]; rfl

/-- Exact integer-gauge row identity for two words related by moving one
    isolated zero. The ordered insertion-list and equal-count hypotheses
    describe that replacement in the physical coordinates. -/
theorem raw_defect_replacement (u v : List Bool) (left right : List ℕ) (j k : ℕ)
    (hL : u.length%2=0) (hlen : v.length=u.length)
    (hp : plusCount u%2=0) (hpc : plusCount v=plusCount u)
    (hu : PC3072Transfer.positions 0 u=left++j::right)
    (hv : PC3072Transfer.positions 0 v=left++k::right)
    (hn : Matrix.trace (rawTransfer 0 u)≠0) :
    Matrix.trace (rawTransfer 0 v)=cosine j k*Matrix.trace (rawTransfer 0 u) := by
  rw [raw_trace_even 0 u hp, transfer_trace u hL, hu] at hn
  have hD : defectTrace (left++j::right) (decide (u.length%4=2))≠0 := by
    intro hz; rw [hz,mul_zero] at hn; exact hn rfl
  rw [raw_trace_even 0 v (by rw [hpc]; exact hp), raw_trace_even 0 u hp,
    transfer_trace v (by rw [hlen]; exact hL),transfer_trace u hL,hpc,hlen,hv,hu,
    defect_replacement left right j k _ hD]
  ring


/-- Assemble the actual local matrix row from the integer trace replacement
    identities. Here pos names the new zero position for each contributing
    replacement, and coeff is its (arbitrary complex) local matrix element. -/
theorem normalized_defect_row {U : Type*} (V : Finset U) (coeff : U→ℂ)
    (amp : U→ℤ) (base : ℤ) (j : ℕ) (pos : U→ℕ) (hn : base≠0)
    (h : ∀ v∈V, amp v=cosine j (pos v)*base) :
    (∑ v∈V,coeff v*((amp v:ℂ)/(base:ℂ))) = ∑ v∈V,coeff v*(cosine j (pos v):ℂ) := by
  have hb : (base:ℂ)≠0 := by exact_mod_cast hn
  apply Finset.sum_congr rfl
  intro v hv
  rw [h v hv,Int.cast_mul]
  field_simp [hb] <;> ring

/-- Charge conservation on a local spin-one word. A deficit of one cannot
    create a minus, nor create two zeros; only one zero can move. -/
def deficit : Letter → ℕ | plus=>0 | zero=>1 | minus=>2
def wordDeficit (w : Word) : ℕ := (w.map deficit).sum

theorem deficit_zero (w : Word) (h : wordDeficit w=0) : w=List.replicate w.length plus := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change deficit a+wordDeficit w=0 at h
    have hz : wordDeficit w=0 := by omega
    cases a with
    | plus => exact congrArg (List.cons plus) (ih hz)
    | zero => simp [deficit] at h <;> omega
    | minus => simp [deficit] at h <;> omega

theorem deficit_one (w : Word) (h : wordDeficit w=1) :
    ∃ a b : ℕ, w=List.replicate a plus++zero::List.replicate b plus := by
  induction w with
  | nil => simp [wordDeficit] at h
  | cons x w ih =>
    change deficit x+wordDeficit w=1 at h
    cases x with
    | plus =>
      obtain ⟨a,b,hw⟩ := ih (by simpa [deficit] using h)
      exact ⟨a+1,b,by simp [hw,List.replicate_succ]⟩
    | zero =>
      have hz : wordDeficit w=0 := by simp [deficit] at h; omega
      exact ⟨0,w.length,congrArg (List.cons zero) (deficit_zero w hz)⟩
    | minus => simp [deficit] at h <;> omega

/-- A local interval on the ring, in one-based site coordinates. -/
def Sees (L start width j : ℕ) : Prop :=
  ∃ d<width, j=start+d ∨ j+L=start+d

theorem interior_no_wrap (L r start width j : ℕ) (hs : start≤L) (hw : width≤r)
    (hj : r<j) (h : Sees L start width j) : ∃ d<width, j=start+d := by
  obtain ⟨d,hd,hj'⟩ := h
  exact ⟨d,hd,by rcases hj' with h|h; exact h; omega⟩

theorem separated_no_two (L r start width j k : ℕ) (hs : start≤L) (hw : width≤r)
    (hj : r<j) (hk : r<k) (hsep : j+r<k ∨ k+r<j)
    (hj' : Sees L start width j) (hk' : Sees L start width k) : False := by
  obtain ⟨d,hd,hjd⟩ := interior_no_wrap L r start width j hs hw hj hj'
  obtain ⟨e,he,hke⟩ := interior_no_wrap L r start width k hs hw hk hk'
  omega

/-- Four separated slots suffice for the top-sector argument. Each slot
    offers one even or one odd position; only one position is used per slot. -/
def slot (r i : ℕ) (odd : Bool) : ℕ := 2*(r+2)*(i+1)+(if odd then 1 else 0)

theorem slot_parity (r i : ℕ) (odd : Bool) : slot r i odd %2=if odd then 1 else 0 := by
  unfold slot
  rw [show 2*(r+2)*(i+1)=2*((r+2)*(i+1)) by ring]
  cases odd <;> simp <;> omega

theorem slot_separated (r i k : ℕ) (a b : Bool) (hik : i<k) : slot r i a+r<slot r k b := by
  have H := Nat.mul_le_mul_left (2*(r+2)) (show i+2≤k+1 by omega)
  rw [show i+2=(i+1)+1 by omega,Nat.mul_add,Nat.mul_one] at H
  unfold slot
  cases a <;> cases b <;> simp <;> omega

theorem slot_interior (L r i : ℕ) (odd : Bool) (hi : i<4) (hr : 1≤r)
    (hL : 4*(2*r+1)*(r+4)≤L) : r<slot r i odd ∧ slot r i odd+r<L := by
  have hlow := Nat.mul_le_mul_left (2*(r+2)) (show 1 ≤ i + 1 by omega)
  have hhigh := Nat.mul_le_mul_left (2*(r+2)) (show i + 1 ≤ 4 by omega)
  rw [Nat.mul_one] at hlow
  have H : 8*(r+2)+1+r < L := by nlinarith [Nat.zero_le (r*r)]
  unfold slot
  cases odd <;> simp <;> omega

/-- Exact finite sum of local corrections. R represents the normalized
    matrix row of the fixed coherent tower state at a selected defect set.
    z t j is the one-zero row against cosine ratios; f t is the all-plus row.
    The two hypotheses hnone/hsome follow from deficit_zero, deficit_one,
    raw_defect_replacement, and the unchanged exterior of each embedding. -/
noncomputable def correction {T : Type*} (terms : Finset T) (sees : T→ℕ→Prop)
    (f : T→ℂ) (z : T→ℕ→ℂ) (j : ℕ) : ℂ := by
  classical
  exact ∑ t∈terms, if sees t j then z t j-f t else 0

theorem separated_rows {T : Type*} (terms : Finset T) (S : Finset ℕ) (sees : T→ℕ→Prop)
    (f : T→ℂ) (z : T→ℕ→ℂ) (R : T→ℂ)
    (hiso : ∀ t∈terms, ∀ j∈S, ∀ k∈S, sees t j → sees t k → j=k)
    (hnone : ∀ t∈terms, (∀ j∈S, ¬sees t j) → R t=f t)
    (hsome : ∀ t∈terms, ∀ j∈S, sees t j → R t=z t j) :
    (∑ t∈terms,R t)=(∑ t∈terms,f t)+∑ j∈S,correction terms sees f z j := by
  classical
  have H (t : T) (ht : t∈terms) : R t=f t+∑ j∈S, if sees t j then z t j-f t else 0 := by
    by_cases hx : ∃ j∈S,sees t j
    · obtain ⟨j,hj,hsee⟩ := hx
      have hsum : (∑ k∈S, if sees t k then z t k-f t else 0)=z t j-f t := by
        rw [Finset.sum_eq_single j]
        · simp [hsee]
        · intro k hk hne
          have hnot : ¬ sees t k := fun hh => hne (hiso t ht k hk j hj hh hsee)
          simp [hnot]
        · intro hnot; exact (hnot hj).elim
      rw [hsum,hsome t ht j hj hsee]; ring
    · have hh (j : ℕ) (hj : j∈S) : ¬sees t j := fun h => hx ⟨j,hj,h⟩
      rw [hnone t ht hh]
      have hsum : (∑ j∈S, if sees t j then z t j-f t else 0)=0 := by
        apply Finset.sum_eq_zero; intro j hj; simp [hh j hj]
      rw [hsum,add_zero]
  calc
    _ = ∑ t∈terms,(f t+∑ j∈S, if sees t j then z t j-f t else 0) := Finset.sum_congr rfl H
    _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_comm]; rfl

/-- Two parity-supported one-zero waves; the one with the chosen reference
    site j is nonzero there, with ratio cosine j k. -/
def parityWave (p j : ℕ) : ℤ := cosine p j

theorem wave_at_reference (j : ℕ) : parityWave j j=1 := by simp [parityWave,cosine]

theorem wave_ratio (j k : ℕ) :
    parityWave (j%2) k=cosine j k * parityWave (j%2) j := by
  unfold parityWave cosine
  have hj : j%4=0 ∨ j%4=1 ∨ j%4=2 ∨ j%4=3 := by omega
  have hk : k%4=0 ∨ k%4=1 ∨ k%4=2 ∨ k%4=3 := by omega
  have hja : j%2=(j%4)%2 := by omega
  have hka : k%2=(k%4)%2 := by omega
  rw [hja,hka]
  rcases hj with hj|hj|hj|hj <;> rcases hk with hk|hk|hk|hk <;> rw [hj,hk] <;> decide

theorem wave_nonzero (j : ℕ) : parityWave (j%2) j≠0 := by
  unfold parityWave cosine
  have h : (j%2)%2=j%2 := by omega
  rw [h]; split <;> simp

/-- L=0 mod 4: same parity two-zero test, using the one-zero wave
    eigenvalue at each of its two sites. -/
theorem extra_midpoint (F Eone Etwo epsj epsk : ℂ)
    (hj : epsj=Eone-F) (hk : epsk=Eone-F) (hpair : Etwo=F+epsj+epsk) :
    Eone=(F+Etwo)/2 := by linear_combination (hj+hk+hpair)/(-2)

/-- L=2 mod 4: a shorter argument than classifying every interior epsilon.
    Two complementary four-defect tests (3 even + 1 odd, and 1 even + 3 odd)
    and four opposite-parity pairs on distinct slots suffice. -/
theorem extra_extrapolation (F Etwo Efour : ℂ) (e0 e1 e2 e3 o0 o1 o2 o3 : ℂ)
    (p0 : Etwo=F+e0+o1) (p1 : Etwo=F+e1+o2)
    (p2 : Etwo=F+e2+o3) (p3 : Etwo=F+e3+o0)
    (q0 : Efour=F+e0+e1+e2+o3) (q1 : Efour=F+o0+o1+o2+e3) :
    F=2*Etwo-Efour := by linear_combination (q0+q1-p0-p1-p2-p3)/2

/-- The exact nonzero tests from DefectTransfer, for the six explicit patterns. -/
theorem opposite_pair_nonzero (j k : ℕ) (h : j%2≠k%2) : defectTrace [j,k] true≠0 := by
  apply (PC3072Transfer.defect_trace_nonzero _ _).2
  have hj : j%2=0 ∨ j%2=1 := by omega
  have hk : k%2=0 ∨ k%2=1 := by omega
  rcases hj with hj|hj <;> rcases hk with hk|hk <;>
    simp_all [PC3072Transfer.parity,PC3072Transfer.countParity]

theorem same_pair_nonzero (j k : ℕ) (h : j%2=k%2) : defectTrace [j,k] false≠0 := by
  apply (PC3072Transfer.defect_trace_nonzero _ _).2
  have hj : j%2=0 ∨ j%2=1 := by omega
  rcases hj with hj|hj
  · have hk : k%2=0 := by omega
    simp [PC3072Transfer.parity,PC3072Transfer.countParity,hj,hk]
  · have hk : k%2=1 := by omega
    simp [PC3072Transfer.parity,PC3072Transfer.countParity,hj,hk]

theorem four_nonzero (j k l m : ℕ) (hj : j%2=0) (hk : k%2=0)
    (hl : l%2=0) (hm : m%2=1) : defectTrace [j,k,l,m] true≠0 := by
  apply (PC3072Transfer.defect_trace_nonzero _ _).2
  simp [PC3072Transfer.parity,PC3072Transfer.countParity,hj,hk,hl,hm]

theorem four_nonzero_complement (j k l m : ℕ) (hj : j%2=1) (hk : k%2=1)
    (hl : l%2=1) (hm : m%2=0) : defectTrace [j,k,l,m] true≠0 := by
  apply (PC3072Transfer.defect_trace_nonzero _ _).2
  simp [PC3072Transfer.parity,PC3072Transfer.countParity,hj,hk,hl,hm]

/-- The final affine conclusions in physical magnetization coordinates. -/
theorem midpoint_affine (a c L F Eone Etwo : ℂ)
    (hF : F=a+c*L) (hTwo : Etwo=a+c*(L-2))
    (hmid : Eone=(F+Etwo)/2) : Eone=a+c*(L-1) := by rw [hmid,hF,hTwo]; ring

theorem extrapolation_affine (a c L F Etwo Efour : ℂ)
    (hTwo : Etwo=a+c*(L-2)) (hFour : Efour=a+c*(L-4))
    (hext : F=2*Etwo-Efour) : F=a+c*L := by rw [hext,hTwo,hFour]; ring

/-- One theorem covering every allowed periodic common-kernel weight. The
    tower index is half of physical magnetization. The two extra relations
    are supplied by extra_midpoint and extra_extrapolation, respectively. -/
theorem periodic_energy_affine (E : ℕ→ℂ) (L m : ℕ) (a b : ℂ)
    (hL : L%2=0) (hlarge : 4≤L) (hm : m≤L)
    (hweight : m%2=0 ∨ (L%4=0 ∧ m=L-1))
    (htower : ∀ n, 2*n≤L → (L%4=0 ∨ 2*n<L) → E (2*n)=a+b*(n:ℂ))
    (hmid : L%4=0 → E (L-1)=(E L+E (L-2))/2)
    (hext : L%4=2 → E L=2*E (L-2)-E (L-4)) :
    E m=a+(b/2)*(m:ℂ) := by
  have cast_even (n : ℕ) (hn : n%2=0) : (n:ℂ)=2*((n/2:ℕ):ℂ) := by
    exact_mod_cast (show n=2*(n/2) by omega)
  have top (n : ℕ) (hn : n%2=0) (hb : n≤L) (hc : L%4=0 ∨ n<L) : E n=a+(b/2)*(n:ℂ) := by
    have h := htower (n/2) (by omega) (by omega)
    rw [show 2*(n/2)=n by omega] at h
    rw [h,cast_even n hn]; ring
  rcases hweight with he|⟨h4,hm'⟩
  · by_cases h : L%4=0 ∨ m<L
    · exact top m he hm h
    · have hmL : m=L := by omega
      subst m
      have h4 : L%4=2 := by omega
      rw [hext h4,top (L-2) (by omega) (by omega) (by omega),top (L-4) (by omega) (by omega) (by omega)]
      push_cast [Nat.cast_sub (show 2≤L by omega),Nat.cast_sub hlarge]
      ring
  · subst m
    rw [hmid h4,top L hL (by omega) (Or.inl h4),top (L-2) (by omega) (by omega) (Or.inl h4)]
    push_cast [Nat.cast_sub (show 2≤L by omega),Nat.cast_sub (show 1≤L by omega)]
    ring

end Defects

#print axioms block_product
#print axioms blocks_trace_ne
#print axioms local_one_bit
#print axioms tower_affine
#print axioms raw_defect_replacement
#print axioms separated_rows
#print axioms extra_midpoint
#print axioms extra_extrapolation
#print axioms periodic_energy_affine
end PC3072Energy
