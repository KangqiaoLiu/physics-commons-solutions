import Mathlib
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.End
import Mathlib.Algebra.Ring.Divisibility.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.List.Count
import Mathlib.Data.List.Rotate
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

open scoped BigOperators InnerProductSpace

namespace PC003072

noncomputable section

inductive Spin
  | plus
  | zero
  | minus
  deriving DecidableEq

instance : Fintype Spin where
  elems := {.plus, .zero, .minus}
  complete s := by cases s <;> decide

inductive Boundary
  | periodic
  | openEnds
  deriving DecidableEq

abbrev Config (n : ℕ) := Fin n → Spin
abbrev State (n : ℕ) := EuclideanSpace ℂ (Config n)
abbrev Operator (n : ℕ) := Matrix (Config n) (Config n) ℂ

def blockSite {n k : ℕ} (start : Fin n) (offset : Fin k) : Fin n :=
  ⟨(start.val + offset.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt start.isLt)⟩

def blockFits {n : ℕ} (bc : Boundary) (start : Fin n) (k : ℕ) : Prop :=
  k ≤ n ∧ (bc = .openEnds → start.val + k ≤ n)

/-- Tensor a block matrix with the identity on all sites outside its ordered block. -/
def embedBlock {n k : ℕ} (start : Fin n) (M : Operator k) : Operator n := by
  classical
  exact fun s t =>
    if ∀ j : Fin n, j ∉ Set.range (blockSite (k := k) start) → s j = t j
    then M (fun offset => s (blockSite start offset)) (fun offset => t (blockSite start offset))
    else 0

def ket₂ (a b : Spin) : State 2 :=
  EuclideanSpace.single ![a, b] 1

def projector {n : ℕ} (W : Submodule ℂ (State n)) : Operator n :=
  Matrix.toEuclideanLin.symm W.starProjection.toLinearMap

/-- The spin-2 Clebsch-Gordan states, with normalization supplied by the projector. -/
def spinTwoSpace : Submodule ℂ (State 2) :=
  Submodule.span ℂ ({
    ket₂ .plus .plus,
    ket₂ .plus .zero + ket₂ .zero .plus,
    ket₂ .plus .minus + (2 : ℂ) • ket₂ .zero .zero + ket₂ .minus .plus,
    ket₂ .zero .minus + ket₂ .minus .zero,
    ket₂ .minus .minus} : Set (State 2))

def threeSiteGround : Submodule ℂ (State 3) :=
  let P := projector spinTwoSpace
  LinearMap.ker (embedBlock (0 : Fin 3) P + embedBlock (1 : Fin 3) P).toEuclideanLin

def raiseSquared : Operator 1 := fun s t =>
  if s 0 = .plus ∧ t 0 = .minus then 2 else 0

def tripleRaising : Operator 3 :=
  ∑ j : Fin 3, (-1 : ℂ) ^ j.val • embedBlock j raiseSquared

def tripleScarSpace : Submodule ℂ (State 3) :=
  ⨆ m : ℕ, threeSiteGround.map (tripleRaising ^ m).toEuclideanLin

def bulkProjector : Operator 3 :=
  projector (tripleScarSpaceᗮ)

def leftProjector : Operator 2 :=
  projector ((Submodule.span ℂ ({
    ket₂ .plus .zero - ket₂ .zero .plus,
    ket₂ .plus .minus - ket₂ .zero .zero,
    ket₂ .plus .plus} : Set (State 2)))ᗮ)

def rightProjector : Operator 2 :=
  projector ((Submodule.span ℂ ({
    ket₂ .plus .zero - ket₂ .zero .plus,
    ket₂ .minus .plus - ket₂ .zero .zero,
    ket₂ .plus .plus} : Set (State 2)))ᗮ)

def compressedAt {n k : ℕ} (start : Fin n) (P : Operator k) : Set (Operator n) :=
  {G | ∃ h : Operator k, h.IsHermitian ∧ G = embedBlock start (P * h * P)}

def endGenerators (n : ℕ) : Set (Operator n) :=
  {G | 2 ≤ n ∧ ∃ j : Fin n,
    (j.val = 0 ∧ G ∈ compressedAt j leftProjector) ∨
    (j.val + 2 = n ∧ G ∈ compressedAt j rightProjector)}

def bondAlgebra (bc : Boundary) (n : ℕ) : Subalgebra ℂ (Operator n) :=
  Algebra.adjoin ℂ (
    {G | ∃ j : Fin n, blockFits bc j 3 ∧ G ∈ compressedAt j bulkProjector} ∪
    if bc = .openEnds then endGenerators n else ∅)

def spinZ : Spin → ℂ
  | .plus => 1
  | .zero => 0
  | .minus => -1

def totalZ (n : ℕ) : Operator n :=
  Matrix.diagonal fun s => ∑ j : Fin n, spinZ (s j)

def liftedAlgebra (bc : Boundary) (n : ℕ) : Subalgebra ℂ (Operator n) :=
  Algebra.adjoin ℂ ((bondAlgebra bc n : Set (Operator n)) ∪ {totalZ n})

/-- A sum of range-at-most-r terms, with site-dependent coefficients. -/
def IsLocal {n : ℕ} (bc : Boundary) (r : ℕ) (H : Operator n) : Prop :=
  ∃ terms : Fin n → Operator r,
    (∀ j, (terms j).IsHermitian ∧ (¬ blockFits bc j r → terms j = 0)) ∧
    H = ∑ j : Fin n, embedBlock j (terms j)

end

end PC003072


-- BlockTensor.lean
section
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
end

-- BulkRankOne.lean
section
open PC003072 Matrix
open scoped ComplexStarModule
namespace PC3072BlockTensor
noncomputable section

theorem projector_hermitian {k : ℕ} (W : Submodule ℂ (State k)) :
    (projector W).IsHermitian := by
  change (projector W).conjTranspose = projector W
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  simp only [projector, LinearEquiv.apply_symm_apply]
  exact W.starProjection_isSymmetric.adjoint_eq

theorem projector_fixes {k : ℕ} (W : Submodule ℂ (State k)) (v : State k) (hv : v ∈ W) :
    (projector W).mulVec v.ofLp = v.ofLp := by
  have h : (projector W).toEuclideanLin v = v := by
    simp only [projector, LinearEquiv.apply_symm_apply]
    exact W.starProjection_eq_self_iff.mpr hv
  exact congrArg WithLp.ofLp h

/-- A projector sandwich fixes the rank-one operator between two vectors in
the projected space. -/
theorem compression_fixes_rank_one {k : ℕ} (W : Submodule ℂ (State k))
    (v w : State k) (hv : v ∈ W) (hw : w ∈ W) :
    projector W * Matrix.vecMulVec v.ofLp (star w.ofLp) * projector W =
      Matrix.vecMulVec v.ofLp (star w.ofLp) := by
  have hrow : star w.ofLp ᵥ* projector W = star w.ofLp := by
    have hh := Matrix.star_mulVec (projector W) w.ofLp
    rw [projector_fixes W w hw, (projector_hermitian W).eq] at hh
    exact hh.symm
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, projector_fixes W v hv, hrow]

theorem embed_add_aux {n k : ℕ} (j : Fin n) (M N : Operator k) :
    embedBlock j (M + N) = embedBlock j M + embedBlock j N := by
  classical
  ext a b
  simp only [embedBlock, Matrix.add_apply]
  split_ifs <;> simp

theorem embed_smul_aux {n k : ℕ} (j : Fin n) (c : ℂ) (M : Operator k) :
    embedBlock j (c • M) = c • embedBlock j M := by
  classical
  ext a b
  simp only [embedBlock, Matrix.smul_apply]
  split_ifs <;> simp

theorem compression_mem_of_hermitian_mem
    {n k : ℕ} (A : Subalgebra ℂ (Operator n)) (j : Fin n) (P : Operator k)
    (hg : compressedAt j P ⊆ A) (h : Operator k) :
    embedBlock j (P * h * P) ∈ A := by
  let u : Operator k := (ℜ h : Operator k)
  let v : Operator k := (ℑ h : Operator k)
  have hu : u.IsHermitian := (ℜ h).prop
  have hv : v.IsHermitian := (ℑ h).prop
  have hsplit : u + Complex.I • v = h := realPart_add_I_smul_imaginaryPart h
  have huA : embedBlock j (P * u * P) ∈ A := hg ⟨u, hu, rfl⟩
  have hvA : embedBlock j (P * v * P) ∈ A := hg ⟨v, hv, rfl⟩
  have hs :
      embedBlock j (P * h * P) =
        embedBlock j (P * u * P) + Complex.I • embedBlock j (P * v * P) := by
    rw [← hsplit, mul_add, add_mul, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, embed_add_aux, embed_smul_aux]
  rw [hs]
  exact A.add_mem huA (Subalgebra.smul_mem A hvA _)

/-- Under the actual registered definitions, a rank-one operator between
any two states orthogonal to the three-site scar space belongs to B. -/
theorem bulk_rank_one_mem {n : ℕ} {bc : Boundary} (j : Fin n) (hj : blockFits bc j 3)
    (v w : State 3) (hv : v ∈ tripleScarSpaceᗮ) (hw : w ∈ tripleScarSpaceᗮ) :
    embedBlock j (Matrix.vecMulVec v.ofLp (star w.ofLp)) ∈ bondAlgebra bc n := by
  have h := compression_mem_of_hermitian_mem (bondAlgebra bc n) j bulkProjector
    (fun _ hG => Algebra.subset_adjoin (Set.mem_union_left _ ⟨j, hj, hG⟩))
    (Matrix.vecMulVec v.ofLp (star w.ofLp))
  rwa [bulkProjector, compression_fixes_rank_one _ _ _ hv hw] at h

#print axioms bulk_rank_one_mem
end
end PC3072BlockTensor
end

-- ProjectionKernels.lean
section
open scoped Matrix ComplexOrder
open Matrix

namespace AKLTSingleLiftAux

/-- A coordinatewise criterion that is stable under matrix application and
sums, used for the configurations with two adjacent minus signs. -/
def RowsPreserve {ι R : Type*} [Zero R] (Q : Matrix ι ι R) (S : Set ι) : Prop :=
  ∀ i ∈ S, ∀ j ∉ S, Q i j = 0

theorem rowsPreserve_mulVec {ι R : Type*} [Fintype ι] [Semiring R]
    {Q : Matrix ι ι R} {S : Set ι} (hQ : RowsPreserve Q S)
    {v : ι → R} (hv : ∀ i ∈ S, v i = 0) :
    ∀ i ∈ S, (Q *ᵥ v) i = 0 := by
  classical
  intro i hi
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j ∈ S
  · rw [hv j hj, mul_zero]
  · rw [hQ i hi j hj, zero_mul]

theorem rowsPreserve_pow_mulVec {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    {Q : Matrix ι ι R} {S : Set ι} (hQ : RowsPreserve Q S)
    {v : ι → R} (hv : ∀ i ∈ S, v i = 0) (n : ℕ) :
    ∀ i ∈ S, (Q ^ n *ᵥ v) i = 0 := by
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    exact rowsPreserve_mulVec hQ ih

/-- If an orthogonal projector fixes a coordinate ket, every vector it
annihilates vanishes at that coordinate. This uses the actual Hermitian
condition rather than a real-matrix shortcut. -/
theorem coord_zero_of_hermitian_fixed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) (hP : P.IsHermitian) (i : ι) (v : ι → ℂ)
    (hfix : P *ᵥ Pi.single i 1 = Pi.single i 1) (hzero : P *ᵥ v = 0) :
    v i = 0 := by
  have hrow : star (Pi.single i (1 : ℂ)) ᵥ* P = star (Pi.single i (1 : ℂ)) := by
    have h := Matrix.star_mulVec P (Pi.single i (1 : ℂ))
    rw [hfix, hP.eq] at h
    exact h.symm
  have he : star (Pi.single i (1 : ℂ)) ⬝ᵥ v = 0 := by
    conv_lhs => rw [← hrow, ← Matrix.dotProduct_mulVec, hzero]
    simp
  have hs : star ((Pi.single i (1 : ℂ)) : ι → ℂ) = Pi.single i (1 : ℂ) := by
    ext j
    by_cases h : j = i <;> simp [h]
  simpa [hs, single_dotProduct] using he

/-- An embedded Hermitian idempotent is positive semidefinite. -/
theorem projection_psd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) (h : P.IsHermitian) (hP : P * P = P) :
    P.PosSemidef := by
  have h' := Matrix.posSemidef_conjTranspose_mul_self P
  rwa [h.eq, hP] at h'

/-- A positive-semidefinite two-term sum has the intersection kernel. -/
theorem kernel_add_psd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q : Matrix ι ι ℂ) (hP : P.PosSemidef) (hQ : Q.PosSemidef) (v : ι → ℂ)
    (hv : (P + Q) *ᵥ v = 0) :
    P *ᵥ v = 0 ∧ Q *ᵥ v = 0 := by
  have hp := hP.dotProduct_mulVec_nonneg v
  have hq := hQ.dotProduct_mulVec_nonneg v
  have hsum : star v ⬝ᵥ (P *ᵥ v) + star v ⬝ᵥ (Q *ᵥ v) = 0 := by
    rw [← dotProduct_add, ← Matrix.add_mulVec, hv]
    simp
  have h₁ : star v ⬝ᵥ (P *ᵥ v) ≤ 0 :=
    le_trans (le_add_of_nonneg_right hq) hsum.le
  have h₂ : star v ⬝ᵥ (Q *ᵥ v) ≤ 0 :=
    le_trans (le_add_of_nonneg_left hp) hsum.le
  exact ⟨hP.dotProduct_mulVec_zero_iff.mp (le_antisymm h₁ hp),
    hQ.dotProduct_mulVec_zero_iff.mp (le_antisymm h₂ hq)⟩

/-- The common projector kernel, and every raised vector from it, vanish
on the coordinates tested by a fixed projector. The raising matrix must
never send a coordinate outside this set into the set. -/
theorem raised_kernel_coordinate_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q R : Matrix ι ι ℂ) (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (S : Set ι) (hfix : ∀ i ∈ S, P *ᵥ Pi.single i 1 = Pi.single i 1)
    (hR : RowsPreserve R S) (g : ι → ℂ) (hg : (P + Q) *ᵥ g = 0)
    (m : ℕ) : ∀ i ∈ S, (R ^ m *ᵥ g) i = 0 := by
  refine rowsPreserve_pow_mulVec hR (fun i hi => ?_) m
  exact coord_zero_of_hermitian_fixed P hP.1 i g (hfix i hi) (kernel_add_psd P Q hP hQ g hg).1

#print axioms raised_kernel_coordinate_zero
#print axioms kernel_add_psd
#print axioms coord_zero_of_hermitian_fixed
#print axioms rowsPreserve_pow_mulVec
end AKLTSingleLiftAux
end

-- OfficialGroundFibers.lean
section
open PC003072 Matrix
open scoped Matrix Kronecker ComplexOrder

namespace PC3072OfficialBridge
open PC3072BlockTensor
noncomputable section

theorem projector_mul_self_aux {k : ℕ} (W : Submodule ℂ (State k)) :
    projector W * projector W = projector W := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul_same]
  simp only [projector, LinearEquiv.apply_symm_apply]
  exact congrArg ContinuousLinearMap.toLinearMap W.isIdempotentElem_starProjection

theorem embed_projector_psd {n k : ℕ} (j : Fin n) (hk : k ≤ n)
    (W : Submodule ℂ (State k)) : (embedBlock j (projector W)).PosSemidef := by
  apply AKLTSingleLiftAux.projection_psd
  · change (embedBlock j (projector W)).conjTranspose = embedBlock j (projector W)
    rw [embedBlock_conjTranspose, (projector_hermitian W).eq]
  · rw [← embedBlock_mul j hk, projector_mul_self_aux]

theorem ground_bond_vanish {v : State 3} (hv : v ∈ threeSiteGround) :
    embedBlock (0 : Fin 3) (projector spinTwoSpace) *ᵥ v.ofLp = 0 ∧
    embedBlock (1 : Fin 3) (projector spinTwoSpace) *ᵥ v.ofLp = 0 := by
  have he := LinearMap.mem_ker.mp hv
  exact AKLTSingleLiftAux.kernel_add_psd _ _
    (embed_projector_psd (0 : Fin 3) (by decide) spinTwoSpace)
    (embed_projector_psd (1 : Fin 3) (by decide) spinTwoSpace) _
    (congrArg WithLp.ofLp he)

/-- Observable fiber when the configuration outside the ordered interval is fixed. -/
def fiber {n k : ℕ} (j : Fin n) (hk : k ≤ n)
    (v : Config n → ℂ) (w : Outside (k := k) j → Spin) : Config k → ℂ :=
  fun a => v ((coord j hk).symm (a,w))

theorem embedBlock_mulVec_fiber {n k : ℕ} (j : Fin n) (hk : k ≤ n) (M : Operator k)
    (v : Config n → ℂ) (w : Outside (k := k) j → Spin) (a : Config k) :
    fiber j hk (embedBlock j M *ᵥ v) w a = (M *ᵥ fiber j hk v w) a := by
  classical
  let e := coord j hk
  let I : Matrix (Outside (k := k) j → Spin) (Outside (k := k) j → Spin) ℂ := 1
  have h (bc : Config k × (Outside (k := k) j → Spin)) :
      embedBlock j M (e.symm (a,w)) (e.symm bc) = M a bc.1 * I w bc.2 := by
    exact congrFun (congrFun (reindex_embedBlock j hk M) (a,w)) bc
  change ∑ c : Config n, embedBlock j M (e.symm (a,w)) c * v c = _
  rw [← e.symm.sum_comp (fun c => embedBlock j M (e.symm (a,w)) c * v c)]
  simp_rw [h]
  rw [Fintype.sum_prod_type]
  change ∑ b : Config k, ∑ c, M a b * I w c * v (e.symm (b,c)) = _
  simp only [I, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  simp [Matrix.mulVec, dotProduct, fiber, e]

theorem ground_fiber_is_killed {v : State 3} (hv : v ∈ threeSiteGround)
    (j : Fin 3) (hj : j = 0 ∨ j = 1) (w : Outside (k := 2) j → Spin) :
    projector spinTwoSpace *ᵥ fiber j (by decide) v.ofLp w = 0 := by
  have hz : embedBlock j (projector spinTwoSpace) *ᵥ v.ofLp = 0 := by
    rcases hj with rfl | rfl
    · exact (ground_bond_vanish hv).1
    · exact (ground_bond_vanish hv).2
  funext a
  rw [← embedBlock_mulVec_fiber, hz]
  rfl

#print axioms ground_bond_vanish
#print axioms embedBlock_mulVec_fiber
#print axioms ground_fiber_is_killed
end
end PC3072OfficialBridge
end

-- LocalRowCertificate.lean
section
/-! Generated exact integer certificates. Source draft; compile in Lean 4.35.0.
Column ordering is lexicographic over (-, 0, +) triples. Ground row ordering
and the sparse certificates are also provided in local_certificate.json.
The finite computations use kernel reduction (`decide`), not native_decide.
-/
namespace PC3072LocalCertificate

def ground : Matrix (Fin 23) (Fin 27) ℤ := Matrix.of ![
  ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
]

def raising : Matrix (Fin 27) (Fin 27) ℤ := Matrix.of ![
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![-2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 2, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![-2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, -2, 0, 0]
]

def tests : Matrix (Fin 25) (Fin 27) ℤ := Matrix.of ![
  ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  ![0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  ![0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0]
]

def coeff0 : Matrix (Fin 25) (Fin 23) ℤ := Matrix.of ![
  ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 1, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 1, 0, -1, 0, 2, 0, -2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, -2, 0, 2, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 2, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, -1, 0, 0, 0, -2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 2, 0, 0, 0, 2, 0, 0]
]

def coeff1 : Matrix (Fin 25) (Fin 23) ℤ := Matrix.of ![
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![-2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![-2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, -2, 0, 2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, -2, 0, 2, 0, -4, 0, 4, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, -2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, -2, 0, 2, 0, -4, 0, 0, 0, 0, 0, 0, 0],
  ![0, -2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 2, 0, 6, 0, 0, 0, 4, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]

def coeff2 : Matrix (Fin 25) (Fin 23) ℤ := Matrix.of ![
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, -8, 0, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![-16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]

def coeff3 : Matrix (Fin 25) (Fin 23) ℤ := Matrix.of ![
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]

def target1 : Matrix (Fin 25) (Fin 27) ℤ := Matrix.of ![
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![-2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![-2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, -2, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, -2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, -2, 0, -4, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 2, 0, 0, 0, -2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0],
  ![0, -2, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 2, 0, 0, 0, -2, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0]
]

def target2 : Matrix (Fin 25) (Fin 27) ℤ := Matrix.of ![
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, -8, 0, 0, 0, 0, 0, 0, 0, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![-16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]

def target3 : Matrix (Fin 25) (Fin 27) ℤ := Matrix.of ![
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]

-- The individual equalities can be compiled separately. If kernel reduction
-- is expensive, split by rows/columns before deciding each integer equality.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem cert0 : tests = coeff0 * ground := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem step1 : tests * raising = target1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem cert1 : target1 = coeff1 * ground := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem step2 : target1 * raising = target2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem cert2 : target2 = coeff2 * ground := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem step3 : target2 * raising = target3 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem cert3 : target3 = coeff3 * ground := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem row_certificate1 : tests * raising = coeff1 * ground := step1.trans cert1

theorem row_certificate2 : (tests * raising) * raising = coeff2 * ground := by
  rw [step1, step2, cert2]

theorem row_certificate3 : ((tests * raising) * raising) * raising = coeff3 * ground := by
  rw [step1, step2, step3, cert3]

#print axioms cert0
#print axioms row_certificate1
#print axioms row_certificate2
#print axioms row_certificate3
end PC3072LocalCertificate
end

-- WordReduction.lean
section
namespace PC3072WordReduction

inductive Letter
  | plus | zero | minus
  deriving DecidableEq

open Letter

abbrev Word := List Letter
def negs (w : Word) := w.count minus

@[simp] theorem negs_append (u v : Word) : negs (u ++ v) = negs u + negs v := by
  simp [negs]

@[simp] theorem negs_nil : negs [] = 0 := rfl
@[simp] theorem negs_p (w : Word) : negs (plus :: w) = negs w := by simp [negs]
@[simp] theorem negs_z (w : Word) : negs (zero :: w) = negs w := by simp [negs]
@[simp] theorem negs_m (w : Word) : negs (minus :: w) = negs w + 1 := by simp [negs]

/-- The five exact amplitude constraints used to remove a pair of consecutive
minus letters in the minus subsequence. Context handles all unaffected sites. -/
structure Rules (f : Word → ℂ) : Prop where
  mm (u v : Word) : f (u ++ [minus, minus] ++ v) = 0
  mz (u v : Word) : f (u ++ [minus, zero] ++ v) = -f (u ++ [zero, minus] ++ v)
  mpp (u v : Word) : f (u ++ [minus, plus, plus] ++ v) = f (u ++ [plus, plus, minus] ++ v)
  mpz (u v : Word) : f (u ++ [minus, plus, zero] ++ v) = f (u ++ [zero, minus, plus] ++ v)
  mpm (u v : Word) : f (u ++ [minus, plus, minus] ++ v) = 2 * f (u ++ [zero, minus, zero] ++ v)

/-- No normal-form confluence is required: known smaller-minus amplitudes
suffice to determine all amplitudes with a second minus. -/
theorem eliminate_gap {f : Word → ℂ} (R : Rules f) (N q : ℕ)
    (lower : ∀ w : Word, w.length = N → negs w < q → f w = 0)
    (g u v : Word) (hg : minus ∉ g)
    (hlen : (u ++ (minus :: g ++ minus :: v)).length = N)
    (hc : negs (u ++ (minus :: g ++ minus :: v)) = q) :
    f (u ++ (minus :: g ++ minus :: v)) = 0 := by
  generalize hgn : g.length = n
  induction n using Nat.strongRecOn generalizing g u v with
  | ind n ih =>
    cases g with
    | nil => simpa using R.mm u v
    | cons a tail =>
      cases a with
      | minus => simp at hg
      | zero =>
        have e := R.mz u (tail ++ minus :: v)
        simp only [List.append_assoc, List.cons_append, List.nil_append] at e
        simp only [List.cons_append]
        rw [e, show u ++ zero :: minus :: (tail ++ minus :: v) =
          (u ++ [zero]) ++ (minus :: tail ++ minus :: v) by simp]
        rw [ih tail.length (by simp at hgn; omega) tail (u ++ [zero]) v (by simpa using hg) _ _ rfl]
        · simp
        · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hlen
        · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hc
      | plus =>
        cases tail with
        | nil =>
          have e := R.mpm u v
          simp only [List.append_assoc, List.cons_append, List.nil_append] at e
          rw [show u ++ (minus :: [plus] ++ minus :: v) = u ++ minus :: plus :: minus :: v by rfl, e]
          rw [lower]
          · simp
          · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hlen
          · simp at hc ⊢
            omega
        | cons b s =>
          cases b with
          | minus => simp at hg
          | plus =>
            have e := R.mpp u (s ++ minus :: v)
            simp only [List.append_assoc, List.cons_append, List.nil_append] at e
            simp only [List.cons_append]
            rw [e, show u ++ plus :: plus :: minus :: (s ++ minus :: v) =
              (u ++ [plus, plus]) ++ (minus :: s ++ minus :: v) by simp]
            apply ih s.length (by simp at hgn; omega) s (u ++ [plus, plus]) v (by simpa using hg) _ _ rfl
            · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hlen
            · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hc
          | zero =>
            have e := R.mpz u (s ++ minus :: v)
            simp only [List.append_assoc, List.cons_append, List.nil_append] at e
            simp only [List.cons_append]
            rw [e, show u ++ zero :: minus :: plus :: (s ++ minus :: v) =
              (u ++ [zero]) ++ (minus :: (plus :: s) ++ minus :: v) by simp]
            apply ih (plus :: s).length (by simp at hgn ⊢; omega) (plus :: s) (u ++ [zero]) v (by simpa using hg) _ _ rfl
            · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hlen
            · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hc

theorem first_minus (w : Word) (h : minus ∈ w) :
    ∃ u v : Word, minus ∉ u ∧ w = u ++ minus :: v := by
  induction w with
  | nil => simp at h
  | cons a t ih =>
    by_cases ha : a = minus
    · subst a
      exact ⟨[], t, by simp, rfl⟩
    · have ht : minus ∈ t := by simpa [Ne.symm ha] using h
      obtain ⟨u, v, hu, e⟩ := ih ht
      exact ⟨a :: u, v, by simp [Ne.symm ha, hu], by simp [e]⟩

theorem two_minus_gap (w : Word) (h : 2 ≤ negs w) :
    ∃ u g v : Word, minus ∉ g ∧ w = u ++ (minus :: g ++ minus :: v) := by
  have hw : minus ∈ w := List.count_pos_iff.mp (by unfold negs at h; omega)
  obtain ⟨u, t, hu, rfl⟩ := first_minus w hw
  have hz : negs u = 0 := List.count_eq_zero_of_not_mem hu
  have ht : minus ∈ t := List.count_pos_iff.mp (by simp [hz] at h; unfold negs at h; omega)
  obtain ⟨g, v, hg, rfl⟩ := first_minus t ht
  exact ⟨u, g, v, hg, by simp⟩

/-- At each fixed length it suffices to prove zero amplitudes on configurations
with no more than one minus. This conclusion is valid for either boundary. -/
theorem determined_by_at_most_one_minus {f : Word → ℂ} (R : Rules f) (N : ℕ)
    (base : ∀ w : Word, w.length = N → negs w ≤ 1 → f w = 0) :
    ∀ w : Word, w.length = N → f w = 0 := by
  intro w hlen
  generalize h : negs w = k
  induction k using Nat.strongRecOn generalizing w with
  | ind k ih =>
    by_cases hk : k ≤ 1
    · exact base w hlen (h ▸ hk)
    · obtain ⟨u, g, v, hg, rfl⟩ := two_minus_gap w (by omega)
      exact eliminate_gap R N k (fun a ha hb => ih (negs a) hb a ha rfl) g u v hg hlen h

structure ZeroRules (f : Word → ℂ) : Prop where
  zpp (u v : Word) : f (u ++ [zero, plus, plus] ++ v) = -f (u ++ [plus, plus, zero] ++ v)
  zz (u v : Word) : f (u ++ [plus, minus] ++ v) + f (u ++ [minus, plus] ++ v) +
    2 * f (u ++ [zero, zero] ++ v) = 0
  zpz (u v : Word) : 2 * f (u ++ [zero, plus, zero] ++ v) +
    f (u ++ [plus, plus, minus] ++ v) - f (u ++ [plus, minus, plus] ++ v) = 0

/-- With all one-minus amplitudes zero, two zero letters separated by
any plus-only gap force the original amplitude to vanish. -/
theorem eliminate_two_zero {f : Word → ℂ} (R : ZeroRules f) (N : ℕ)
    (one : ∀ w : Word, w.length = N → negs w = 1 → f w = 0)
    (k : ℕ) (u v : Word)
    (hlen : (u ++ (zero :: List.replicate k plus ++ zero :: v)).length = N)
    (hc : negs (u ++ (zero :: List.replicate k plus ++ zero :: v)) = 0) :
    f (u ++ (zero :: List.replicate k plus ++ zero :: v)) = 0 := by
  induction k using Nat.strongRecOn generalizing u v with
  | ind k ih =>
    obtain _ | k := k
    · have hlem (a b : Letter) (h : negs [a,b] = 1) : f (u ++ [a,b] ++ v) = 0 := by
        apply one
        · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hlen
        · rw [negs_append, negs_append, h]
          simp at hc
          omega
      have e := R.zz u v
      simp only [hlem plus minus (by simp), hlem minus plus (by simp), zero_add] at e
      have hz := (mul_eq_zero.mp e).resolve_left (by norm_num)
      simpa using hz
    obtain _ | k := k
    · have hlem (a b c : Letter) (h : negs [a,b,c] = 1) : f (u ++ [a,b,c] ++ v) = 0 := by
        apply one
        · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hlen
        · rw [negs_append, negs_append, h]
          simp at hc
          omega
      have e := R.zpz u v
      rw [hlem plus plus minus (by simp), hlem plus minus plus (by simp),
        add_zero, sub_zero] at e
      have hz := (mul_eq_zero.mp e).resolve_left (by norm_num)
      simpa using hz
    · have e := R.zpp u (List.replicate k plus ++ zero :: v)
      simp only [List.append_assoc, List.cons_append, List.nil_append] at e
      simp only [List.replicate_succ, List.cons_append]
      rw [e, show u ++ plus :: plus :: zero :: (List.replicate k plus ++ zero :: v) =
        (u ++ [plus,plus]) ++ (zero :: List.replicate k plus ++ zero :: v) by simp]
      rw [ih k (by omega) (u ++ [plus,plus]) v]
      · simp
      · simpa [List.replicate_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hlen
      · simpa [List.replicate_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hc

theorem first_zero (w : Word) (h : zero ∈ w) :
    ∃ u v : Word, zero ∉ u ∧ w = u ++ zero :: v := by
  induction w with
  | nil => simp at h
  | cons a t ih =>
    by_cases ha : a = zero
    · subst a
      exact ⟨[], t, by simp, rfl⟩
    · obtain ⟨u, v, hu, e⟩ := ih (by simpa [Ne.symm ha] using h)
      exact ⟨a :: u, v, by simp [Ne.symm ha, hu], by simp [e]⟩

theorem all_plus (g : Word) (hm : minus ∉ g) (hz : zero ∉ g) :
    g = List.replicate g.length plus := by
  induction g with
  | nil => rfl
  | cons a t ih =>
    cases a with
    | minus => simp at hm
    | zero => simp at hz
    | plus => simpa [List.replicate_succ] using congrArg (List.cons plus) (ih (by simpa using hm) (by simpa using hz))

/-- The only free evaluations needed after these local rewrites are on words
with exactly one minus, or with no minus and at most one zero. -/
theorem determined_by_one_minus_and_single_zero {f : Word → ℂ}
    (R : Rules f) (Z : ZeroRules f) (N : ℕ)
    (one : ∀ w : Word, w.length = N → negs w = 1 → f w = 0)
    (low : ∀ w : Word, w.length = N → negs w = 0 → w.count zero ≤ 1 → f w = 0) :
    ∀ w : Word, w.length = N → f w = 0 := by
  apply determined_by_at_most_one_minus R N
  intro w hl hm
  by_cases e : negs w = 1
  · exact one w hl e
  have hn : negs w = 0 := by omega
  by_cases h : w.count zero ≤ 1
  · exact low w hl hn h
  have hz : zero ∈ w := List.count_pos_iff.mp (by omega)
  obtain ⟨u,t,hu,rfl⟩ := first_zero w hz
  have he : u.count zero = 0 := List.count_eq_zero_of_not_mem hu
  have ht : zero ∈ t := List.count_pos_iff.mp (by simp [he] at h; omega)
  obtain ⟨g,v,hg,rfl⟩ := first_zero t ht
  have hgm : minus ∉ g := by
    apply List.count_eq_zero.mp
    change negs g = 0
    simp at hn
    omega
  rw [all_plus g hgm hg] at hn hl ⊢
  exact eliminate_two_zero Z N one g.length u v hl hn

structure OneMinusRules (f : Word → ℂ) : Prop where
  zpm (u v : Word) : f (u ++ [zero, plus, minus] ++ v) =
    f (u ++ [plus, minus, zero] ++ v)

theorem one_minus_push_zero {f : Word → ℂ} (R : Rules f) (Z : ZeroRules f)
    (S : OneMinusRules f) (k : ℕ) (u v : Word) :
    f (u ++ (zero :: List.replicate k plus ++ minus :: v)) = 0 ↔
    f (u ++ List.replicate k plus ++ minus :: zero :: v) = 0 := by
  induction k using Nat.strongRecOn generalizing u with
  | ind k ih =>
    obtain _ | k := k
    · simpa using (show f (u ++ [zero,minus] ++ v) = 0 ↔
          f (u ++ [minus,zero] ++ v) = 0 by rw [R.mz u v, neg_eq_zero])
    obtain _ | k := k
    · simpa using (show f (u ++ [zero,plus,minus] ++ v) = 0 ↔
          f (u ++ [plus,minus,zero] ++ v) = 0 by rw [S.zpm u v])
    · have e := Z.zpp u (List.replicate k plus ++ minus :: v)
      simp only [List.append_assoc, List.cons_append, List.nil_append] at e
      simp only [List.replicate_succ, List.cons_append]
      rw [e, neg_eq_zero]
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        ih k (by omega) (u ++ [plus,plus])

theorem last_zero (w : Word) (h : zero ∈ w) :
    ∃ u v : Word, zero ∉ v ∧ w = u ++ zero :: v := by
  obtain ⟨u,v,hu,he⟩ := first_zero w.reverse (by simpa using h)
  refine ⟨v.reverse, u.reverse, by simpa, ?_⟩
  simpa [List.reverse_append] using congrArg List.reverse he

/-- All exactly-one-minus words are determined by those whose prefix before
the minus is plus-only. The suffix keeps its length and its zero count. -/
theorem one_minus_left_sort {f : Word → ℂ} (R : Rules f) (Z : ZeroRules f)
    (S : OneMinusRules f) (N : ℕ)
    (base : ∀ k : ℕ, ∀ v : Word, minus ∉ v →
      (List.replicate k plus ++ minus :: v).length = N →
      f (List.replicate k plus ++ minus :: v) = 0)
    (u v : Word) (hu : minus ∉ u) (hv : minus ∉ v)
    (hl : (u ++ minus :: v).length = N) : f (u ++ minus :: v) = 0 := by
  generalize he : u.count zero = k
  induction k using Nat.strongRecOn generalizing u v with
  | ind k ih =>
    by_cases hz : zero ∈ u
    · obtain ⟨a,b,hb,rfl⟩ := last_zero u hz
      have ham : minus ∉ a := by
        intro ha'
        exact hu (by simp [ha'])
      have hbm : minus ∉ b := by
        intro hb'
        exact hu (by simp [hb'])
      have eb := all_plus b hbm hb
      rw [eb, List.append_assoc, List.cons_append]
      apply (one_minus_push_zero R Z S b.length a v).mpr
      have he' : a.count zero < k := by
        have hh : b.count zero = 0 := List.count_eq_zero_of_not_mem hb
        simp [hh] at he
        omega
      have hn : minus ∉ a ++ List.replicate b.length plus := by
        simp [ham, List.mem_replicate]
      have hv' : minus ∉ zero :: v := by simp [hv]
      have hc' : (a ++ List.replicate b.length plus).count zero = a.count zero := by
        rw [List.count_append, add_eq_left]
        exact List.count_eq_zero_of_not_mem (by simp [List.mem_replicate])
      apply ih (a.count zero) he' (a ++ List.replicate b.length plus) (zero :: v) hn hv' _ hc'
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hl
    · rw [all_plus u hu hz]
      apply base _ v hv
      simpa using hl

#print axioms one_minus_left_sort
#print axioms determined_by_one_minus_and_single_zero
#print axioms eliminate_two_zero
#print axioms determined_by_at_most_one_minus
#print axioms eliminate_gap
end PC3072WordReduction
end

-- IntegerMPS.lean
section
/-! PC-3072: exact integer virtual gauge, triple ground/raised fibers and
    arbitrary-length nonzero representatives. Independent of official definitions.
    The finite arithmetic certificates are verified entrywise by kernel reduction.
    This source has not been compiled in the thread environment. -/
namespace PC3072IntegerMPS
open PC3072WordReduction
open PC3072WordReduction.Letter
open PC3072LocalCertificate (ground raising tests)

abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ

def tensor : Letter → Mat
  | minus => !![0, 0; -1, 0]
  | zero => !![-1, 0; 0, 1]
  | plus => !![0, 2; 0, 0]

/-- true = odd one-based site, false = even one-based site. -/
def coherent (oddSite : Bool) : Letter → Mat
  | minus => tensor minus
  | zero => tensor zero
  | plus => if oddSite then !![0, 2; 1, 0] else !![0, 2; -1, 0]

/-- Ordered product with the staggering toggled at every site. -/
def wordProduct : Bool → List Letter → Mat
  | _, [] => 1
  | phase, a :: w => coherent phase a * wordProduct (!phase) w

/-- The phase of the next site after a prefix of length n. -/
def phaseAfter : Bool → ℕ → Bool
  | phase, 0 => phase
  | phase, n+1 => phaseAfter (!phase) n

/-- The ordered product factors at any cut, with the appropriate next phase. -/
theorem wordProduct_append (phase : Bool) (u v : List Letter) :
    wordProduct phase (u ++ v) =
      wordProduct phase u * wordProduct (phaseAfter phase u.length) v := by
  induction u generalizing phase with
  | nil => simp [wordProduct, phaseAfter]
  | cons a u ih =>
      simp only [List.cons_append, List.length_cons, wordProduct, phaseAfter, ih]
      rw [Matrix.mul_assoc]

/-- Lexicographic order (-,0,+), as in LocalRowCertificate. -/
def digit : ℕ → Letter
  | 0 => minus
  | 1 => zero
  | _ => plus

def triple (i : Fin 27) : List Letter :=
  [digit (i.val / 9), digit ((i.val / 3) % 3), digit (i.val % 3)]

def groundProduct (i : Fin 27) : Mat :=
  tensor (digit (i.val / 9)) * tensor (digit ((i.val / 3) % 3)) *
    tensor (digit (i.val % 3))

/-- Four virtual matrix entries in row-major order. -/
def flatten (T : Mat) (j : Fin 4) : ℤ :=
  T ⟨j.val / 2, by have := j.isLt; omega⟩ ⟨j.val % 2, by omega⟩

def V : Matrix (Fin 27) (Fin 4) ℤ := fun i j => flatten (groundProduct i) j

def W (phase : Bool) : Matrix (Fin 27) (Fin 4) ℤ :=
  fun i j => flatten (wordProduct phase (triple i)) j

def groundAll : Matrix (Fin 30) (Fin 27) ℤ := Matrix.of ![
  ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  ![0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  ![0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
]

def V1 : Matrix (Fin 27) (Fin 4) ℤ := Matrix.of ![
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, -4, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 2, 0],
  ![0, 0, 0, 0],
  ![0, 0, 2, 0],
  ![-4, 0, 0, -4],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 2, 0],
  ![4, 0, 0, -4],
  ![0, 0, -4, 0],
  ![4, 0, 0, 4],
  ![0, -8, 0, 0]
]

def V2 : Matrix (Fin 27) (Fin 4) ℤ := Matrix.of ![
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 16, 0]
]

def V3 : Matrix (Fin 27) (Fin 4) ℤ := Matrix.of ![
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0],
  ![0, 0, 0, 0]
]

def high : Matrix (Fin 27) (Fin 3) ℤ := Matrix.of ![
  ![0, 0, 0],
  ![0, 0, 0],
  ![0, 0, 0],
  ![0, 0, 0],
  ![0, 0, 0],
  ![0, 0, 0],
  ![0, 0, 0],
  ![0, 0, 0],
  ![0, 0, 0],
  ![0, 0, 0],
  ![0, 0, 0],
  ![0, 0, 0],
  ![0, 0, 0],
  ![0, 0, 0],
  ![0, 0, 0],
  ![0, 0, 0],
  ![0, 0, 0],
  ![0, 0, -1],
  ![0, 0, 0],
  ![0, 0, 0],
  ![0, 0, 0],
  ![0, 0, 0],
  ![0, 0, 0],
  ![0, 1, 0],
  ![0, 0, 0],
  ![0, 0, 1],
  ![1, 0, 0]
]

def highCoeff : Matrix (Fin 4) (Fin 3) ℤ := Matrix.of ![
  ![0, 1, 1],
  ![-1, 0, 0],
  ![0, 0, 0],
  ![0, -1, 1]
]

-- Individual entries, rather than one enormous decidable matrix equality.
set_option maxRecDepth 10000
set_option maxHeartbeats 0

theorem all_ground_constraints : groundAll * V = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem independent_ground_constraints : ground * V = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem raise_once : raising * V = V1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem raise_twice : raising * V1 = V2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem raise_thrice : raising * V2 = V3 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Multiply by 48 to clear the denominators of exp(Q/2). -/
theorem odd_raised_expansion :
    (48 : ℤ) • W true = (48 : ℤ) • V + (24 : ℤ) • V1 + (6 : ℤ) • V2 + V3 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Reversing the staggering replaces Q by -Q. -/
theorem even_raised_expansion :
    (48 : ℤ) • W false = (48 : ℤ) • V - (24 : ℤ) • V1 + (6 : ℤ) • V2 - V3 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- All 25 local amplitude relations hold in every virtual component. -/
theorem all_local_constraints (phase : Bool) : tests * W phase = 0 := by
  cases phase <;> ext i j <;> fin_cases i <;> fin_cases j <;> decide

/-- Holds for arbitrary exterior linear combinations of the virtual entries. -/
theorem local_constraints_fiber {k : Type*} [Fintype k] (phase : Bool)
    (exterior : Matrix (Fin 4) k ℤ) : tests * (W phase * exterior) = 0 := by
  rw [← Matrix.mul_assoc, all_local_constraints, Matrix.zero_mul]

/-- Columns: +++, +0+, ++0 - 0++. A scaled certificate of membership in the
    raised ground space. The opposite phase uses the negative coefficients. -/
theorem high_weight_expansion : (8 : ℤ) • high = V1 * highCoeff := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem high_weight_constraints : tests * high = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Zero tensors square to the identity. -/
theorem zero_pair : tensor zero * tensor zero = (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem zero_run (k : ℕ) (phase : Bool) :
    wordProduct phase (List.replicate (2*k) zero) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [show 2*(k+1) = (2*k+1)+1 by omega]
      simp only [List.replicate_succ, wordProduct, coherent, Bool.not_not, ih]
      rw [← Matrix.mul_assoc, zero_pair, one_mul]

/-- The odd-even pair is -2 Z in the integer gauge. -/
theorem plus_pair : coherent true plus * coherent false plus = !![-2, 0; 0, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

def representative (n k : ℕ) : List Letter :=
  List.replicate (2*n+1) plus ++ minus :: List.replicate (2*k) zero

def repValue (n : ℕ) : Mat := !![-2 * (-2 : ℤ)^n, 0; 0, 0]

theorem rep_base (k : ℕ) : wordProduct true (representative 0 k) = repValue 0 := by
  change coherent true plus * (tensor minus * wordProduct true (List.replicate (2*k) zero)) = repValue 0
  rw [zero_run k true, mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Adding two pluses preserves the staggering and multiplies the sole
    nonzero virtual entry by -2. -/
theorem rep_step (n : ℕ) :
    (coherent true plus * coherent false plus) * repValue n = repValue (n+1) := by
  rw [plus_pair]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [repValue, Matrix.mul_apply, Fin.sum_univ_two, pow_succ] <;> ring

/-- Exact product for every n,k, not just finite tested chain lengths. -/
theorem representative_product (n k : ℕ) :
    wordProduct true (representative n k) = repValue n := by
  induction n with
  | zero => exact rep_base k
  | succ n ih =>
      have hword : representative (n+1) k = plus :: plus :: representative n k := by
        unfold representative
        rw [show 2*(n+1)+1 = ((2*n+1)+1)+1 by omega]
        simp only [List.replicate_succ, List.cons_append]
      rw [hword]
      simp only [wordProduct, Bool.not_not, ih]
      rw [← Matrix.mul_assoc]
      exact rep_step n

theorem representative_trace (n k : ℕ) :
    Matrix.trace (wordProduct true (representative n k)) = -2 * (-2 : ℤ)^n := by
  rw [representative_product]
  simp [repValue, Matrix.trace, Matrix.diag, Fin.sum_univ_two]

theorem representative_trace_ne_zero (n k : ℕ) :
    Matrix.trace (wordProduct true (representative n k)) ≠ 0 := by
  rw [representative_trace]
  exact mul_ne_zero (by decide) (pow_ne_zero _ (by decide))

theorem representative_length (n k : ℕ) : (representative n k).length = 2*(n+k+1) := by
  simp [representative]
  omega

/-- Direct parametrization by half-length and tower index. -/
theorem tower_representative_ne_zero (m n : ℕ) (hn : n < m) :
    Matrix.trace (wordProduct true
      (List.replicate (2*n+1) plus ++ minus :: List.replicate (2*m-2*n-2) zero)) ≠ 0 := by
  have h : 2*m-2*n-2 = 2*(m-n-1) := by omega
  rw [h]
  exact representative_trace_ne_zero n (m-n-1)

#print axioms wordProduct_append
#print axioms all_ground_constraints
#print axioms independent_ground_constraints
#print axioms odd_raised_expansion
#print axioms even_raised_expansion
#print axioms all_local_constraints
#print axioms high_weight_expansion
#print axioms representative_trace_ne_zero
#print axioms tower_representative_ne_zero
end PC3072IntegerMPS
end

-- DefectTransfer.lean
section
/-! Exact integer transfer calculation for the separated defects of PC-3072.
The normalization common to all words with the same defect count is omitted. -/
namespace PC3072Transfer

abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ

/-- Signed monomial matrix: (-1)^s Z^p X^q. -/
def M (s p q : Bool) : Mat :=
  (if s then (-1 : ℤ) else 1) •
    if q then (if p then !![0, 1; -1, 0] else !![0, 1; 1, 0])
    else (if p then !![1, 0; 0, -1] else !![1, 0; 0, 1])

theorem mul_m (s p q t u v : Bool) :
    M s p q * M t u v =
      M (xor (xor s t) (q && u)) (xor p u) (xor q v) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    cases s <;> cases p <;> cases q <;> cases t <;> cases u <;> cases v <;> decide

theorem one_m : M false false false = (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem trace_m (s p q : Bool) :
    Matrix.trace (M s p q) = if p || q then 0 else if s then -2 else 2 := by
  cases s <;> cases p <;> cases q <;> decide

/-- Four phases of the defect insertion, in the order of positions 1 through 4. -/
def D (j : ℕ) : Mat :=
  M (decide (j % 4 ≤ 1)) (j % 2 == 1) true

/-- Physical phases as printed in the proof. -/
theorem phase_table :
    D 1 = !![0, -1; 1, 0] ∧ D 2 = !![0, 1; 1, 0] ∧
    D 3 = !![0, 1; -1, 0] ∧ D 4 = !![0, -1; -1, 0] := by decide

theorem sign_toggle (s p q : Bool) : M (!s) p q = - M s p q := by
  ext i j
  fin_cases i <;> fin_cases j <;> cases s <;> cases p <;> cases q <;> decide

theorem shift_two (j : ℕ) : D (j+2) = - D j := by
  unfold D
  have hp : (j+2) % 2 = j % 2 := by omega
  rw [hp, ← sign_toggle]
  have hs : decide ((j + 2) % 4 ≤ 1) = !decide (j % 4 ≤ 1) := by
    by_cases h : j % 4 ≤ 1 <;> simp [h] <;> omega
  rw [hs]

def parity (js : List ℕ) : Bool := js.foldr (fun j p => xor (j % 2 == 1) p) false

def countParity (js : List ℕ) : Bool := js.foldr (fun _ p => xor true p) false

theorem product_shape (js : List ℕ) :
    ∃ s, (js.map D).prod = M s (parity js) (countParity js) := by
  induction js with
  | nil => exact ⟨false, one_m.symm⟩
  | cons j js ih =>
    obtain ⟨s, hs⟩ := ih
    simp only [List.map_cons, List.prod_cons, hs, parity, countParity, List.foldr_cons, D, mul_m]
    exact ⟨_, rfl⟩

/-- The seam matrix can be either I or -Z; its overall sign is irrelevant to
the nonvanishing condition. -/
theorem defect_trace_nonzero (js : List ℕ) (seam : Bool) :
    Matrix.trace ((js.map D).prod * M seam seam false) ≠ 0 ↔
      parity js = seam ∧ countParity js = false := by
  obtain ⟨s, hs⟩ := product_shape js
  rw [hs, mul_m, trace_m]
  cases s <;> cases seam <;> cases parity js <;> cases countParity js <;> decide

/-- Moving one insertion two sites, without moving it past another,
changes the sign of the trace for every fixed surrounding product. -/
theorem replacement_two (left right : Mat) (j : ℕ) :
    Matrix.trace (left * D (j+2) * right) =
      - Matrix.trace (left * D j * right) := by
  rw [shift_two, Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg]

theorem parity_cons (j : ℕ) (xs : List ℕ) :
    parity (j :: xs) = xor (j % 2 == 1) (parity xs) := rfl

theorem parity_replacement_one (left right : List ℕ) (j : ℕ) :
    parity (left ++ (j+1) :: right) = !parity (left ++ j :: right) := by
  induction left with
  | nil =>
    simp only [List.nil_append, parity_cons]
    have hh : ((j + 1) % 2 == 1) = !(j % 2 == 1) := by
      by_cases h : j % 2 = 1
      · have hk : (j+1) % 2 = 0 := by omega
        simp [h, hk]
      · have hk : (j+1) % 2 = 1 := by omega
        simp [h, hk]
    rw [hh]
    cases (j % 2 == 1) <;> cases parity right <;> decide
  | cons x xs ih =>
    simp only [List.cons_append, parity_cons, ih]
    cases (x % 2 == 1) <;> cases parity (xs ++ j :: right) <;> decide

/-- An adjacent move flips the parity that controls nonvanishing. -/
theorem replacement_one_vanishes (left right : List ℕ) (j : ℕ) (seam : Bool)
    (h : Matrix.trace (((left ++ j :: right).map D).prod * M seam seam false) ≠ 0) :
    Matrix.trace (((left ++ (j+1) :: right).map D).prod * M seam seam false) = 0 := by
  have hpar := ((defect_trace_nonzero _ seam).mp h).1
  by_contra hn
  have hpar' := ((defect_trace_nonzero _ seam).mp hn).1
  rw [parity_replacement_one, hpar] at hpar'
  cases seam <;> contradiction

/-- Normalized plus transfer, and prefix after j plus sites. -/
def B (j : ℕ) : Mat := M false (j % 2 == 0) true

def plusPrefix (j : ℕ) : Mat :=
  M (decide (2 ≤ j % 4)) (decide (2 ≤ j % 4)) (j % 2 == 1)

def letter (j : ℕ) (defect : Bool) : Mat :=
  if defect then M true true false else B j

def insertion (j : ℕ) (defect : Bool) : Mat :=
  if defect then D j else 1

theorem prefix_zero : plusPrefix 0 = 1 := one_m

theorem step (j : ℕ) (b : Bool) :
    plusPrefix j * letter (j+1) b = insertion (j+1) b * plusPrefix (j+1) := by
  have h₂ : j % 2 = (j % 4) % 2 := by omega
  have k₂ : (j+1) % 2 = ((j % 4) + 1) % 2 := by omega
  have k₄ : (j+1) % 4 = ((j % 4) + 1) % 4 := by omega
  have cases₄ : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
  cases b <;> simp only [letter, insertion, Bool.false_eq_true, ite_false, ite_true,
    B, D, plusPrefix, one_mul, mul_m, h₂, k₂, k₄] <;>
    rcases cases₄ with h | h | h | h <;> rw [h] <;> rfl

def transferWord (j : ℕ) : List Bool → Mat
  | [] => 1
  | b :: bs => letter (j+1) b * transferWord (j+1) bs

def insertionWord (j : ℕ) : List Bool → Mat
  | [] => 1
  | b :: bs => insertion (j+1) b * insertionWord (j+1) bs

theorem transfer_word (bs : List Bool) (j : ℕ) :
    plusPrefix j * transferWord j bs =
      insertionWord j bs * plusPrefix (j + bs.length) := by
  induction bs generalizing j with
  | nil => simp [transferWord, insertionWord]
  | cons b bs ih =>
    have he : j + (b :: bs).length = j + 1 + bs.length := by simp; omega
    rw [transferWord, insertionWord, he, ← mul_assoc, step, mul_assoc, ih, mul_assoc]

theorem seam (L : ℕ) (h : L % 2 = 0) :
    plusPrefix L = M (decide (L % 4 = 2)) (decide (L % 4 = 2)) false := by
  have hs : (2 ≤ L % 4) ↔ L % 4 = 2 := by omega
  simp [plusPrefix, h, hs]

def positions (j : ℕ) : List Bool → List ℕ
  | [] => []
  | b :: bs => if b then (j+1) :: positions (j+1) bs else positions (j+1) bs

theorem insertion_word_positions (bs : List Bool) (j : ℕ) :
    insertionWord j bs = ((positions j bs).map D).prod := by
  induction bs generalizing j with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [insertion, insertionWord, positions, ih]

/-- Certified nonvanishing test for every normalized periodic plus/zero word
of even length; no size cutoff or random testing enters this lemma. -/
theorem even_word_trace_nonzero (bs : List Bool) (h : bs.length % 2 = 0) :
    Matrix.trace (transferWord 0 bs) ≠ 0 ↔
      parity (positions 0 bs) = decide (bs.length % 4 = 2) ∧
      countParity (positions 0 bs) = false := by
  have hw := transfer_word bs 0
  rw [prefix_zero, one_mul, Nat.zero_add, seam _ h, insertion_word_positions] at hw
  rw [hw, defect_trace_nonzero]

#print axioms phase_table
#print axioms shift_two
#print axioms defect_trace_nonzero
#print axioms replacement_two
#print axioms replacement_one_vanishes
#print axioms transfer_word
#print axioms seam
#print axioms even_word_trace_nonzero

end PC3072Transfer
end

-- CommutingNilpotents.lean
section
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
end

-- TowerRecurrence.lean
section
/- Abstract recurrence used in Section 4 of PROOF.md.
   This file is not the registered PC-3072 theorem. -/
namespace AKLTSingleLiftAux

def delta {R : Type*} [Sub R] : ℕ → (ℕ → R) → ℕ → R
  | 0, f, n => f n
  | k + 1, f, n => delta k f (n + 1) - delta k f n

theorem delta_sub {R : Type*} [AddCommGroup R] (k : ℕ) (f g : ℕ → R) (n : ℕ) :
    delta k (fun j => f j - g j) n = delta k f n - delta k g n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [delta, ih]
    abel

theorem delta_last {R : Type*} [AddCommGroup R] (k n : ℕ) (f : ℕ → R)
    (h : ∀ j < k, f (n+j) = 0) :
    delta k f n = f (n+k) := by
  induction k generalizing n with
  | zero => simp [delta]
  | succ k ih =>
      have ha : ∀ j < k, f ((n+1)+j) = 0 := by
        intro j hj
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h (j+1) (by omega)
      have hb : ∀ j < k, f (n+j) = 0 := fun j hj => h j (by omega)
      simp only [delta, ih (n+1) ha, ih n hb, h k (by omega), sub_zero]
      congr 1
      omega

theorem delta_affine (k : ℕ) (hk : 2 ≤ k) (a b : ℂ) (n : ℕ) :
    delta k (fun j => a + b * (j : ℂ)) n = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m+2 := ⟨k-2, by omega⟩
  clear hk
  induction m generalizing n with
  | zero => simp [delta, Nat.cast_add]; ring
  | succ m ih =>
    have e : m+1+2 = (m+2)+1 := by omega
    rw [e, delta, ih, ih, sub_self]

theorem affine_extension (m N : ℕ) (hm : 2 ≤ m) (f : ℕ → ℂ) (a b : ℂ)
    (hfirst : ∀ n < m, n ≤ N → f n = a+b*(n:ℂ))
    (hdelta : ∀ n, n+m ≤ N → delta m f n = 0) :
    ∀ n ≤ N, f n = a+b*(n:ℂ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hnm : n < m
    · exact hfirst n hnm hn
    let t := n-m
    have ht : t+m=n := by dsimp [t]; omega
    have hh : ∀ j < m, (f (t+j) - (a+b*((t+j:ℕ):ℂ))) = 0 := by
      intro j hj
      rw [ih (t+j) (by omega) (by omega), sub_self]
    have e := delta_last m t (fun j => f j - (a+b*(j:ℂ))) hh
    rw [delta_sub, hdelta t (by omega), delta_affine m hm, sub_self, ht] at e
    exact sub_eq_zero.mp e.symm

section
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def iterBracket (Q H : V →ₗ[ℂ] V) : ℕ → V →ₗ[ℂ] V
  | 0 => H
  | k+1 => (iterBracket Q H k).comp Q - Q.comp (iterBracket Q H k)

theorem square_zero_gives_bracket_cube_zero (Q H : V →ₗ[ℂ] V)
    (hsq : Q.comp Q = 0) : iterBracket Q H 3 = 0 := by
  have hsq' (v : V) : Q (Q v) = 0 := by
    change (Q.comp Q) v = 0
    rw [hsq, LinearMap.zero_apply]
  ext v
  simp [iterBracket, LinearMap.comp_apply, map_sub, hsq']

theorem iterBracket_on_tower (Q H : V →ₗ[ℂ] V) (w : ℕ → V) (e : ℕ → ℂ)
    (hq : ∀ n, Q (w n) = w (n+1))
    (he : ∀ n, H (w n) = e n • w n)
    (k n : ℕ) :
    iterBracket Q H k (w n) = delta k e n • w (n+k) := by
  induction k generalizing n with
  | zero => simpa [iterBracket, delta] using he n
  | succ k ih =>
    simp only [iterBracket, LinearMap.sub_apply, LinearMap.comp_apply, delta]
    rw [hq, ih, ih, map_smul, hq, sub_smul]
    have h1 : n + 1 + k = n + (k + 1) := by omega
    have h2 : n + k + 1 = n + (k + 1) := by omega
    rw [h1,h2]

theorem nilpotent_commutator_forces_affine
    (Q H : V →ₗ[ℂ] V) (w : ℕ → V) (e : ℕ → ℂ)
    (hq : ∀ n, Q (w n) = w (n+1))
    (he : ∀ n, H (w n) = e n • w n)
    (m N : ℕ) (hm : 2 ≤ m)
    (hnil : iterBracket Q H m = 0)
    (hnz : ∀ k ≤ N, w k ≠ 0)
    (a b : ℂ) (hfirst : ∀ n < m, n ≤ N → e n = a+b*(n:ℂ)) :
    ∀ n ≤ N, e n = a+b*(n:ℂ) := by
  apply affine_extension m N hm e a b hfirst
  intro n hn
  have h := iterBracket_on_tower Q H w e hq he m n
  rw [hnil, LinearMap.zero_apply] at h
  exact (smul_eq_zero.mp h.symm).resolve_right (hnz (n+m) hn)

end

#print axioms square_zero_gives_bracket_cube_zero
#print axioms nilpotent_commutator_forces_affine
end AKLTSingleLiftAux
end

-- EnergySpacing.lean
section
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
end

-- OfficialExtraEnergy.lean
section
/-! PC-3072, §5. Draft against the registered Config/Operator/embedBlock
interface visible in BlockTensor.lean. All amplitudes below are explicit
functions on official configurations. No row-ratio premise is used.
The restricted Challenge and newest collaborator bridge were unavailable;
this module was initially uncompiled; see the recorded third build. -/
namespace PC3072OfficialExtra
open PC003072 PC3072BlockTensor PC3072Energy
open PC3072WordReduction (Letter)
open PC3072WordReduction.Letter
open PC3072IntegerMPS (wordProduct)
open scoped BigOperators
noncomputable section

-- p,z are the official +1 and 0 spin constructors, respectively. Keeping
-- them explicit avoids guessing their constructor names in the restricted file.
def lab (p z x : Spin) : Letter := if x=p then plus else if x=z then zero else minus
def d (p z x : Spin) : ℕ := if x=p then 0 else if x=z then 1 else 2

def grade {n : ℕ} (p z : Spin) (s : Config n) : ℕ := ∑ i, d p z (s i)
def pos {n : ℕ} (i : Fin n) : ℕ := i.val+1

def cfg {n : ℕ} (p z : Spin) (S : Finset (Fin n)) : Config n :=
  fun i => if i∈S then z else p

def allPlus {n : ℕ} (p : Spin) : Config n := fun _ => p

theorem grade_cfg {n : ℕ} (p z : Spin) (hpz : p≠z) (S : Finset (Fin n)) :
    grade p z (cfg p z S)=S.card := by
  classical
  have h (i : Fin n) : d p z (cfg p z S i)=if i∈S then 1 else 0 := by
    by_cases hi : i∈S <;> simp [cfg,d,hi,hpz,Ne.symm hpz]
  simp [grade,h,Finset.sum_ite]

theorem grade_zero {n : ℕ} (p z : Spin) (a : Config n) (h : grade p z a=0) :
    a=allPlus p := by
  funext i
  have hi : d p z (a i) ≤ grade p z a := by
    exact Finset.single_le_sum (f := fun j : Fin n => d p z (a j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  change a i=p
  by_contra hn
  by_cases hz : a i=z <;> simp [d,hn,hz,h] at hi <;> simp_all

theorem grade_one {n : ℕ} (p z : Spin) (hpz : p≠z) (a : Config n)
    (h : grade p z a=1) : ∃ k : Fin n, a=cfg p z {k} := by
  classical
  have hex : ∃ k : Fin n, a k≠p := by
    by_contra hh
    push_neg at hh
    simp [grade,d,hh] at h
  obtain ⟨k,hk⟩ := hex
  have hkle : d p z (a k) ≤ grade p z a := by
    exact Finset.single_le_sum (f := fun j : Fin n => d p z (a j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  have hkz : a k=z := by
    by_contra hz
    simp [d,hk,hz,h] at hkle
  have hdk : d p z (a k)=1 := by simp [d,hk,hkz,Ne.symm hpz]
  refine ⟨k,?_⟩
  funext i
  by_cases hi : i=k
  · subst i; simp [cfg,hkz]
  · have hsub : ({i,k} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun (j : Fin n) _ _ => Nat.zero_le (d p z (a j)))
    change (∑ j ∈ ({i,k} : Finset (Fin n)),d p z (a j)) ≤ grade p z a at hle
    rw [Finset.sum_insert (by simpa using hi),Finset.sum_singleton,hdk,h] at hle
    have hip : a i=p := by
      by_contra hn
      by_cases hz : a i=z <;> simp [d,hn,hz,Ne.symm hpz] at hle <;> omega
    simp [cfg,hi,hip]

-- A recursive finite slice, so all ordering facts are proved by induction,
-- without assuming a sorted defect-list correspondence.
def slice {α : Type*} (f : ℕ→α) (a : ℕ) : ℕ→List α
  | 0 => []
  | m+1 => f a :: slice f (a+1) m

theorem slice_length {α : Type*} (f : ℕ→α) (a m : ℕ) : (slice f a m).length=m := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih => simp [slice,ih]

theorem slice_append {α : Type*} (f : ℕ→α) (a m k : ℕ) :
    slice f a (m+k)=slice f a m++slice f (a+m) k := by
  induction m generalizing a with
  | zero => simp [slice]
  | succ m ih =>
    rw [show m+1+k=(m+k)+1 by omega,slice,slice,ih]
    simp [show a+1+m=a+(m+1) by omega]

theorem slice_congr {α : Type*} (f g : ℕ→α) (a m : ℕ)
    (h : ∀ i : ℕ, a ≤ i → i < a+m → f i=g i) : slice f a m=slice g a m := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih =>
    simp only [slice,List.cons.injEq]
    exact ⟨h a (by omega) (by omega),ih (a+1) (fun i hi hj => h i (by omega) (by omega))⟩

def scan (f : ℕ→Bool) (a m : ℕ) : List ℕ :=
  PC3072Transfer.positions a (slice f a m)

theorem positions_append (u v : List Bool) (a : ℕ) :
    PC3072Transfer.positions a (u++v)=
      PC3072Transfer.positions a u++PC3072Transfer.positions (a+u.length) v := by
  induction u generalizing a with
  | nil => simp [PC3072Transfer.positions]
  | cons b u ih =>
    cases b <;> simp [PC3072Transfer.positions,ih,show a+1+u.length=a+(u.length+1) by omega]

theorem scan_append (f : ℕ→Bool) (a m k : ℕ) :
    scan f a (m+k)=scan f a m++scan f (a+m) k := by
  simp [scan,slice_append,positions_append,slice_length]

theorem scan_none (f : ℕ→Bool) (a m : ℕ)
    (h : ∀ i : ℕ, a ≤ i → i < a+m → f i=false) : scan f a m=[] := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih =>
    have ha := h a (by omega) (by omega)
    have ht := ih (a+1) (fun i hi hj => h i (by omega) (by omega))
    simpa [scan,slice,PC3072Transfer.positions,ha] using ht

theorem scan_one (f : ℕ→Bool) (a m j : ℕ) (hj : a<j ∧ j≤a+m)
    (hf : ∀ i : ℕ, a ≤ i → i < a+m → (f i=true ↔ i+1=j)) : scan f a m=[j] := by
  let l := j-1-a
  have hl : a+l=j-1 := by dsimp [l]; omega
  have hlen : m=l+1+(a+m-j) := by dsimp [l]; omega
  have hpre : scan f a l=[] := scan_none f a l (fun i hi hlt => by
    have hh := hf i hi (by omega)
    cases hb : f i
    · rfl
    · have he := hh.mp hb; omega)
  have hmid : f (a+l)=true := (hf _ (by omega) (by omega)).2 (by omega)
  have hsuf : scan f j (a+m-j)=[] := scan_none f j _ (fun i hi hlt => by
    have hh := hf i (by omega) (by omega)
    cases hb : f i
    · rfl
    · have he := hh.mp hb; omega)
  have hm : scan f (a+l) 1=[j] := by
    simp [scan,slice,PC3072Transfer.positions,hmid,show a+l+1=j by omega]
  rw [hlen,scan_append,scan_append,hpre,hm,show a+(l+1)=j by omega,hsuf] <;> rfl

theorem scan_exact (f : ℕ→Bool) (a m : ℕ) (xs : List ℕ)
    (hs : xs.Pairwise (· < ·)) (hb : ∀ j∈xs,a<j ∧ j≤a+m)
    (hf : ∀ i : ℕ, a ≤ i → i < a+m → (f i=true ↔ i+1∈xs)) : scan f a m=xs := by
  induction xs generalizing a m with
  | nil =>
    apply scan_none
    intro i hi hj
    have hh := hf i hi hj
    cases h : f i <;> simp_all
  | cons j xs ih =>
    have hj := hb j (by simp)
    have hp := (List.pairwise_cons.mp hs).1
    have ht := (List.pairwise_cons.mp hs).2
    have hlen : m=(j-a)+(a+m-j) := by omega
    have hfirst : scan f a (j-a)=[j] := by
      apply scan_one f a _ j (by omega)
      intro i hi hi'
      rw [hf i hi (by omega),List.mem_cons]
      constructor
      · rintro (he|hm)
        · exact he
        · have := hp _ hm; omega
      · exact Or.inl
    have hrest : scan f j (a+m-j)=xs := by
      apply ih j _ ht
      · intro x hx; have := hp x hx; have := hb x (by simp [hx]); omega
      · intro i hi hi'
        rw [hf i (by omega) (by omega),List.mem_cons]
        have hn : i+1≠j := by omega
        simp [hn]
    rw [hlen,scan_append,hfirst,show a+(j-a)=j by omega,hrest] <;> rfl

theorem count_scan (u : List Bool) (a : ℕ) :
    plusCount u+(PC3072Transfer.positions a u).length=u.length := by
  induction u generalizing a with
  | nil => rfl
  | cons b u ih => cases b <;> simp [plusCount,PC3072Transfer.positions,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> omega

def readSpin {n : ℕ} (p : Spin) (s : Config n) (i : ℕ) : Spin :=
  if h : i<n then s ⟨i,h⟩ else p

def bits {n : ℕ} (p z : Spin) (s : Config n) : ℕ→Bool := fun i => decide (readSpin p s i=z)
def word {n : ℕ} (p z : Spin) (s : Config n) : List Letter :=
  slice (fun i => lab p z (readSpin p s i)) 0 n

def rawAmp {n : ℕ} (p z : Spin) (s : Config n) : ℤ := Matrix.trace (wordProduct true (word p z s))

def tower {n : ℕ} (p z : Spin) (k : ℕ) : Config n→ℂ := fun s =>
  if grade p z s=k then (rawAmp p z s : ℂ) else 0

def wave {n : ℕ} (p z : Spin) (phase : ℕ) : Config n→ℂ := fun s =>
  if grade p z s=1 then ∑ i : Fin n, if s i=z then (cosine phase (pos i):ℂ) else 0 else 0

def full {n : ℕ} (p : Spin) : Config n→ℂ := fun s => if s=allPlus p then 1 else 0

theorem bits_cfg {n : ℕ} (p z : Spin) (hpz : p≠z) (S : Finset (Fin n)) (i : ℕ) (hi : i<n) :
    bits p z (cfg p z S) i=true ↔ (⟨i,hi⟩ : Fin n)∈S := by
  by_cases h : (⟨i,hi⟩ : Fin n)∈S <;> simp [bits,readSpin,cfg,hi,h,hpz]

theorem raw_cfg {n : ℕ} (p z : Spin) (hpz : p≠z) (S : Finset (Fin n)) :
    rawAmp p z (cfg p z S)=Matrix.trace (rawTransfer 0 (slice (bits p z (cfg p z S)) 0 n)) := by
  have h (a m : ℕ) (hbound : a+m≤n) :
      slice (fun i => lab p z (readSpin p (cfg p z S) i)) a m =
        (slice (bits p z (cfg p z S)) a m).map (fun b => if b then zero else plus) := by
    induction m generalizing a with
    | zero => rfl
    | succ m ih =>
      have ha : a<n := by omega
      simp only [slice,List.map_cons,ih (a+1) (by omega),List.cons.injEq,and_true]
      by_cases hh : (⟨a,ha⟩ : Fin n)∈S <;>
        simp [readSpin,ha,cfg,hh,lab,bits,hpz,Ne.symm hpz]
  rw [raw_word]
  change Matrix.trace (wordProduct true (slice (fun i => lab p z (readSpin p (cfg p z S) i)) 0 n)) =
    Matrix.trace (wordProduct true ((slice (bits p z (cfg p z S)) 0 n).map (fun b => if b then zero else plus)))
  rw [h 0 n (by omega)]

theorem wave_cfg {n : ℕ} (p z : Spin) (hpz : p≠z) (phase : ℕ) (i : Fin n) :
    wave p z phase (cfg p z {i})=(cosine phase (pos i):ℂ) := by
  classical
  simp only [wave,grade_cfg p z hpz,Finset.card_singleton,if_true]
  rw [Finset.sum_eq_single i]
  · simp [cfg]
  · intro j hj hji; simp [cfg,hji,hpz]
  · simp

theorem wave_at {n : ℕ} (p z : Spin) (hpz : p≠z) (j : Fin n) :
    wave p z (pos j%2) (cfg p z {j})≠0 := by
  rw [wave_cfg p z hpz]; exact_mod_cast wave_nonzero (pos j)

theorem wave_ratio_cfg {n : ℕ} (p z : Spin) (hpz : p≠z) (j k : Fin n) :
    wave p z (pos j%2) (cfg p z {k}) =
      (cosine (pos j) (pos k):ℂ)*wave p z (pos j%2) (cfg p z {j}) := by
  rw [wave_cfg p z hpz,wave_cfg p z hpz]
  exact_mod_cast wave_ratio (pos j) (pos k)

-- The actual registered cyclic embedding, not a translation invariant model.
def sees {n r : ℕ} (t : Fin n) (j : Fin n) : Prop :=
  j ∈ Set.range (blockSite (k := r) t)

def merge {n r : ℕ} (t : Fin n) (hr : r≤n) (a : Config n) (b : Config r) : Config n :=
  (coord t hr).symm (b,(coord t hr a).2)

def cut {n r : ℕ} (t : Fin n) (a : Config n) : Config r := fun u => a (blockSite t u)

theorem merge_inside {n r : ℕ} (t : Fin n) (hr : r≤n) (a : Config n) (b : Config r) (u : Fin r) :
    merge t hr a b (blockSite t u)=b u := by
  have h := congrArg Prod.fst ((coord t hr).apply_symm_apply (b,(coord t hr a).2))
  exact congrFun h u

theorem merge_outside {n r : ℕ} (t : Fin n) (hr : r≤n) (a : Config n) (b : Config r)
    (i : Fin n) (hi : ¬sees (r:=r) t i) : merge t hr a b i=a i := by
  have h := congrArg Prod.snd ((coord t hr).apply_symm_apply (b,(coord t hr a).2))
  exact congrFun h ⟨i,hi⟩

theorem merge_self {n r : ℕ} (t : Fin n) (hr : r≤n) (a : Config n) :
    merge t hr a (cut (r:=r) t a)=a := (coord t hr).symm_apply_apply a

theorem grade_balance {n r : ℕ} (p z : Spin) (t : Fin n) (hr : r≤n)
    (a b : Config n) (v : Config r) (hc : cut (r:=r) t a=cut t b) :
    grade p z (merge t hr a v)+grade p z b=
    grade p z (merge t hr b v)+grade p z a := by
  classical
  unfold grade
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : sees (r:=r) t i
  · obtain ⟨u,rfl⟩ := h
    rw [merge_inside,merge_inside,show a (blockSite t u)=b (blockSite t u) from congrFun hc u]
  · rw [merge_outside t hr a v i h,merge_outside t hr b v i h]; omega

/-- Full official matrix row equals a finite sum over the block fiber. -/
theorem embed_row {n r : ℕ} (t : Fin n) (hr : r≤n) (M : Operator r)
    (v : Config n→ℂ) (a : Config n) :
    (embedBlock t M).mulVec v a = ∑ b : Config r, M (cut t a) b*v (merge t hr a b) := by
  classical
  let e := coord t hr
  have h := PC3072OfficialBridge.embedBlock_mulVec_fiber t hr M v (e a).2 (e a).1
  change (embedBlock t M).mulVec v (e.symm ((e a).1,(e a).2)) =
    ∑ b : Config r, M (cut t a) b * v (merge t hr a b) at h
  rw [show e.symm ((e a).1,(e a).2) = a from e.symm_apply_apply a] at h
  exact h

-- Interior defects cannot meet the wrapped portion of an interval.
def Interior (n r : ℕ) (j : Fin n) : Prop := r<pos j ∧ pos j+r≤n

def Isolated {n : ℕ} (r : ℕ) (S : Finset (Fin n)) : Prop :=
  (∀ j∈S,Interior n r j) ∧
  (∀ j∈S,∀ k∈S,j≠k → pos j+r<pos k ∨ pos k+r<pos j)

theorem sees_interval {n r : ℕ} (t : Fin n) (j : Fin n)
    (h : sees (r:=r) t j) (hi : Interior n r j) :
    t.val+r≤n ∧ t.val≤j.val ∧ j.val<t.val+r := by
  obtain ⟨u,hu⟩ := h
  have hv : (t.val+u.val)%n=j.val := congrArg Fin.val hu
  have ht := t.isLt
  have hU := u.isLt
  have hj := j.isLt
  unfold Interior pos at hi
  by_cases hh : t.val+u.val<n
  · rw [Nat.mod_eq_of_lt hh] at hv
    omega
  · have hlt : t.val+u.val-n<n := by omega
    rw [Nat.mod_eq_sub_mod (by omega : n≤t.val+u.val),Nat.mod_eq_of_lt hlt] at hv
    omega

theorem sees_iff_interval {n r : ℕ} (t : Fin n) (j : Fin n) (ht : t.val+r≤n) :
    sees (r:=r) t j ↔ t.val≤j.val ∧ j.val<t.val+r := by
  constructor
  · rintro ⟨u,hu⟩
    have h := congrArg Fin.val hu
    change (t.val+u.val)%n=j.val at h
    rw [Nat.mod_eq_of_lt (by have := u.isLt; omega)] at h
    have := u.isLt; omega
  · intro h
    refine ⟨⟨j.val-t.val,by omega⟩,?_⟩
    apply Fin.ext
    change (t.val+(j.val-t.val))%n=j.val
    rw [show t.val+(j.val-t.val)=j.val by omega,Nat.mod_eq_of_lt j.isLt]

theorem unique_seen {n r : ℕ} (S : Finset (Fin n)) (hS : Isolated r S)
    (t j k : Fin n) (hj : j∈S) (hk : k∈S) (hj' : sees (r:=r) t j) (hk' : sees (r:=r) t k) : j=k := by
  by_contra hn
  have h₁ := sees_interval t j hj' (hS.1 j hj)
  have h₂ := sees_interval t k hk' (hS.1 k hk)
  have h₃ := hS.2 j hj k hk hn
  unfold pos at h₃
  omega

def move {n : ℕ} (S : Finset (Fin n)) (j k : Fin n) : Finset (Fin n) := insert k (S.erase j)

theorem scan_congr {f g : ℕ→Bool} (a m : ℕ)
    (h : ∀ i : ℕ, a ≤ i → i < a+m → f i=g i) : scan f a m=scan g a m := by
  unfold scan; rw [slice_congr f g a m h]

theorem scan_move {n r : ℕ} (p z : Spin) (hpz : p≠z) (S : Finset (Fin n))
    (hS : Isolated r S) (t j k : Fin n) (hj : j∈S)
    (hsee : sees (r:=r) t j) (hk : sees (r:=r) t k) :
    ∃ l q : List ℕ,
      scan (bits p z (cfg p z S)) 0 n=l++pos j::q ∧
      scan (bits p z (cfg p z (move S j k))) 0 n=l++pos k::q := by
  classical
  have hi := sees_interval t j hsee (hS.1 j hj)
  have hkI := (sees_iff_interval (r:=r) t k hi.1).mp hk
  let f := bits p z (cfg p z S)
  let g := bits p z (cfg p z (move S j k))
  let m := n-(t.val+r)
  have hlen : n=t.val+r+m := by dsimp [m]; omega
  have out (i : ℕ) (hin : i<n) (hout : i < t.val ∨ t.val+r ≤ i) : f i=g i := by
    have hnot : ¬sees (r:=r) t (⟨i,hin⟩ : Fin n) := by
      intro hsee'
      have h := (sees_iff_interval (r:=r) t (⟨i,hin⟩ : Fin n) hi.1).mp hsee'
      change t.val ≤ i ∧ i < t.val+r at h
      omega
    have hnj : (⟨i,hin⟩ : Fin n)≠j := fun h => hnot (h.symm ▸ hsee)
    have hnk : (⟨i,hin⟩ : Fin n)≠k := fun h => hnot (h.symm ▸ hk)
    have hh : (f i=true ↔ g i=true) := by
      change (bits p z (cfg p z S) i=true ↔ bits p z (cfg p z (move S j k)) i=true)
      rw [bits_cfg p z hpz S i hin,bits_cfg p z hpz _ i hin]
      simp [move,hnj,hnk]
    cases hf : f i <;> cases hg : g i <;> simp_all
  have pre : scan f 0 t.val=scan g 0 t.val :=
    scan_congr _ _ (fun i _ h => out i (by omega) (by omega))
  have suf : scan f (t.val+r) m=scan g (t.val+r) m :=
    scan_congr _ _ (fun i hh h => out i (by omega) (by omega))
  have mid₁ : scan f t.val r=[pos j] := by
    apply scan_one f _ _ _ (by unfold pos; omega)
    intro i hlow hhigh
    have hin : i<n := by omega
    let x : Fin n := ⟨i,hin⟩
    have hxs : sees (r:=r) t x := (sees_iff_interval t x hi.1).2 ⟨hlow,hhigh⟩
    change bits p z (cfg p z S) i=true ↔ i+1=pos j
    rw [bits_cfg p z hpz S i hin]
    constructor
    · intro hx
      have he := unique_seen S hS t x j hx hj hxs hsee
      exact congrArg pos he
    · intro he
      have h : x=j := Fin.ext (by change i = j.val; unfold pos at he; omega)
      change x ∈ S
      rwa [h]
  have mid₂ : scan g t.val r=[pos k] := by
    apply scan_one g _ _ _ (by unfold pos; omega)
    intro i hlow hhigh
    have hin : i<n := by omega
    let x : Fin n := ⟨i,hin⟩
    have hxs : sees (r:=r) t x := (sees_iff_interval t x hi.1).2 ⟨hlow,hhigh⟩
    change bits p z (cfg p z (move S j k)) i=true ↔ i+1=pos k
    rw [bits_cfg p z hpz _ i hin]
    have hn : x∉S.erase j := by
      intro hh
      exact (Finset.mem_erase.mp hh).1 (unique_seen S hS t x j (Finset.mem_erase.mp hh).2 hj hxs hsee)
    change x∈insert k (S.erase j) ↔ i+1=pos k
    simp only [Finset.mem_insert,hn,or_false]
    exact ⟨fun h => congrArg pos h,fun h => Fin.ext (by change i = k.val; unfold pos at h; omega)⟩
  have splitScan (b : ℕ→Bool) : scan b 0 n=
      scan b 0 t.val++scan b t.val r++scan b (t.val+r) m := by
    calc
      _ = scan b 0 (t.val+r+m) := congrArg (scan b 0) hlen
      _ = _ := by rw [scan_append b 0 (t.val+r) m,scan_append b 0 t.val r]; simp
  refine ⟨scan f 0 t.val,scan f (t.val+r) m,?_,?_⟩
  · change scan f 0 n=_
    rw [splitScan f,mid₁] <;> simp
  · change scan g 0 n=_
    rw [splitScan g,mid₂,← pre,← suf] <;> simp

/-- The two physical integer-MPS amplitudes, computed from explicit tensors.
    No amplitude or transfer ratio is a hypothesis. -/
theorem raw_move {n r : ℕ} (p z : Spin) (hpz : p≠z) (S : Finset (Fin n))
    (hS : Isolated r S) (t j k : Fin n) (hj : j∈S)
    (hsee : sees (r:=r) t j) (hk : sees (r:=r) t k)
    (heven : n%2=0) (hcount : (scan (bits p z (cfg p z S)) 0 n).length%2=0)
    (hn : rawAmp p z (cfg p z S)≠0) :
    rawAmp p z (cfg p z (move S j k))=cosine (pos j) (pos k)*rawAmp p z (cfg p z S) := by
  obtain ⟨l,q,h₁,h₂⟩ := scan_move p z hpz S hS t j k hj hsee hk
  let u := slice (bits p z (cfg p z S)) 0 n
  let v := slice (bits p z (cfg p z (move S j k))) 0 n
  have hu : u.length=n := slice_length _ _ _
  have hv : v.length=n := slice_length _ _ _
  have hc₁ := count_scan u 0
  have hc₂ := count_scan v 0
  change PC3072Transfer.positions 0 u=l++pos j::q at h₁
  change PC3072Transfer.positions 0 v=l++pos k::q at h₂
  change (PC3072Transfer.positions 0 u).length%2=0 at hcount
  have he : plusCount u%2=0 := by omega
  have hp : plusCount v=plusCount u := by
    rw [h₁] at hc₁; rw [h₂] at hc₂
    simp only [List.length_append,List.length_cons] at hc₁ hc₂
    omega
  rw [raw_cfg p z hpz] at hn
  rw [raw_cfg p z hpz,raw_cfg p z hpz]
  exact raw_defect_replacement u v l q (pos j) (pos k) (by omega) (by omega) he hp h₁ h₂ hn

/-- Nonvanishing from an explicitly enumerated, sorted defect list. -/
theorem raw_nonzero {n : ℕ} (p z : Spin) (hpz : p≠z) (S : Finset (Fin n)) (xs : List ℕ)
    (hscan : scan (bits p z (cfg p z S)) 0 n=xs) (heven : n%2=0)
    (hlen : xs.length%2=0) (htr : defectTrace xs (decide (n%4=2))≠0) :
    rawAmp p z (cfg p z S)≠0 := by
  let u := slice (bits p z (cfg p z S)) 0 n
  have hu : u.length=n := slice_length _ _ _
  have hc := count_scan u 0
  change PC3072Transfer.positions 0 u=xs at hscan
  rw [hscan] at hc
  have hplus : plusCount u%2=0 := by omega
  rw [raw_cfg p z hpz]
  change Matrix.trace (rawTransfer 0 u)≠0
  rw [raw_trace_even 0 u hplus,transfer_trace u (by omega),hscan,hu]
  exact mul_ne_zero (pow_ne_zero _ (by decide)) htr

-- Compare actual local fibers rather than postulate a normalized row.
theorem cut_none {n r : ℕ} (p z : Spin) (S : Finset (Fin n)) (t : Fin n)
    (hnone : ∀ j∈S,¬sees (r:=r) t j) : cut (r:=r) t (cfg p z S)=cut t (allPlus p) := by
  funext u
  have h : blockSite t u∉S := fun hs => hnone _ hs ⟨u,rfl⟩
  simp [cut,cfg,allPlus,h]

theorem cut_single {n r : ℕ} (p z : Spin) (S : Finset (Fin n)) (hS : Isolated r S)
    (t j : Fin n) (hj : j∈S) (hsee : sees (r:=r) t j) :
    cut (r:=r) t (cfg p z S)=cut t (cfg p z {j}) := by
  funext u
  have h : blockSite t u∈S ↔ blockSite t u=j := by
    exact ⟨fun hx => unique_seen S hS t _ j hx hj ⟨u,rfl⟩ hsee,fun hx => hx.symm ▸ hj⟩
  simp [cut,cfg,h]

theorem merge_move {n r : ℕ} (p z : Spin) (hpz : p≠z) (S : Finset (Fin n))
    (hS : Isolated r S) (t : Fin n) (hr : r≤n) (j k : Fin n) (hj : j∈S)
    (hsee : sees (r:=r) t j) (v : Config r)
    (hv : merge t hr (cfg p z {j}) v=cfg p z {k}) :
    sees (r:=r) t k ∧ merge t hr (cfg p z S) v=cfg p z (move S j k) := by
  classical
  have hk : sees (r:=r) t k := by
    by_contra hn
    have hne : k≠j := fun h => hn (h.symm ▸ hsee)
    have hh := merge_outside t hr (cfg p z {j}) v k hn
    rw [hv] at hh
    simp [cfg,hne,Ne.symm hpz] at hh
  refine ⟨hk,?_⟩
  funext i
  by_cases hi : sees (r:=r) t i
  · obtain ⟨u,rfl⟩ := hi
    have h := congrFun hv (blockSite t u)
    rw [merge_inside] at h
    rw [merge_inside,h]
    have hn : blockSite t u∉S.erase j := by
      intro hh
      exact (Finset.mem_erase.mp hh).1 (unique_seen S hS t _ j (Finset.mem_erase.mp hh).2 hj ⟨u,rfl⟩ hsee)
    simp [cfg,move,hn]
  · have hneJ : i≠j := fun h => hi (h.symm ▸ hsee)
    have hneK : i≠k := fun h => hi (h.symm ▸ hk)
    rw [merge_outside t hr (cfg p z S) v i hi]
    simp [cfg,move,hneJ,hneK]

noncomputable def normRow {n r : ℕ} (t : Fin n) (M : Operator r)
    (v : Config n→ℂ) (s : Config n) : ℂ := (embedBlock t M).mulVec v s / v s

/-- A term seeing no zero has just its all-plus diagonal entry. This works
for any fixed-grade vector, even if the summand does not conserve charge. -/
theorem row_none {n r : ℕ} (p z : Spin) (hpz : p≠z) (S : Finset (Fin n))
    (t : Fin n) (hr : r≤n) (M : Operator r) (v : Config n→ℂ)
    (hweight : ∀ b,grade p z b≠S.card → v b=0)
    (hn : v (cfg p z S)≠0) (hno : ∀ j∈S,¬sees (r:=r) t j) :
    normRow t M v (cfg p z S)=M (allPlus p) (allPlus p) := by
  classical
  let a := cfg p z S
  have hc := cut_none p z S t hno
  have hgrade : grade p z (allPlus (n:=n) p)=0 := by simp [grade,allPlus,d]
  unfold normRow
  rw [embed_row t hr]
  have hz (b : Config r) (hne : b≠cut t a) : v (merge t hr a b)=0 := by
    apply hweight
    intro hg
    have hbal := grade_balance p z t hr a (allPlus p) b hc
    have ha : grade p z a=S.card := grade_cfg p z hpz S
    have he : grade p z (merge t hr (allPlus p) b)=0 := by omega
    have hfull := grade_zero p z _ he
    apply hne
    funext u
    have hh := congrFun hfull (blockSite t u)
    rw [merge_inside] at hh
    exact hh.trans (congrFun hc u).symm
  rw [Finset.sum_eq_single (cut t a)]
  · rw [merge_self,hc]
    change M (allPlus p) (allPlus p)*v a/v a=M (allPlus p) (allPlus p)
    have ha : v a ≠ 0 := hn
    rw [mul_div_assoc, div_self ha, mul_one]
  · intro b hb hne; rw [hz b hne,mul_zero]
  · simp

/-- A term seeing exactly one isolated zero has the same normalized row
as the explicit period-four parity wave at that site. -/
theorem row_one {n r : ℕ} (p z : Spin) (hpz : p≠z) (S : Finset (Fin n))
    (hS : Isolated r S) (t : Fin n) (hr : r≤n) (M : Operator r) (j : Fin n)
    (hj : j∈S) (hsee : sees (r:=r) t j) (heven : n%2=0)
    (hcount : (scan (bits p z (cfg p z S)) 0 n).length%2=0)
    (hn : rawAmp p z (cfg p z S)≠0) :
    normRow t M (tower p z S.card) (cfg p z S)=
      normRow t M (wave p z (pos j%2)) (cfg p z {j}) := by
  classical
  let a := cfg p z S
  let b := cfg p z {j}
  let v := tower (n:=n) p z S.card
  let w := wave (n:=n) p z (pos j%2)
  have hc := cut_single p z S hS t j hj hsee
  have ha : grade p z a=S.card := grade_cfg p z hpz S
  have hb : grade p z b=1 := by simp [b,grade_cfg p z hpz]
  have hv : v a=(rawAmp p z a:ℂ) := by simp [v,tower,ha]
  have hvn : v a≠0 := by rw [hv]; exact_mod_cast hn
  have hwn : w b≠0 := wave_at p z hpz j
  change normRow t M v a=normRow t M w b
  unfold normRow
  rw [embed_row t hr,embed_row t hr,hc,Finset.sum_div,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro q hq
  have hbal := grade_balance p z t hr a b q hc
  by_cases he : grade p z (merge t hr a q)=S.card
  · have he' : grade p z (merge t hr b q)=1 := by omega
    obtain ⟨k,hk⟩ := grade_one p z hpz _ he'
    obtain ⟨hseeK,hmove⟩ := merge_move p z hpz S hS t hr j k hj hsee q hk
    have hraw := raw_move p z hpz S hS t j k hj hsee hseeK heven hcount hn
    have hrawC : (rawAmp p z (cfg p z (move S j k)):ℂ)=
        (cosine (pos j) (pos k):ℂ)*(rawAmp p z a:ℂ) := by exact_mod_cast hraw
    have h1 : v (merge t hr a q)=(cosine (pos j) (pos k):ℂ)*v a := by
      simp only [v,tower,he,ha,if_true]
      rw [hmove,hrawC]
    have h2 : w (merge t hr b q)=(cosine (pos j) (pos k):ℂ)*w b := by
      rw [hk]; exact wave_ratio_cfg p z hpz j k
    rw [h1,h2]
    field_simp [hvn,hwn] <;> ring
  · have he' : grade p z (merge t hr b q)≠1 := by omega
    simp [v,w,tower,wave,he,he']

section Energy

def fRow {r : ℕ} (p : Spin) (M : Operator r) : ℂ := M (allPlus p) (allPlus p)
def zRow {n r : ℕ} (p z : Spin) (t j : Fin n) (M : Operator r) : ℂ :=
  normRow t M (wave p z (pos j%2)) (cfg p z {j})

def eps {n r : ℕ} (p z : Spin) (h : Fin n→Operator r) (j : Fin n) : ℂ := by
  classical
  exact ∑ t : Fin n, if sees (r:=r) t j then zRow p z t j (h t)-fRow p (h t) else 0

theorem eigen_row_sum {n r : ℕ} (H : Operator n) (h : Fin n→Operator r)
    (hH : H=∑ t : Fin n,embedBlock t (h t)) (v : Config n→ℂ) (s : Config n)
    (E : ℂ) (he : H.mulVec v=E • v) (hn : v s≠0) :
    (∑ t : Fin n,normRow t (h t) v s)=E := by
  classical
  have hrow : (∑ t : Fin n,(embedBlock t (h t)).mulVec v s)=H.mulVec v s := by
    rw [hH]
    simp only [Matrix.mulVec,dotProduct,Matrix.sum_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
  unfold normRow
  rw [← Finset.sum_div,hrow,he]
  change E*v s/v s=E
  field_simp [hn]

theorem full_energy {n r : ℕ} (p z : Spin) (hpz : p≠z) (hr : r≤n)
    (H : Operator n) (h : Fin n→Operator r) (hH : H=∑ t : Fin n,embedBlock t (h t))
    (F : ℂ) (he : H.mulVec (full p)=F • full p) :
    F=∑ t : Fin n,fRow p (h t) := by
  classical
  let S : Finset (Fin n) := ∅
  have hs : cfg p z S=allPlus p := by funext i; simp [cfg,S,allPlus]
  have hn : full (n:=n) p (cfg p z S)≠0 := by simp [full,hs]
  have hw (b : Config n) (hb : grade p z b≠S.card) : full p b=0 := by
    have hne : b≠allPlus p := by
      intro hh; subst b; simp [grade,d,allPlus,S] at hb
    simp [full,hne]
  rw [← eigen_row_sum H h hH (full p) (cfg p z S) F he hn]
  apply Finset.sum_congr rfl
  intro t ht
  exact row_none p z hpz S t hr (h t) (full p) hw hn (by simp [S])

theorem wave_energy {n r : ℕ} (p z : Spin) (hpz : p≠z) (hr : r≤n)
    (H : Operator n) (h : Fin n→Operator r) (hH : H=∑ t : Fin n,embedBlock t (h t))
    (j : Fin n) (E : ℂ) (he : H.mulVec (wave p z (pos j%2))=E • wave p z (pos j%2)) :
    E=(∑ t : Fin n,fRow p (h t))+eps p z h j := by
  classical
  let v := wave (n:=n) p z (pos j%2)
  let S : Finset (Fin n) := {j}
  have hn : v (cfg p z S)≠0 := wave_at p z hpz j
  have hw (b : Config n) (hb : grade p z b≠S.card) : v b=0 := by
    have hb' : grade p z b≠1 := by simpa [S] using hb
    simp [v,wave,hb']
  rw [← eigen_row_sum H h hH v (cfg p z S) E he hn,eps,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  by_cases hsee : sees (r:=r) t j
  · simp only [hsee,if_true,zRow]; change normRow t (h t) v (cfg p z S)=_
    ring
  · rw [if_neg hsee,add_zero]
    exact row_none p z hpz S t hr (h t) v hw hn (by simpa [S] using hsee)

/-- Finite sum of actual embedded matrix rows. The one-defect row equality
is derived above from explicit states and the transfer matrices. -/
theorem isolated_energy {n r : ℕ} (p z : Spin) (hpz : p≠z) (hr : r≤n)
    (H : Operator n) (h : Fin n→Operator r) (hH : H=∑ t : Fin n,embedBlock t (h t))
    (S : Finset (Fin n)) (hS : Isolated r S) (heven : n%2=0)
    (hcount : (scan (bits p z (cfg p z S)) 0 n).length%2=0)
    (hn : rawAmp p z (cfg p z S)≠0) (E : ℂ)
    (he : H.mulVec (tower p z S.card)=E • tower p z S.card) :
    E=(∑ t : Fin n,fRow p (h t))+∑ j∈S,eps p z h j := by
  classical
  let v := tower (n:=n) p z S.card
  have hbase : v (cfg p z S)≠0 := by
    simp only [v,tower,grade_cfg p z hpz,if_true]
    exact_mod_cast hn
  have hweight (b : Config n) (hb : grade p z b≠S.card) : v b=0 := by simp [v,tower,hb]
  have hrow (t : Fin n) : normRow t (h t) v (cfg p z S)=
      fRow p (h t)+∑ j∈S,if sees (r:=r) t j then zRow p z t j (h t)-fRow p (h t) else 0 := by
    by_cases hx : ∃ j∈S,sees (r:=r) t j
    · obtain ⟨j,hj,hsee⟩ := hx
      have hsum : (∑ k∈S,if sees (r:=r) t k then zRow p z t k (h t)-fRow p (h t) else 0)=
          zRow p z t j (h t)-fRow p (h t) := by
        rw [Finset.sum_eq_single j]
        · simp [hsee]
        · intro k hk hne
          have hnsee : ¬sees (r:=r) t k := fun hs => hne (unique_seen S hS t k j hk hj hs hsee)
          simp [hnsee]
        · intro hnot; exact (hnot hj).elim
      rw [hsum,row_one p z hpz S hS t hr (h t) j hj hsee heven hcount hn]
      unfold zRow; ring
    · have hh (j : Fin n) (hj : j∈S) : ¬sees (r:=r) t j := fun hsee => hx ⟨j,hj,hsee⟩
      rw [row_none p z hpz S t hr (h t) v hweight hbase hh]
      have hz : (∑ j∈S,if sees (r:=r) t j then zRow p z t j (h t)-fRow p (h t) else 0)=0 := by
        apply Finset.sum_eq_zero; intro j hj; simp [hh j hj]
      rw [hz,add_zero]
      rfl
  calc
    E = ∑ t : Fin n,normRow t (h t) v (cfg p z S) := (eigen_row_sum H h hH v _ E he hbase).symm
    _ = ∑ t : Fin n,(fRow p (h t)+∑ j∈S,if sees (r:=r) t j then zRow p z t j (h t)-fRow p (h t) else 0) := Finset.sum_congr rfl (fun t _ => hrow t)
    _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_comm] <;> rfl

-- Convert finite ordered tests into the full-chain state coordinates.
theorem pos_inj {n : ℕ} {i j : Fin n} (h : pos i=pos j) : i=j := by
  apply Fin.ext; unfold pos at h; omega

theorem list_nodup {n : ℕ} (xs : List (Fin n)) (h : xs.Pairwise (fun i j => pos i<pos j)) : xs.Nodup := by
  induction xs with
  | nil => simp
  | cons j xs ih =>
    obtain ⟨ha,hb⟩ := List.pairwise_cons.mp h
    apply List.nodup_cons.mpr
    exact ⟨fun hm => (Nat.lt_irrefl _ (ha j hm)),ih hb⟩

theorem list_sep {n r : ℕ} (xs : List (Fin n))
    (h : xs.Pairwise (fun j k => pos j+r<pos k)) :
    ∀ j∈xs,∀ k∈xs,j≠k → pos j+r<pos k ∨ pos k+r<pos j := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha,hb⟩ := List.pairwise_cons.mp h
    intro j hj k hk hne
    rcases List.mem_cons.mp hj with ej|hj'
    · rcases List.mem_cons.mp hk with ek|hk'
      · exact (hne (ej.trans ek.symm)).elim
      · exact Or.inl (ej.symm ▸ ha k hk')
    · rcases List.mem_cons.mp hk with ek|hk'
      · exact Or.inr (ek.symm ▸ ha j hj')
      · exact ih hb j hj' k hk' hne

theorem scan_test {n : ℕ} (p z : Spin) (hpz : p≠z) (xs : List (Fin n))
    (hs : xs.Pairwise (fun j k => pos j<pos k)) :
    scan (bits p z (cfg p z xs.toFinset)) 0 n=xs.map pos := by
  apply scan_exact
  · simpa only [List.pairwise_map] using hs
  · intro j hj
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
    unfold pos; have := k.isLt; omega
  · intro i hi hn
    rw [bits_cfg p z hpz xs.toFinset i (by omega)]
    simp only [List.mem_toFinset,List.mem_map]
    constructor
    · intro h; exact ⟨⟨i,by omega⟩,h,rfl⟩
    · rintro ⟨k,hk,he⟩
      have e : k=(⟨i,by omega⟩ : Fin n) := pos_inj he
      simpa [e] using hk

theorem test_energy {n r : ℕ} (p z : Spin) (hpz : p≠z) (hr : r≤n)
    (H : Operator n) (h : Fin n→Operator r) (hH : H=∑ t : Fin n,embedBlock t (h t))
    (xs : List (Fin n)) (hsep : xs.Pairwise (fun j k => pos j+r<pos k))
    (hinterior : ∀ j∈xs,Interior n r j) (heven : n%2=0) (hk : xs.length%2=0)
    (htr : defectTrace (xs.map pos) (decide (n%4=2))≠0) (E : ℂ)
    (he : H.mulVec (tower p z xs.length)=E • tower p z xs.length) :
    E=(∑ t : Fin n,fRow p (h t))+∑ j∈xs.toFinset,eps p z h j := by
  classical
  have hs : xs.Pairwise (fun j k => pos j<pos k) := hsep.imp (by intro a b hab; omega)
  have hc : xs.toFinset.card=xs.length := List.toFinset_card_of_nodup (list_nodup xs hs)
  have hiso : Isolated r xs.toFinset := by
    constructor
    · intro j hj; exact hinterior j (List.mem_toFinset.mp hj)
    · intro j hj k hk hne
      exact list_sep xs hsep j (List.mem_toFinset.mp hj) k (List.mem_toFinset.mp hk) hne
  have hscan := scan_test p z hpz xs hs
  have hn := raw_nonzero p z hpz xs.toFinset (xs.map pos) hscan heven (by simpa using hk) htr
  apply isolated_energy p z hpz hr H h hH xs.toFinset hiso heven
  · rw [hscan,List.length_map]; exact hk
  · exact hn
  · rw [hc]; exact he

/-- The same sufficient size bound as PROOF.md §4; no change to the target. -/
def slotSite (n r : ℕ) (hr : 1≤r) (hL : 4*(2*r+1)*(r+4)≤n) (i : Fin 4) (b : Bool) : Fin n :=
  ⟨slot r i.val b-1,by have := slot_interior n r i.val b i.isLt hr hL; omega⟩

theorem pos_slot (n r : ℕ) (hr : 1≤r) (hL : 4*(2*r+1)*(r+4)≤n) (i : Fin 4) (b : Bool) :
    pos (slotSite n r hr hL i b)=slot r i.val b := by
  have := slot_interior n r i.val b i.isLt hr hL
  simp only [pos,slotSite]; omega

theorem slot_site_interior (n r : ℕ) (hr : 1≤r) (hL : 4*(2*r+1)*(r+4)≤n) (i : Fin 4) (b : Bool) :
    Interior n r (slotSite n r hr hL i b) := by
  unfold Interior; rw [pos_slot]
  have := slot_interior n r i.val b i.isLt hr hL; omega

theorem slot_site_sep (n r : ℕ) (hr : 1≤r) (hL : 4*(2*r+1)*(r+4)≤n) (i k : Fin 4) (a b : Bool) (hi : i<k) :
    pos (slotSite n r hr hL i a)+r<pos (slotSite n r hr hL k b) := by
  rw [pos_slot,pos_slot]
  exact slot_separated r i.val k.val a b hi

theorem slot_site_parity (n r : ℕ) (hr : 1≤r) (hL : 4*(2*r+1)*(r+4)≤n) (i : Fin 4) (b : Bool) :
    pos (slotSite n r hr hL i b)%2=if b then 1 else 0 := by
  rw [pos_slot]; exact slot_parity r i.val b

theorem pair_energy {n r : ℕ} (p z : Spin) (hpz : p≠z) (hr : 1≤r) (hrn : r≤n)
    (hL : 4*(2*r+1)*(r+4)≤n) (heven : n%2=0)
    (H : Operator n) (h : Fin n→Operator r) (hH : H=∑ t : Fin n,embedBlock t (h t))
    (i k : Fin 4) (a b : Bool) (hi : i<k)
    (hpar : xor a b=decide (n%4=2)) (E : ℂ)
    (he : H.mulVec (tower p z 2)=E • tower p z 2) :
    E=(∑ t : Fin n,fRow p (h t))+eps p z h (slotSite n r hr hL i a)+eps p z h (slotSite n r hr hL k b) := by
  classical
  let j := slotSite n r hr hL i a
  let l := slotSite n r hr hL k b
  have hs : pos j+r<pos l := slot_site_sep n r hr hL i k a b hi
  have hn : j≠l := by intro h; rw [h] at hs; omega
  have htr : defectTrace [pos j,pos l] (decide (n%4=2))≠0 := by
    apply (PC3072Transfer.defect_trace_nonzero _ _).2
    have hj := slot_site_parity n r hr hL i a
    have hl := slot_site_parity n r hr hL k b
    change pos j%2=if a then 1 else 0 at hj
    change pos l%2=if b then 1 else 0 at hl
    cases a <;> cases b <;> simp_all [PC3072Transfer.parity,PC3072Transfer.countParity]
  have htst := test_energy p z hpz hrn H h hH [j,l]
    (by simp [hs]) (by intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx; rcases hx with rfl|rfl <;> apply slot_site_interior)
    heven (by simp) (by simpa only [List.map_cons,List.map_nil] using htr) E he
  change E = _ + eps p z h j + eps p z h l
  rw [htst]
  have hh : [j,l].toFinset = ({j,l} : Finset (Fin n)) := by
    ext x; simp
  rw [hh, Finset.sum_insert (by simpa using hn), Finset.sum_singleton]
  ring

theorem quad_energy {n r : ℕ} (p z : Spin) (hpz : p≠z) (hr : 1≤r) (hrn : r≤n)
    (hL : 4*(2*r+1)*(r+4)≤n) (heven : n%2=0)
    (H : Operator n) (h : Fin n→Operator r) (hH : H=∑ t : Fin n,embedBlock t (h t))
    (a b c d' : Bool) (hpar : xor a (xor b (xor c d'))=decide (n%4=2)) (E : ℂ)
    (he : H.mulVec (tower p z 4)=E • tower p z 4) :
    E=(∑ t : Fin n,fRow p (h t))+eps p z h (slotSite n r hr hL 0 a)+eps p z h (slotSite n r hr hL 1 b)+
      eps p z h (slotSite n r hr hL 2 c)+eps p z h (slotSite n r hr hL 3 d') := by
  classical
  let j := slotSite n r hr hL 0 a
  let k := slotSite n r hr hL 1 b
  let l := slotSite n r hr hL 2 c
  let m := slotSite n r hr hL 3 d'
  have h01 : pos j+r<pos k := slot_site_sep n r hr hL 0 1 a b (by decide)
  have h02 : pos j+r<pos l := slot_site_sep n r hr hL 0 2 a c (by decide)
  have h03 : pos j+r<pos m := slot_site_sep n r hr hL 0 3 a d' (by decide)
  have h12 : pos k+r<pos l := slot_site_sep n r hr hL 1 2 b c (by decide)
  have h13 : pos k+r<pos m := slot_site_sep n r hr hL 1 3 b d' (by decide)
  have h23 : pos l+r<pos m := slot_site_sep n r hr hL 2 3 c d' (by decide)
  have ne01 : j≠k := by intro hh; rw [hh] at h01; omega
  have ne02 : j≠l := by intro hh; rw [hh] at h02; omega
  have ne03 : j≠m := by intro hh; rw [hh] at h03; omega
  have ne12 : k≠l := by intro hh; rw [hh] at h12; omega
  have ne13 : k≠m := by intro hh; rw [hh] at h13; omega
  have ne23 : l≠m := by intro hh; rw [hh] at h23; omega
  have htr : defectTrace [pos j,pos k,pos l,pos m] (decide (n%4=2))≠0 := by
    apply (PC3072Transfer.defect_trace_nonzero _ _).2
    have hj : pos j%2=if a then 1 else 0 := slot_site_parity n r hr hL 0 a
    have hk : pos k%2=if b then 1 else 0 := slot_site_parity n r hr hL 1 b
    have hl : pos l%2=if c then 1 else 0 := slot_site_parity n r hr hL 2 c
    have hm : pos m%2=if d' then 1 else 0 := slot_site_parity n r hr hL 3 d'
    cases a <;> cases b <;> cases c <;> cases d' <;>
      simp_all [PC3072Transfer.parity,PC3072Transfer.countParity]
  have hh := test_energy p z hpz hrn H h hH [j,k,l,m]
    (by simp [h01,h02,h03,h12,h13,h23])
    (by intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx; rcases hx with rfl|rfl|rfl|rfl <;> apply slot_site_interior)
    heven (by simp) (by simpa only [List.map_cons,List.map_nil] using htr) E he
  change E = _ + eps p z h j + eps p z h k + eps p z h l + eps p z h m
  rw [hh]
  have hh' : [j,k,l,m].toFinset = ({j,k,l,m} : Finset (Fin n)) := by
    ext x; simp
  rw [hh', Finset.sum_insert (by simp [ne01,ne02,ne03]),
    Finset.sum_insert (by simp [ne12,ne13]), Finset.sum_insert (by simpa using ne23),
    Finset.sum_singleton]
  ring

/-- §5, L = 0 mod 4. The only inputs from the already established
common-weight theorem are the full, two-defect and both wave eigenvalue
identities, on the explicit official configuration vectors. -/
theorem official_extra_midpoint {n r : ℕ} (p z : Spin) (hpz : p≠z) (hr : 1≤r) (hrn : r≤n)
    (hL : 4*(2*r+1)*(r+4)≤n) (h4 : n%4=0) (H : Operator n)
    (hlocal : IsLocal Boundary.periodic r H) (F Eone Etwo : ℂ)
    (hF : H.mulVec (full p)=F • full p)
    (hW : ∀ q : ℕ,q<2 → H.mulVec (wave p z q)=Eone • wave p z q)
    (hT : H.mulVec (tower p z 2)=Etwo • tower p z 2) : Eone=(F+Etwo)/2 := by
  obtain ⟨h,hh,hsum⟩ := hlocal
  let j := slotSite n r hr hL 0 false
  let k := slotSite n r hr hL 1 false
  have hf := full_energy p z hpz hrn H h hsum F hF
  have hj := wave_energy p z hpz hrn H h hsum j Eone (hW _ (by omega))
  have hk := wave_energy p z hpz hrn H h hsum k Eone (hW _ (by omega))
  have ht := pair_energy p z hpz hr hrn hL (by omega) H h hsum 0 1 false false (by decide) (by simp [h4]) Etwo hT
  change Etwo=(∑ t : Fin n,fRow p (h t))+eps p z h j+eps p z h k at ht
  rw [← hf] at hj hk ht
  exact extra_midpoint F Eone Etwo (eps p z h j) (eps p z h k) (by linear_combination -hj) (by linear_combination -hk) ht

/-- §5, L = 2 mod 4. Six actual finite-chain row evaluations; no wave
is assumed to be an eigenstate in this case. -/
theorem official_extra_extrapolation {n r : ℕ} (p z : Spin) (hpz : p≠z) (hr : 1≤r) (hrn : r≤n)
    (hL : 4*(2*r+1)*(r+4)≤n) (h4 : n%4=2) (H : Operator n)
    (hlocal : IsLocal Boundary.periodic r H) (F Etwo Efour : ℂ)
    (hF : H.mulVec (full p)=F • full p)
    (hT : H.mulVec (tower p z 2)=Etwo • tower p z 2)
    (hU : H.mulVec (tower p z 4)=Efour • tower p z 4) : F=2*Etwo-Efour := by
  obtain ⟨h,hh,hsum⟩ := hlocal
  have he : n%2=0 := by omega
  let e (i : Fin 4) := eps p z h (slotSite n r hr hL i false)
  let o (i : Fin 4) := eps p z h (slotSite n r hr hL i true)
  have hf := full_energy p z hpz hrn H h hsum F hF
  have p0 := pair_energy p z hpz hr hrn hL he H h hsum 0 1 false true (by decide) (by simp [h4]) Etwo hT
  have p1 := pair_energy p z hpz hr hrn hL he H h hsum 1 2 false true (by decide) (by simp [h4]) Etwo hT
  have p2 := pair_energy p z hpz hr hrn hL he H h hsum 2 3 false true (by decide) (by simp [h4]) Etwo hT
  have p3 := pair_energy p z hpz hr hrn hL he H h hsum 0 3 true false (by decide) (by simp [h4]) Etwo hT
  have q0 := quad_energy p z hpz hr hrn hL he H h hsum false false false true (by simp [h4]) Efour hU
  have q1 := quad_energy p z hpz hr hrn hL he H h hsum true true true false (by simp [h4]) Efour hU
  rw [← hf] at p0 p1 p2 p3 q0 q1
  exact extra_extrapolation F Etwo Efour (e 0) (e 1) (e 2) (e 3) (o 0) (o 1) (o 2) (o 3)
    p0 p1 p2 (by linear_combination p3) q0 q1


/-- The physical magnetic weight is n minus the grade used for the
coefficient projection. The three on-site values are the literal spinZ
constructor identities, not assumptions on many-body amplitudes. -/
theorem magnetic_grade {n : ℕ} (p z : Spin) (hpz : p≠z)
    (hp : spinZ p=1) (hz : spinZ z=0)
    (hm : ∀ x : Spin,x≠p → x≠z → spinZ x=(-1:ℂ)) (a : Config n) :
    (∑ i : Fin n,spinZ (a i))=(n:ℂ)-(grade p z a:ℂ) := by
  classical
  have h (i : Fin n) : spinZ (a i)=1-(d p z (a i):ℂ) := by
    by_cases hP : a i=p
    · simp [d,hP,hp]
    · by_cases hZ : a i=z
      · simp [d,hP,hZ,hz,Ne.symm hpz]
      · norm_num [d,hP,hZ,hm _ hP hZ]
  simp_rw [h]
  rw [Finset.sum_sub_distrib]
  simp [grade,Nat.cast_sum]

-- Official EuclideanSpace states, defined by their explicit amplitudes.
-- These names are new in this module; they do not guess BoBo's newer names.
abbrev fullState {n : ℕ} (p : Spin) : State n := WithLp.toLp 2 (full p)
abbrev waveState {n : ℕ} (p z : Spin) (q : ℕ) : State n := WithLp.toLp 2 (wave p z q)
abbrev towerState {n : ℕ} (p z : Spin) (k : ℕ) : State n := WithLp.toLp 2 (tower p z k)

theorem official_extra_midpoint_state {n r : ℕ} (p z : Spin) (hpz : p≠z) (hr : 1≤r) (hrn : r≤n)
    (hL : 4*(2*r+1)*(r+4)≤n) (h4 : n%4=0) (H : Operator n)
    (hlocal : IsLocal Boundary.periodic r H) (F Eone Etwo : ℂ)
    (hF : H.mulVec (fullState p).ofLp=F • (fullState p).ofLp)
    (hW : ∀ q : ℕ,q<2 → H.mulVec (waveState p z q).ofLp=Eone • (waveState p z q).ofLp)
    (hT : H.mulVec (towerState p z 2).ofLp=Etwo • (towerState p z 2).ofLp) :
    Eone=(F+Etwo)/2 :=
  official_extra_midpoint p z hpz hr hrn hL h4 H hlocal F Eone Etwo hF hW hT

theorem official_extra_extrapolation_state {n r : ℕ} (p z : Spin) (hpz : p≠z) (hr : 1≤r) (hrn : r≤n)
    (hL : 4*(2*r+1)*(r+4)≤n) (h4 : n%4=2) (H : Operator n)
    (hlocal : IsLocal Boundary.periodic r H) (F Etwo Efour : ℂ)
    (hF : H.mulVec (fullState p).ofLp=F • (fullState p).ofLp)
    (hT : H.mulVec (towerState p z 2).ofLp=Etwo • (towerState p z 2).ofLp)
    (hU : H.mulVec (towerState p z 4).ofLp=Efour • (towerState p z 4).ofLp) :
    F=2*Etwo-Efour :=
  official_extra_extrapolation p z hpz hr hrn hL h4 H hlocal F Etwo Efour hF hT hU

end Energy
end
#print axioms embed_row
#print axioms raw_move
#print axioms row_one
#print axioms isolated_energy
#print axioms official_extra_midpoint
#print axioms official_extra_extrapolation
#print axioms magnetic_grade
#print axioms official_extra_midpoint_state
#print axioms official_extra_extrapolation_state
end PC3072OfficialExtra
end

-- OfficialCoordinates.lean
section
namespace PC3072OfficialBridge
open PC003072

/-- Certificate digit order is minus, zero, plus. -/
def spinDigit : Spin ≃ Fin 3 where
  toFun s := match s with
    | .minus => 0
    | .zero => 1
    | .plus => 2
  invFun i := if i = 0 then .minus else if i = 1 then .zero else .plus
  left_inv s := by cases s <;> decide
  right_inv i := by fin_cases i <;> decide

/-- Reverse the sites before Mathlib's little-endian coding to match the
certificate's lexicographic order. -/
def certIndex : Config 3 ≃ Fin 27 :=
  (Equiv.arrowCongr (Fin.revPerm : Fin 3 ≃ Fin 3) spinDigit).trans finFunctionFinEquiv

theorem certIndex_val (s : Config 3) :
    (certIndex s).val =
      (spinDigit (s 0)).val * 9 + (spinDigit (s 1)).val * 3 + (spinDigit (s 2)).val := by
  change (finFunctionFinEquiv ((Equiv.arrowCongr Fin.revPerm spinDigit) s)).val = _
  rw [finFunctionFinEquiv_apply, Fin.sum_univ_three]
  change (spinDigit (s 2)).val * 1 + (spinDigit (s 1)).val * 3 +
    (spinDigit (s 0)).val * 9 = _
  omega

/-- The collaborator chose the reverse of the official staggered phase. -/
theorem entry_of_tripleRaising (s t : Config 3) :
    tripleRaising s t =
      ∑ j : Fin 3, (-1 : ℂ) ^ j.val *
        (if s j = .plus ∧ t j = .minus ∧ (∀ i : Fin 3, i ≠ j → s i = t i)
          then 2 else 0) := by
  classical
  unfold tripleRaising
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  have hj (i : Fin 1) : blockSite (k := 1) j i = j := by
    have : i = 0 := Subsingleton.elim _ _
    subst i
    exact Fin.ext (by simp [blockSite, Nat.mod_eq_of_lt j.isLt])
  have hrange : Set.range (blockSite (k := 1) j) = {j} := by
    ext i
    constructor
    · rintro ⟨k, rfl⟩
      simp [hj]
    · intro hi
      have hi' : i = j := by simpa using hi
      exact ⟨0, (hj 0).trans hi'.symm⟩
  congr 1
  unfold embedBlock raiseSquared
  simp only [hrange, Set.mem_singleton_iff, hj]
  by_cases ho : ∀ i : Fin 3, i ≠ j → s i = t i
  · by_cases h : s j = .plus ∧ t j = .minus
    · exact (if_pos ho).trans (by rw [if_pos h, if_pos ⟨h.1, h.2, ho⟩])
    · exact (if_pos ho).trans (by rw [if_neg h, if_neg (fun v => h ⟨v.1, v.2.1⟩)])
  · rw [if_neg ho, if_neg (fun v => ho v.2.2)]

#print axioms certIndex_val
#print axioms entry_of_tripleRaising
end PC3072OfficialBridge
end

-- OfficialGroundRows.lean
section
open PC003072 Matrix
open scoped Matrix ComplexStarModule

namespace PC3072OfficialBridge
open PC3072BlockTensor PC3072LocalCertificate
noncomputable section

def spinTwoKet (b : Fin 5) : State 2 :=
  ![ket₂ .minus .minus,
    ket₂ .zero .minus + ket₂ .minus .zero,
    ket₂ .plus .minus + (2 : ℂ) • ket₂ .zero .zero + ket₂ .minus .plus,
    ket₂ .plus .zero + ket₂ .zero .plus,
    ket₂ .plus .plus] b

theorem spinTwoKet_mem (b : Fin 5) : spinTwoKet b ∈ spinTwoSpace := by
  apply Submodule.subset_span
  fin_cases b <;> simp [spinTwoKet]

def pairZ (b : Fin 5) (s : Config 2) : ℤ :=
  let e (a c : Spin) : ℤ := if s = ![a,c] then 1 else 0
  ![e .minus .minus, e .zero .minus + e .minus .zero,
    e .plus .minus + 2 * e .zero .zero + e .minus .plus,
    e .plus .zero + e .zero .plus, e .plus .plus] b

theorem pairZ_cast (b : Fin 5) (s : Config 2) :
    (pairZ b s : ℂ) = spinTwoKet b s := by
  classical
  fin_cases b <;>
    simp [pairZ, spinTwoKet, ket₂, PiLp.single_apply, Int.cast_ite]

/-- Index of the selected row in the original 30-row two-bond table. -/
def selected (i : Fin 23) : Fin 30 :=
  ![0,1,2,4,5,6,7,8,10,11,12,13,14,16,17,18,19,20,22,23,24,25,26] i

def rowSpinTwo (i : Fin 23) : Fin 5 :=
  ⟨(selected i).val / 6, Nat.div_lt_of_lt_mul (selected i).isLt⟩

def rowBond (i : Fin 23) : Fin 3 :=
  ⟨(selected i).val % 6 / 3, by omega⟩

def rowSpectator (i : Fin 23) : Spin :=
  spinDigit.symm ⟨(selected i).val % 3, by omega⟩

def otherSite (j : Fin 3) : Fin 3 := if j = 0 then 2 else 0

def explicitRow (i : Fin 23) (s : Config 3) : ℤ :=
  if s (otherSite (rowBond i)) = rowSpectator i then
    pairZ (rowSpinTwo i) (fun a => s (blockSite (rowBond i) a))
  else 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem ground_entry (i : Fin 23) (k : Fin 27) :
    ground i k = explicitRow i (certIndex.symm k) := by
  fin_cases i <;> fin_cases k <;> decide

theorem rowBond_cases (i : Fin 23) : rowBond i = 0 ∨ rowBond i = 1 := by
  fin_cases i <;> decide

theorem otherSite_outside (j : Fin 3) (hj : j = 0 ∨ j = 1) :
    otherSite j ∉ Set.range (blockSite (k := 2) j) := by
  rcases hj with rfl | rfl <;> rintro ⟨a,ha⟩ <;> fin_cases a <;>
    exact (by decide : _ ≠ _) ha

theorem outside_eq_otherSite (j : Fin 3) (hj : j = 0 ∨ j = 1)
    (x : Outside (k := 2) j) : x.val = otherSite j := by
  obtain ⟨x,hx⟩ := x
  rcases hj with rfl | rfl <;> fin_cases x
  · exfalso; exact hx ⟨0,rfl⟩
  · exfalso; exact hx ⟨1,rfl⟩
  · rfl
  · rfl
  · exfalso; exact hx ⟨0,rfl⟩
  · exfalso; exact hx ⟨1,rfl⟩

theorem fixed_bra_dot_zero {k : ℕ} (W : Submodule ℂ (State k))
    (u : State k) (hu : u ∈ W) (v : Config k → ℂ)
    (hv : projector W *ᵥ v = 0) : star u.ofLp ⬝ᵥ v = 0 := by
  have hrow : star u.ofLp ᵥ* projector W = star u.ofLp := by
    have e := Matrix.star_mulVec (projector W) u.ofLp
    rw [projector_fixes W u hu, (projector_hermitian W).eq] at e
    exact e.symm
  calc
    star u.ofLp ⬝ᵥ v = (star u.ofLp ᵥ* projector W) ⬝ᵥ v := by rw [hrow]
    _ = star u.ofLp ⬝ᵥ (projector W *ᵥ v) := by rw [Matrix.dotProduct_mulVec]
    _ = 0 := by simp [hv]

theorem row_fiber_dot_zero {v : State 3} (hv : v ∈ threeSiteGround)
    (i : Fin 23) :
    (fun a : Config 2 => (pairZ (rowSpinTwo i) a : ℂ)) ⬝ᵥ
      fiber (rowBond i) (by decide) v.ofLp (fun _ => rowSpectator i) = 0 := by
  have hv' := ground_fiber_is_killed hv (rowBond i) (rowBond_cases i) (fun _ => rowSpectator i)
  have h := fixed_bra_dot_zero spinTwoSpace (spinTwoKet (rowSpinTwo i))
    (spinTwoKet_mem _) _ hv'
  convert h using 2
  funext a
  rw [pairZ_cast]
  change spinTwoKet (rowSpinTwo i) a = star (spinTwoKet (rowSpinTwo i) a)
  rw [← pairZ_cast]
  simp

theorem explicitRow_in_coords (i : Fin 23) (a : Config 2)
    (w : Outside (k := 2) (rowBond i) → Spin) :
    explicitRow i ((coord (rowBond i) (by decide : 2 ≤ 3)).symm (a,w)) =
      if w = (fun _ => rowSpectator i) then pairZ (rowSpinTwo i) a else 0 := by
  classical
  let j := rowBond i
  let e := coord (k := 2) j (by decide)
  let x : Outside (k := 2) j := ⟨otherSite j, otherSite_outside j (rowBond_cases i)⟩
  let t := e.symm (a,w)
  have h : e t = (a,w) := e.apply_symm_apply _
  have ha : (fun b : Fin 2 => t (blockSite j b)) = a := congrArg Prod.fst h
  have hw : (fun z : Outside (k := 2) j => t z.val) = w := congrArg Prod.snd h
  have hx : t (otherSite j) = w x := congrFun hw x
  unfold explicitRow
  change (if t (otherSite j) = rowSpectator i then pairZ _ (fun b => t (blockSite j b)) else 0) = _
  rw [ha, hx]
  have hh : w x = rowSpectator i ↔ w = fun _ => rowSpectator i := by
    constructor
    · intro hh
      funext y
      have hxy : y = x := Subtype.ext (outside_eq_otherSite j (rowBond_cases i) y)
      simpa [hxy] using hh
    · intro hh
      rw [hh]
  simp only [hh]

/-- The explicit selected integer rows annihilate states in the official ground space. -/
theorem official_ground_satisfies_certificate {v : State 3} (hv : v ∈ threeSiteGround) :
    ground.map (Int.castRingHom ℂ) *ᵥ (v.ofLp ∘ certIndex.symm) = 0 := by
  classical
  funext i
  let e := coord (k := 2) (rowBond i) (by decide)
  change ∑ k : Fin 27, (ground i k : ℂ) * v.ofLp (certIndex.symm k) = 0
  simp_rw [ground_entry]
  rw [← certIndex.sum_comp (fun k : Fin 27 =>
    (explicitRow i (certIndex.symm k) : ℂ) * v.ofLp (certIndex.symm k))]
  simp only [Equiv.symm_apply_apply]
  rw [← e.symm.sum_comp (fun s => (explicitRow i s : ℂ) * v.ofLp s)]
  change ∑ q : Config 2 × (Outside (k := 2) (rowBond i) → Spin),
    (explicitRow i ((coord (rowBond i) (by decide : 2 ≤ 3)).symm q) : ℂ) *
      v.ofLp (e.symm q) = 0
  rw [Fintype.sum_prod_type]
  simp_rw [explicitRow_in_coords]
  simp only [Int.cast_ite, Int.cast_zero, ite_mul, zero_mul]
  simpa [e, dotProduct, fiber] using row_fiber_dot_zero hv i

#print axioms official_ground_satisfies_certificate
#print axioms ground_entry
#print axioms row_fiber_dot_zero
end
end PC3072OfficialBridge
end

-- OfficialGroundConverse.lean
section
open PC003072 Matrix
open scoped Matrix InnerProductSpace ComplexStarModule

namespace PC3072OfficialBridge
open PC3072BlockTensor

theorem spinTwo_eq_span_enum :
    spinTwoSpace = Submodule.span ℂ (Set.range spinTwoKet) := by
  unfold spinTwoSpace
  congr 1
  ext x
  constructor
  · intro h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact ⟨4,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨0,rfl⟩
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp [spinTwoKet]

/-- Vanishing of the five physical spin-two bras is sufficient. -/
theorem spinTwo_orthogonal_of_bras (w : State 2)
    (h : ∀ k : Fin 5, star (spinTwoKet k).ofLp ⬝ᵥ w.ofLp = 0) :
    w ∈ spinTwoSpaceᗮ := by
  apply (Submodule.mem_orthogonal _ _).mpr
  intro u hu
  rw [spinTwo_eq_span_enum] at hu
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    exact (dotProduct_comm _ _).trans (h i)
  | zero => simp
  | add x y hx hy ihx ihy => simp [inner_add_left, ihx, ihy]
  | smul a x hx ih => simp [inner_smul_left, ih]

/-- A triple is an official ground state if every two-site fiber is orthogonal
to the spin-two allowed range, for both exact official bonds. -/
theorem ground_of_fiber_bras (v : State 3)
    (h : ∀ (j : Fin 3), (j = 0 ∨ j = 1) →
      ∀ (o : Outside (k := 2) j → Spin) (b : Fin 5),
        star (spinTwoKet b).ofLp ⬝ᵥ fiber j (by decide) v.ofLp o = 0) :
    v ∈ threeSiteGround := by
  have hf (j : Fin 3) (hj : j = 0 ∨ j = 1) :
      embedBlock j (projector spinTwoSpace) *ᵥ v.ofLp = 0 := by
    funext cfg
    let e := coord (k := 2) j (by decide)
    let x := e cfg
    let w : State 2 := WithLp.toLp 2 (fiber j (by decide) v.ofLp x.2)
    have hw : w ∈ spinTwoSpaceᗮ := spinTwo_orthogonal_of_bras w (h j hj x.2)
    have hp : spinTwoSpace.starProjection w = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff _).mpr hw
    have hp' : (projector spinTwoSpace).toEuclideanLin w = 0 := by
      simpa only [projector, LinearEquiv.apply_symm_apply, ContinuousLinearMap.coe_coe] using hp
    have hm : projector spinTwoSpace *ᵥ fiber j (by decide) v.ofLp x.2 = 0 :=
      congrArg WithLp.ofLp hp'
    have ee := congrFun hm x.1
    rw [← embedBlock_mulVec_fiber] at ee
    change (embedBlock j (projector spinTwoSpace) *ᵥ v.ofLp) (e.symm x) = 0 at ee
    simpa [x] using ee
  apply LinearMap.mem_ker.mpr
  change WithLp.toLp 2 ((embedBlock (0 : Fin 3) (projector spinTwoSpace) +
    embedBlock (1 : Fin 3) (projector spinTwoSpace)) *ᵥ v.ofLp) = 0
  rw [Matrix.add_mulVec, hf 0 (Or.inl rfl), hf 1 (Or.inr rfl), add_zero]
  rfl

#print axioms spinTwo_orthogonal_of_bras
#print axioms ground_of_fiber_bras
end PC3072OfficialBridge
end

-- MPSGroundRows.lean
section
open PC003072 Matrix
open scoped Matrix ComplexStarModule

namespace PC3072OfficialBridge
open PC3072BlockTensor PC3072IntegerMPS

def fullRowSpinTwo (r : Fin 30) : Fin 5 :=
  ⟨r.val / 6, Nat.div_lt_of_lt_mul r.isLt⟩

def fullRowBond (r : Fin 30) : Fin 3 :=
  ⟨r.val % 6 / 3, by omega⟩

def fullRowSpectator (r : Fin 30) : Spin :=
  spinDigit.symm ⟨r.val % 3, by omega⟩

def fullExplicitRow (r : Fin 30) (s : Config 3) : ℤ :=
  if s (otherSite (fullRowBond r)) = fullRowSpectator r then
    pairZ (fullRowSpinTwo r) (fun a => s (blockSite (fullRowBond r) a))
  else 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem full_ground_entry (r : Fin 30) (k : Fin 27) :
    groundAll r k = fullExplicitRow r (certIndex.symm k) := by
  fin_cases r <;> fin_cases k <;> decide

theorem fullRowBond_cases (r : Fin 30) : fullRowBond r = 0 ∨ fullRowBond r = 1 := by
  fin_cases r <;> decide

def findFullRow (j : Fin 3) (hj : j = 0 ∨ j = 1) (b : Fin 5) (s : Spin) : Fin 30 :=
  ⟨6*b.val + 3*j.val + (spinDigit s).val, by
    have hb := b.isLt
    have hs := (spinDigit s).isLt
    rcases hj with rfl | rfl <;> simp <;> omega⟩

theorem findFullRow_fields (j : Fin 3) (hj : j = 0 ∨ j = 1) (b : Fin 5) (s : Spin) :
    fullRowBond (findFullRow j hj b s) = j ∧
    fullRowSpinTwo (findFullRow j hj b s) = b ∧
    fullRowSpectator (findFullRow j hj b s) = s := by
  rcases hj with h | h
  · subst j
    fin_cases b <;> cases s <;> decide
  · subst j
    fin_cases b <;> cases s <;> decide

theorem fullExplicitRow_in_coords (r : Fin 30) (a : Config 2)
    (w : Outside (k := 2) (fullRowBond r) → Spin) :
    fullExplicitRow r ((coord (fullRowBond r) (by decide : 2 ≤ 3)).symm (a,w)) =
      if w = (fun _ => fullRowSpectator r) then pairZ (fullRowSpinTwo r) a else 0 := by
  classical
  let j := fullRowBond r
  let e := coord (k := 2) j (by decide)
  let x : Outside (k := 2) j := ⟨otherSite j, otherSite_outside j (fullRowBond_cases r)⟩
  let t := e.symm (a,w)
  have h : e t = (a,w) := e.apply_symm_apply _
  have ha : (fun b : Fin 2 => t (blockSite j b)) = a := congrArg Prod.fst h
  have hw : (fun z : Outside (k := 2) j => t z.val) = w := congrArg Prod.snd h
  have hx : t (otherSite j) = w x := congrFun hw x
  unfold fullExplicitRow
  change (if t (otherSite j) = fullRowSpectator r then pairZ _ (fun b => t (blockSite j b)) else 0) = _
  rw [ha, hx]
  have hh : w x = fullRowSpectator r ↔ w = fun _ => fullRowSpectator r := by
    constructor
    · intro hh
      funext y
      have hxy : y = x := Subtype.ext (outside_eq_otherSite j (fullRowBond_cases r) y)
      simpa [hxy] using hh
    · intro hh
      rw [hh]
  simp only [hh]

theorem full_row_eval (v : State 3) (r : Fin 30) :
    (groundAll.map (Int.castRingHom ℂ) *ᵥ (v.ofLp ∘ certIndex.symm)) r =
      ((fun a : Config 2 => (pairZ (fullRowSpinTwo r) a : ℂ)) ⬝ᵥ
        fiber (fullRowBond r) (by decide) v.ofLp (fun _ => fullRowSpectator r)) := by
  classical
  let e := coord (k := 2) (fullRowBond r) (by decide)
  change ∑ k : Fin 27, (groundAll r k : ℂ) * v.ofLp (certIndex.symm k) = _
  simp_rw [full_ground_entry]
  rw [← certIndex.sum_comp (fun k : Fin 27 =>
    (fullExplicitRow r (certIndex.symm k) : ℂ) * v.ofLp (certIndex.symm k))]
  simp only [Equiv.symm_apply_apply]
  rw [← e.symm.sum_comp (fun s => (fullExplicitRow r s : ℂ) * v.ofLp s)]
  change ∑ q : Config 2 × (Outside (k := 2) (fullRowBond r) → Spin),
    (fullExplicitRow r ((coord (fullRowBond r) (by decide : 2 ≤ 3)).symm q) : ℂ) *
      v.ofLp (e.symm q) = _
  rw [Fintype.sum_prod_type]
  simp_rw [fullExplicitRow_in_coords]
  simp only [Int.cast_ite, Int.cast_zero, ite_mul, zero_mul]
  simp [e, dotProduct, fiber]

theorem official_ground_of_all_rows (v : State 3)
    (h : groundAll.map (Int.castRingHom ℂ) *ᵥ (v.ofLp ∘ certIndex.symm) = 0) :
    v ∈ threeSiteGround := by
  apply ground_of_fiber_bras
  intro j hj o b
  let x : Outside (k := 2) j := ⟨otherSite j, otherSite_outside j hj⟩
  let s := o x
  let r := findFullRow j hj b s
  have ho : o = fun _ => s := by
    funext y
    have hxy : y = x := Subtype.ext (outside_eq_otherSite j hj y)
    simp [hxy, s]
  have he := congrFun h r
  rw [full_row_eval] at he
  obtain ⟨eJ,eB,eS⟩ := findFullRow_fields j hj b s
  have hb : (fun a : Config 2 => (pairZ b a : ℂ)) = star (spinTwoKet b).ofLp := by
    funext a
    rw [pairZ_cast]
    change spinTwoKet b a = star (spinTwoKet b a)
    rw [← pairZ_cast]
    simp
  have hf (j' : Fin 3) (b' : Fin 5) (s' : Spin)
      (hj' : j' = j) (hb' : b' = b) (hs' : s' = s) :
      (fun a : Config 2 => (pairZ b' a : ℂ)) ⬝ᵥ fiber j' (by decide) v.ofLp (fun _ => s') =
        star (spinTwoKet b).ofLp ⬝ᵥ fiber j (by decide) v.ofLp o := by
    subst j'
    subst b'
    subst s'
    rw [hb, ← ho]
  rw [hf _ _ _ eJ eB eS] at he
  exact he

#print axioms full_ground_entry
#print axioms official_ground_of_all_rows
end PC3072OfficialBridge
end

-- OfficialRaisingCertificate.lean
section
namespace PC3072OfficialBridge
open PC003072

/-- Integer expression proved equal to the exact official complex operator. -/
def raisingZ (s t : Config 3) : ℤ :=
  ∑ j : Fin 3, (-1 : ℤ) ^ j.val *
    (if s j = .plus ∧ t j = .minus ∧ (∀ i : Fin 3, i ≠ j → s i = t i)
      then 2 else 0)

theorem raisingZ_cast (s t : Config 3) : (raisingZ s t : ℂ) = tripleRaising s t := by
  rw [entry_of_tripleRaising, raisingZ, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Int.cast_mul, Int.cast_pow]
  norm_num only [Int.cast_neg, Int.cast_one]
  split_ifs <;> norm_num

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem raisingZ_matches (i j : Fin 27) :
    raisingZ (certIndex.symm i) (certIndex.symm j) =
      -PC3072LocalCertificate.raising i j := by
  fin_cases i <;> fin_cases j <;> decide

/-- Exact official operator in collaborator coordinates: the only difference
is the overall staggered sign. -/
theorem officialRaising_matches (i j : Fin 27) :
    tripleRaising (certIndex.symm i) (certIndex.symm j) =
      -(PC3072LocalCertificate.raising i j : ℂ) := by
  rw [← raisingZ_cast, raisingZ_matches, Int.cast_neg]

#print axioms officialRaising_matches
end PC3072OfficialBridge
end

-- ComplexCertificate.lean
section
open scoped Matrix

namespace PC3072LocalCertificate

-- All later powers for the tested rows vanish already at power four.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem cert4 : target3 * raising = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem all_row_certificates (m : ℕ) :
    ∃ C : Matrix (Fin 25) (Fin 23) ℤ, tests * raising ^ m = C * ground := by
  match m with
  | 0 => exact ⟨coeff0, by simpa using cert0⟩
  | 1 => exact ⟨coeff1, by simpa using row_certificate1⟩
  | 2 =>
    refine ⟨coeff2, ?_⟩
    rw [pow_succ, pow_one, ← Matrix.mul_assoc, row_certificate2]
  | 3 =>
    refine ⟨coeff3, ?_⟩
    rw [pow_succ, pow_succ, pow_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, row_certificate3]
  | n + 4 =>
    refine ⟨0, ?_⟩
    have e : tests * raising ^ 4 = 0 := by
      rw [show (4 : ℕ) = 3 + 1 by decide, pow_succ,
        show (3 : ℕ) = 2 + 1 by decide, pow_succ,
        show (2 : ℕ) = 1 + 1 by decide, pow_succ, pow_one,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, step1, step2, step3, cert4]
    rw [Nat.add_comm, pow_add, ← Matrix.mul_assoc, e, Matrix.zero_mul, Matrix.zero_mul]

theorem complex_certificate {v : Fin 27 → ℂ}
    (h : ground.map (Int.castRingHom ℂ) *ᵥ v = 0) (m : ℕ) :
    tests.map (Int.castRingHom ℂ) *ᵥ
      (raising.map (Int.castRingHom ℂ)) ^ m *ᵥ v = 0 := by
  obtain ⟨C, e⟩ := all_row_certificates m
  have f := congrArg (fun M : Matrix (Fin 25) (Fin 27) ℤ => M.map (Int.castRingHom ℂ)) e
  simp only [Matrix.map_mul, Matrix.map_pow] at f
  rw [Matrix.mulVec_mulVec, f, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

#print axioms cert4
#print axioms all_row_certificates
#print axioms complex_certificate
end PC3072LocalCertificate
end

-- OfficialScarRows.lean
section
open PC003072 Matrix
open scoped Matrix

namespace PC3072OfficialBridge
open PC3072LocalCertificate
noncomputable section

theorem reindex_mulVec_aux {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (M : Matrix α α ℂ) (v : α → ℂ) :
    Matrix.reindex e e M *ᵥ (v ∘ e.symm) = (M *ᵥ v) ∘ e.symm := by
  funext i
  change ∑ j : β, M (e.symm i) (e.symm j) * v (e.symm j) =
    ∑ j : α, M (e.symm i) j * v j
  exact e.symm.sum_comp (fun j : α => M (e.symm i) j * v j)

theorem reindex_officialRaising :
    Matrix.reindex certIndex certIndex tripleRaising = -(raising.map (Int.castRingHom ℂ)) :=
  by
    apply Matrix.ext
    intro i j
    exact officialRaising_matches i j

theorem raised_ground_satisfies_tests {v : State 3} (hv : v ∈ threeSiteGround) (m : ℕ) :
    tests.map (Int.castRingHom ℂ) *ᵥ
      (((tripleRaising ^ m).toEuclideanLin v).ofLp ∘ certIndex.symm) = 0 := by
  have h := complex_certificate (official_ground_satisfies_certificate hv) m
  change tests.map (Int.castRingHom ℂ) *ᵥ
    ((tripleRaising ^ m *ᵥ v.ofLp) ∘ certIndex.symm) = 0
  rw [← reindex_mulVec_aux]
  have hp : Matrix.reindex certIndex certIndex (tripleRaising ^ m) =
      (Matrix.reindex certIndex certIndex tripleRaising) ^ m :=
    map_pow (Matrix.reindexAlgEquiv ℂ ℂ certIndex) _ _
  rw [hp, reindex_officialRaising, ← neg_one_smul ℂ, smul_pow, Matrix.smul_mulVec,
    Matrix.mulVec_smul, h, smul_zero]

def scarTestLin : State 3 →ₗ[ℂ] (Fin 25 → ℂ) where
  toFun v := tests.map (Int.castRingHom ℂ) *ᵥ (v.ofLp ∘ certIndex.symm)
  map_add' v w := by
    change _ *ᵥ ((v.ofLp ∘ certIndex.symm) + (w.ofLp ∘ certIndex.symm)) = _
    rw [Matrix.mulVec_add]
  map_smul' c v := by
    change _ *ᵥ (c • (v.ofLp ∘ certIndex.symm)) = c • _
    rw [Matrix.mulVec_smul]

/-- Official raised states satisfy every certified local amplitude test. -/
theorem official_scar_satisfies_tests {v : State 3} (hv : v ∈ tripleScarSpace) :
    tests.map (Int.castRingHom ℂ) *ᵥ (v.ofLp ∘ certIndex.symm) = 0 := by
  have hle : tripleScarSpace ≤ LinearMap.ker scarTestLin := by
    unfold tripleScarSpace
    refine iSup_le fun m w hw => ?_
    obtain ⟨g,hg,rfl⟩ := Submodule.mem_map.mp hw
    exact LinearMap.mem_ker.mpr (raised_ground_satisfies_tests hg m)
  exact LinearMap.mem_ker.mp (hle hv)

#print axioms reindex_officialRaising
#print axioms raised_ground_satisfies_tests
#print axioms official_scar_satisfies_tests
end
end PC3072OfficialBridge
end

-- OfficialMPSColumns.lean
section
open PC003072 Matrix
open scoped Matrix
namespace PC3072OfficialBridge
open PC3072IntegerMPS
noncomputable section

def physicalColumn {k : Type*} (M : Matrix (Fin 27) k ℤ) (a : k) : State 3 :=
  WithLp.toLp 2 (fun s => (M (certIndex s) a : ℂ))

theorem physicalColumn_index {k : Type*} (M : Matrix (Fin 27) k ℤ) (a : k) :
    (physicalColumn M a).ofLp ∘ certIndex.symm = fun i => (M i a : ℂ) := by
  funext i
  change (M (certIndex (certIndex.symm i)) a : ℂ) = M i a
  rw [Equiv.apply_symm_apply]

theorem groundColumn_mem (a : Fin 4) : physicalColumn V a ∈ threeSiteGround := by
  apply official_ground_of_all_rows
  rw [physicalColumn_index]
  funext r
  have e := congrArg (fun M : Matrix (Fin 30) (Fin 4) ℤ => (M r a : ℂ)) all_ground_constraints
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul] using e

/-- The collaborator's integer raising matrix is precisely minus the official
one in the certified coordinates. -/
theorem raise_physicalColumn {k : Type*} (A B : Matrix (Fin 27) k ℤ)
    (h : PC3072LocalCertificate.raising * A = B) (a : k) :
    physicalColumn B a = -tripleRaising.toEuclideanLin (physicalColumn A a) := by
  have hvec :
      PC3072LocalCertificate.raising.map (Int.castRingHom ℂ) *ᵥ (fun i => (A i a : ℂ)) =
        fun i => (B i a : ℂ) := by
    funext i
    have e := congrArg (fun M : Matrix (Fin 27) k ℤ => (M i a : ℂ)) h
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul] using e
  apply (WithLp.ofLp_injective 2)
  apply certIndex.symm.surjective.injective_comp_right
  change ((physicalColumn B a).ofLp ∘ certIndex.symm) =
    -((tripleRaising *ᵥ (physicalColumn A a).ofLp) ∘ certIndex.symm)
  rw [physicalColumn_index]
  rw [← reindex_mulVec_aux certIndex, reindex_officialRaising, physicalColumn_index, Matrix.neg_mulVec, neg_neg]
  exact hvec.symm

theorem tripleRaising_preserves_scar {v : State 3} (hv : v ∈ tripleScarSpace) :
    tripleRaising.toEuclideanLin v ∈ tripleScarSpace := by
  have h :
      tripleScarSpace.map tripleRaising.toEuclideanLin ≤ tripleScarSpace := by
    rw [tripleScarSpace, Submodule.map_iSup]
    apply iSup_le
    intro m
    rw [← Submodule.map_comp]
    change _ ≤ ⨆ k : ℕ, threeSiteGround.map (tripleRaising ^ k).toEuclideanLin
    have e : tripleRaising.toEuclideanLin ∘ₗ (tripleRaising ^ m).toEuclideanLin =
        (tripleRaising ^ (m+1)).toEuclideanLin := by
      rw [pow_succ', Matrix.toLpLin_mul]
    rw [e]
    exact le_iSup (fun k : ℕ => threeSiteGround.map (tripleRaising ^ k).toEuclideanLin) (m+1)
  exact h (Submodule.mem_map_of_mem hv)

theorem groundColumn_in_scar (a : Fin 4) : physicalColumn V a ∈ tripleScarSpace := by
  apply Submodule.mem_iSup_of_mem (i := 0)
  exact ⟨physicalColumn V a, groundColumn_mem a, by simp [Matrix.toLpLin_apply]⟩

theorem raiseColumns_mem (a : Fin 4) :
    physicalColumn V1 a ∈ tripleScarSpace ∧ physicalColumn V2 a ∈ tripleScarSpace ∧
      physicalColumn V3 a ∈ tripleScarSpace := by
  have h1 : physicalColumn V1 a ∈ tripleScarSpace := by
    rw [raise_physicalColumn _ _ raise_once]
    exact tripleScarSpace.neg_mem (tripleRaising_preserves_scar (groundColumn_in_scar a))
  have h2 : physicalColumn V2 a ∈ tripleScarSpace := by
    rw [raise_physicalColumn _ _ raise_twice]
    exact tripleScarSpace.neg_mem (tripleRaising_preserves_scar h1)
  have h3 : physicalColumn V3 a ∈ tripleScarSpace := by
    rw [raise_physicalColumn _ _ raise_thrice]
    exact tripleScarSpace.neg_mem (tripleRaising_preserves_scar h2)
  exact ⟨h1,h2,h3⟩

@[simp] theorem physicalColumn_add {k : Type*} (A B : Matrix (Fin 27) k ℤ) (a : k) :
    physicalColumn (A+B) a = physicalColumn A a + physicalColumn B a := by
  apply (WithLp.ofLp_injective 2)
  funext s
  change (((A+B) (certIndex s) a : ℤ) : ℂ) = (A (certIndex s) a : ℂ) + (B (certIndex s) a : ℂ)
  simp

@[simp] theorem physicalColumn_sub {k : Type*} (A B : Matrix (Fin 27) k ℤ) (a : k) :
    physicalColumn (A-B) a = physicalColumn A a - physicalColumn B a := by
  apply (WithLp.ofLp_injective 2)
  funext s
  change (((A-B) (certIndex s) a : ℤ) : ℂ) = (A (certIndex s) a : ℂ) - (B (certIndex s) a : ℂ)
  simp

@[simp] theorem physicalColumn_smul {k : Type*} (c : ℤ) (A : Matrix (Fin 27) k ℤ) (a : k) :
    physicalColumn (c • A) a = (c : ℂ) • physicalColumn A a := by
  apply (WithLp.ofLp_injective 2)
  funext s
  change (((c • A) (certIndex s) a : ℤ) : ℂ) = (c : ℂ) * (A (certIndex s) a : ℂ)
  simp [smul_eq_mul]

/-- Both staggering phases produce actual states in the official three-site
raised ground space, not merely vectors obeying necessary relations. -/
theorem coherent_column_mem (phase : Bool) (a : Fin 4) :
    physicalColumn (W phase) a ∈ tripleScarSpace := by
  have hg := groundColumn_in_scar a
  obtain ⟨h1,h2,h3⟩ := raiseColumns_mem a
  have hn : (48 : ℂ) ≠ 0 := by norm_num
  apply (Submodule.smul_mem_iff tripleScarSpace hn).mp
  cases phase
  · have e := congrArg (fun M : Matrix (Fin 27) (Fin 4) ℤ => physicalColumn M a) even_raised_expansion
    simp only [physicalColumn_add, physicalColumn_sub, physicalColumn_smul, Int.cast_ofNat] at e
    rw [e]
    exact tripleScarSpace.sub_mem (tripleScarSpace.add_mem
      (tripleScarSpace.sub_mem (tripleScarSpace.smul_mem (48 : ℂ) hg)
        (tripleScarSpace.smul_mem (24 : ℂ) h1)) (tripleScarSpace.smul_mem (6 : ℂ) h2)) h3
  · have e := congrArg (fun M : Matrix (Fin 27) (Fin 4) ℤ => physicalColumn M a) odd_raised_expansion
    simp only [physicalColumn_add, physicalColumn_sub, physicalColumn_smul, Int.cast_ofNat] at e
    rw [e]
    exact tripleScarSpace.add_mem (tripleScarSpace.add_mem
      (tripleScarSpace.add_mem (tripleScarSpace.smul_mem (48 : ℂ) hg)
        (tripleScarSpace.smul_mem (24 : ℂ) h1)) (tripleScarSpace.smul_mem (6 : ℂ) h2)) h3

theorem physicalColumn_mul {k l : Type*} [Fintype k]
    (A : Matrix (Fin 27) k ℤ) (B : Matrix k l ℤ) (a : l) :
    physicalColumn (A*B) a = ∑ b : k, (B b a : ℂ) • physicalColumn A b := by
  apply (WithLp.ofLp_injective 2)
  rw [WithLp.ofLp_sum]
  funext s
  change (((A*B) (certIndex s) a : ℤ) : ℂ) =
    (∑ b : k, ((B b a : ℂ) • physicalColumn A b).ofLp) s
  rw [Finset.sum_apply, Matrix.mul_apply, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro b _
  change ((A (certIndex s) b * B b a : ℤ) : ℂ) =
    (B b a : ℂ) * (A (certIndex s) b : ℂ)
  rw [Int.cast_mul, mul_comm]

theorem coherent_combination_mem {k : Type*} (phase : Bool)
    (B : Matrix (Fin 4) k ℤ) (a : k) :
    physicalColumn (W phase * B) a ∈ tripleScarSpace := by
  rw [physicalColumn_mul]
  exact tripleScarSpace.sum_mem fun b _ => tripleScarSpace.smul_mem _ (coherent_column_mem phase b)

theorem high_weight_column_mem (a : Fin 3) : physicalColumn high a ∈ tripleScarSpace := by
  have hn : (8 : ℂ) ≠ 0 := by norm_num
  apply (Submodule.smul_mem_iff tripleScarSpace hn).mp
  rw [← Int.cast_ofNat (R := ℂ) 8, ← physicalColumn_smul, high_weight_expansion, physicalColumn_mul]
  exact tripleScarSpace.sum_mem fun b _ => tripleScarSpace.smul_mem _ (raiseColumns_mem b).1

#print axioms high_weight_column_mem
#print axioms coherent_combination_mem
#print axioms coherent_column_mem
#print axioms groundColumn_mem
#print axioms raise_physicalColumn
#print axioms raiseColumns_mem
end
end PC3072OfficialBridge
end

-- OfficialGlobalFibers.lean
section
open PC003072 Matrix
open scoped Matrix

namespace PC3072OfficialBridge
open PC3072BlockTensor PC3072LocalCertificate

theorem official_bulk_fiber_mem {n : ℕ} (j : Fin n) (hlen : 3 ≤ n)
    (v : Config n → ℂ) (hv : embedBlock j bulkProjector *ᵥ v = 0)
    (o : Outside (k := 3) j → Spin) :
    WithLp.toLp 2 (fiber j hlen v o) ∈ tripleScarSpace := by
  let w : State 3 := WithLp.toLp 2 (fiber j hlen v o)
  have hz : bulkProjector *ᵥ w.ofLp = 0 := by
    funext a
    change (bulkProjector *ᵥ fiber j hlen v o) a = 0
    rw [← embedBlock_mulVec_fiber, hv]
    rfl
  have hproj : tripleScarSpaceᗮ.starProjection w = 0 := by
    have h' : bulkProjector.toEuclideanLin w = 0 := congrArg (WithLp.toLp 2) hz
    simpa only [bulkProjector, projector, LinearEquiv.apply_symm_apply,
      ContinuousLinearMap.coe_coe] using h'
  have hm := (Submodule.starProjection_apply_eq_zero_iff _).mp hproj
  simpa using hm

theorem official_bulk_fiber_tests {n : ℕ} (j : Fin n) (hlen : 3 ≤ n)
    (v : Config n → ℂ) (hv : embedBlock j bulkProjector *ᵥ v = 0)
    (o : Outside (k := 3) j → Spin) :
    tests.map (Int.castRingHom ℂ) *ᵥ (fiber j hlen v o ∘ certIndex.symm) = 0 :=
  official_scar_satisfies_tests (official_bulk_fiber_mem j hlen v hv o)

#print axioms official_bulk_fiber_mem
#print axioms official_bulk_fiber_tests
end PC3072OfficialBridge
end

-- OfficialPatterns.lean
section
open PC003072 Matrix
open scoped Matrix

namespace PC3072OfficialBridge
open PC3072LocalCertificate PC3072BlockTensor

/-- Explicit amplitudes and integer coefficients in each tested local relation. -/
def testPattern (i : Fin 25) : List (Config 3 × ℤ) :=
  ![
    [(![.minus, .minus, .minus], 1)],
    [(![.minus, .minus, .zero], 1)],
    [(![.minus, .minus, .plus], 1)],
    [(![.minus, .minus, .minus], 1)],
    [(![.zero, .minus, .minus], 1)],
    [(![.plus, .minus, .minus], 1)],
    [(![.minus, .zero, .minus], 1), (![.zero, .minus, .minus], 1)],
    [(![.minus, .zero, .zero], 1), (![.zero, .minus, .zero], 1)],
    [(![.minus, .zero, .plus], 1), (![.zero, .minus, .plus], 1)],
    [(![.minus, .minus, .zero], 1), (![.minus, .zero, .minus], 1)],
    [(![.zero, .minus, .zero], 1), (![.zero, .zero, .minus], 1)],
    [(![.plus, .minus, .zero], 1), (![.plus, .zero, .minus], 1)],
    [(![.minus, .plus, .minus], 1), (![.zero, .zero, .minus], 2), (![.plus, .minus, .minus], 1)],
    [(![.minus, .plus, .zero], 1), (![.zero, .zero, .zero], 2), (![.plus, .minus, .zero], 1)],
    [(![.minus, .plus, .plus], 1), (![.zero, .zero, .plus], 2), (![.plus, .minus, .plus], 1)],
    [(![.minus, .minus, .plus], 1), (![.minus, .zero, .zero], 2), (![.minus, .plus, .minus], 1)],
    [(![.zero, .minus, .plus], 1), (![.zero, .zero, .zero], 2), (![.zero, .plus, .minus], 1)],
    [(![.plus, .minus, .plus], 1), (![.plus, .zero, .zero], 2), (![.plus, .plus, .minus], 1)],
    [(![.zero, .zero, .plus], 1), (![.plus, .zero, .zero], -1)],
    [(![.minus, .plus, .plus], -1), (![.plus, .plus, .minus], 1)],
    [(![.zero, .plus, .plus], 1), (![.plus, .plus, .zero], 1)],
    [(![.minus, .plus, .zero], -1), (![.zero, .minus, .plus], 1)],
    [(![.zero, .plus, .minus], 1), (![.plus, .minus, .zero], -1)],
    [(![.minus, .plus, .minus], 1), (![.zero, .minus, .zero], -2)],
    [(![.zero, .plus, .zero], 2), (![.plus, .minus, .plus], -1), (![.plus, .plus, .minus], 1)]
  ] i

def patternCoeff (i : Fin 25) (k : Fin 27) : ℤ :=
  ((testPattern i).map fun (u,c) => if k = certIndex u then c else 0).sum

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem testPattern_match (i : Fin 25) (k : Fin 27) :
    tests i k = patternCoeff i k := by
  fin_cases i <;> fin_cases k <;> decide

private theorem sparse_eval {α β : Type*} [Fintype β] [DecidableEq β]
    (e : α → β) (p : List (α × ℤ)) (v : β → ℂ) :
    (∑ k : β, (((p.map fun (u,c) => if k = e u then c else 0).sum : ℤ) : ℂ) * v k) =
      (p.map fun (u,c) => (c : ℂ) * v (e u)).sum := by
  induction p with
  | nil => simp
  | cons p ps ih =>
    rcases p with ⟨u,c⟩
    simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul, Finset.sum_add_distrib, ih]
    simp [Int.cast_ite, ite_mul]

/-- Each explicit amplitude relation holds on a fixed exterior of an official block. -/
theorem official_bulk_pattern {n : ℕ} (j : Fin n) (hlen : 3 ≤ n)
    (v : Config n → ℂ) (hv : embedBlock j bulkProjector *ᵥ v = 0)
    (o : Outside (k := 3) j → Spin) (i : Fin 25) :
    ((testPattern i).map fun (s,c) => (c : ℂ) * fiber j hlen v o s).sum = 0 := by
  have hh := congrFun (official_bulk_fiber_tests j hlen v hv o) i
  change (∑ k : Fin 27, (tests i k : ℂ) * fiber j hlen v o (certIndex.symm k)) = 0 at hh
  simp_rw [testPattern_match] at hh
  simp only [patternCoeff] at hh
  rw [sparse_eval] at hh
  simpa only [Equiv.symm_apply_apply] using hh

#print axioms testPattern_match
#print axioms official_bulk_pattern
end PC3072OfficialBridge
end

-- CyclicWordGeometry.lean
section
namespace PC3072CyclicGeometry

variable {α : Type*}

/-- Reverse a change of cut on the cyclic word.  Slot zero of the resulting
list is the fixed physical site zero, not a movable origin. -/
def physical (j : ℕ) (w : List α) : List α :=
  w.rotate (w.length - j % w.length)

@[simp] theorem length_physical (j : ℕ) (w : List α) :
    (physical j w).length = w.length := List.length_rotate _ _

theorem physical_rotate (j : ℕ) (w : List α) :
    (physical j w).rotate j = w := by
  cases w with
  | nil => simp [physical]
  | cons a w =>
    have hn : 0 < (a::w).length := by simp
    calc
      (physical j (a::w)).rotate j =
          (physical j (a::w)).rotate (j % (a::w).length) := by
        simpa only [length_physical] using (List.rotate_mod (physical j (a::w)) j).symm
      _ = (a::w).rotate ((a::w).length - j % (a::w).length + j % (a::w).length) :=
        List.rotate_rotate _ _ _
      _ = a::w := by rw [Nat.sub_add_cancel (Nat.mod_lt _ hn).le, List.rotate_length]

theorem rotate_physical (j : ℕ) (w : List α) :
    physical j (w.rotate j) = w := by
  unfold physical
  rw [List.length_rotate, List.rotate_rotate, Nat.add_comm, ← List.rotate_rotate]
  exact physical_rotate j w

/-- Rotating the cut and the word together preserves the same labeled configuration. -/
theorem physical_append_cut (j : ℕ) (a b : List α) :
    physical j (a ++ b) = physical (j + a.length) (b ++ a) := by
  have h : (physical j (a ++ b)).rotate (j + a.length) = b ++ a := by
    rw [← List.rotate_rotate, physical_rotate, List.rotate_append_length_eq]
  rw [← h, rotate_physical]

/-- Recover a physical site from a list whose length is fixed. -/
def readSite {n : ℕ} (j : ℕ) (w : List α) (h : w.length = n) (i : Fin n) : α :=
  (physical j w).get ⟨i.val, by simpa [h] using i.isLt⟩

/-- Ordered offset k at cut j is the physical site (j+k) modulo n. -/
def position {n : ℕ} (j : ℕ) (k : Fin n) : Fin n :=
  ⟨(j + k.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩

theorem readSite_position {n : ℕ} (j : ℕ) (w : List α) (h : w.length = n) (k : Fin n) :
    readSite j w h (position j k) = w.get ⟨k.val, by simpa [h] using k.isLt⟩ := by
  subst n
  have hw := physical_rotate j w
  have hi : k.val < ((physical j w).rotate j).length := by simpa using k.isLt
  have e := List.getElem_rotate (physical j w) j k.val hi
  change (physical j w)[(j + k.val) % w.length]'(by
    rw [length_physical]
    exact Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) = _
  simpa only [hw, length_physical, Nat.add_comm, List.get_eq_getElem] using e.symm

theorem position_surjective {n : ℕ} (j : ℕ) : Function.Surjective (position (n := n) j) := by
  intro i
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hj : j % n < n := Nat.mod_lt _ hn
  by_cases h : j % n ≤ i.val
  · refine ⟨⟨i.val - j % n, by omega⟩, Fin.ext ?_⟩
    change (j + (i.val - j % n)) % n = i.val
    rw [← Nat.mod_add_mod, Nat.add_sub_of_le h, Nat.mod_eq_of_lt i.isLt]
  · refine ⟨⟨i.val + n - j % n, by omega⟩, Fin.ext ?_⟩
    change (j + (i.val + n - j % n)) % n = i.val
    rw [← Nat.mod_add_mod, Nat.add_sub_of_le (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

theorem readSite_front {n : ℕ} (j : ℕ) (a b : List α)
    (h : (a ++ b).length = n) (k : Fin a.length) :
    readSite j (a ++ b) h (position j ⟨k.val, by
      have hk := k.isLt
      simp at h
      omega⟩) = a.get k := by
  rw [readSite_position]
  simp only [List.get_eq_getElem]
  exact List.getElem_append_left k.isLt

theorem readSite_same_exterior {n : ℕ} (j : ℕ) (a a' b : List α)
    (h : (a ++ b).length = n) (h' : (a' ++ b).length = n)
    (i : Fin n) (hi : ∀ k : Fin n, k.val < a.length → i ≠ position j k) :
    readSite j (a ++ b) h i = readSite j (a' ++ b) h' i := by
  obtain ⟨k, rfl⟩ := position_surjective j i
  have hk : a.length ≤ k.val := by
    by_contra! hlt
    exact hi k hlt rfl
  have haa : a.length = a'.length := by simp at h h'; omega
  have hk' : a'.length ≤ k.val := by omega
  rw [readSite_position, readSite_position]
  simp only [List.get_eq_getElem]
  rw [List.getElem_append_right hk, List.getElem_append_right hk']
  congr 1
  omega

theorem readSite_append_cut {n : ℕ} (j : ℕ) (a b : List α)
    (h : (a ++ b).length = n) (h' : (b ++ a).length = n)
    (i : Fin n) :
    readSite j (a ++ b) h i = readSite (j + a.length) (b ++ a) h' i := by
  unfold readSite
  simp only [List.get_eq_getElem]
  congr 1
  exact physical_append_cut j a b

#print axioms readSite_front
#print axioms readSite_same_exterior
#print axioms readSite_append_cut
#print axioms physical_append_cut
#print axioms readSite_position
#print axioms position_surjective
end PC3072CyclicGeometry
end

-- PeriodicSeam.lean
section
namespace PC3072WordReduction
open Letter

/-! Periodic amplitude rewrites for PERIODIC_SOLUTION.md §§2.3–2.4.
The cut coordinate j describes the same labeled configuration, not a
translation symmetry.  This file is independent of Challenge.lean.
The abstract hypotheses are to be derived from actual cyclic amplitudes.
-/

namespace PeriodicSeam

/-- A run of k consecutive pairs of plus letters. -/
def pairs : ℕ → Word
  | 0 => []
  | k+1 => [plus, plus] ++ pairs k

@[simp] theorem pairs_length (k : ℕ) : (pairs k).length = 2*k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [pairs, ih] <;> omega

theorem pairs_succ_right (k : ℕ) :
    pairs (k+1) = pairs k ++ [plus,plus] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change [plus,plus] ++ pairs (k+1) = ([plus,plus] ++ pairs k) ++ [plus,plus]
    rw [ih, List.append_assoc]

theorem pairs_plus_commute (k : ℕ) :
    pairs k ++ [plus] = [plus] ++ pairs k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ([plus,plus] ++ pairs k) ++ [plus] = [plus] ++ ([plus,plus] ++ pairs k)
    simp only [List.append_assoc, ih]
    rfl

theorem pairs_succ_middle (k : ℕ) :
    pairs (k+1) = [plus] ++ pairs k ++ [plus] := by
  simp only [List.append_assoc, pairs_plus_commute]
  rfl

theorem pairs_replicate (k : ℕ) : pairs k = List.replicate (2*k) plus := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega]
    simp [pairs, ih, List.replicate_succ]

def sgn (k : ℕ) : ℂ := (-1 : ℂ)^k

theorem sgn_succ (k : ℕ) : sgn (k+1) = -sgn k := by
  simp [sgn, pow_succ]

theorem sgn_sq (k : ℕ) : sgn k * sgn k = 1 := by
  unfold sgn
  rw [← mul_pow]
  norm_num

theorem sgn_odd (k : ℕ) (h : k % 2 = 1) : sgn k = -1 := by
  have hk : k = 2*(k/2)+1 := by omega
  unfold sgn
  rw [hk, pow_add, pow_mul]
  norm_num

/-- Moving a zero right past k plus pairs contributes exactly (-1)^k. -/
theorem transport_right {g : Word → ℂ} (Z : ZeroRules g) (k : ℕ) (u v : Word) :
    g (u ++ [zero] ++ pairs k ++ v) = sgn k * g (u ++ pairs k ++ [zero] ++ v) := by
  induction k generalizing u with
  | zero => simp [pairs, sgn]
  | succ k ih =>
    calc
      g (u ++ [zero] ++ pairs (k+1) ++ v)
          = g (u ++ [zero,plus,plus] ++ (pairs k ++ v)) := by
              simp [pairs, List.append_assoc]
      _ = -g ((u ++ [plus,plus]) ++ [zero] ++ pairs k ++ v) := by
              simpa [List.append_assoc] using Z.zpp u (pairs k ++ v)
      _ = -(sgn k * g ((u ++ [plus,plus]) ++ pairs k ++ [zero] ++ v)) := by
              rw [ih (u ++ [plus,plus])]
      _ = sgn (k+1) * g (u ++ pairs (k+1) ++ [zero] ++ v) := by
              simp [sgn_succ, pairs, List.append_assoc]

theorem transport_left {g : Word → ℂ} (Z : ZeroRules g) (k : ℕ) (u v : Word) :
    g (u ++ pairs k ++ [zero] ++ v) = sgn k * g (u ++ [zero] ++ pairs k ++ v) := by
  rw [transport_right Z k u v, ← mul_assoc, sgn_sq, one_mul]

/-- Cut compatibility of cyclic amplitudes.  The local rules can be
    stated on all words by extending length-N amplitudes by zero. -/
structure CyclicCuts (N : ℕ) (f : ℕ → Word → ℂ) : Prop where
  rotate (j : ℕ) (a b : Word) (h : (a ++ b).length = N) :
    f j (a ++ b) = f (j + a.length) (b ++ a)
  rules (j : ℕ) : Rules (f j)
  zeros (j : ℕ) : ZeroRules (f j)
  oneMinus (j : ℕ) : OneMinusRules (f j)
  pzz (j : ℕ) (u v : Word) :
    f j (u ++ [plus,zero,zero] ++ v) = f j (u ++ [zero,zero,plus] ++ v)

/-- A rewrite performed in a common rotated cut is a rewrite at the
    original cut.  Equal prefix lengths ensure the cut is identical. -/
theorem seam {N : ℕ} {f : ℕ → Word → ℂ} (C : CyclicCuts N f)
    (j : ℕ) (a b a' b' : Word) (c : ℂ)
    (h : (a ++ b).length = N) (h' : (a' ++ b').length = N)
    (ha : a.length = a'.length)
    (e : f (j+a.length) (b ++ a) = c * f (j+a.length) (b' ++ a')) :
    f j (a ++ b) = c * f j (a' ++ b') := by
  rw [C.rotate j a b h, C.rotate j a' b' h', ← ha]
  exact e

/-- First two seam moves in §2.3, with the initial zero at the cut.
    Total length is 2k+4, k ≥ 0. -/
theorem single_zero_seam_start {f : ℕ → Word → ℂ} (k j : ℕ)
    (C : CyclicCuts (2*k+4) f) :
    f j ([zero,plus] ++ pairs k ++ [plus,minus]) =
      -f j ([plus,zero] ++ pairs k ++ [plus,minus]) := by
  have h := seam C j ([zero,plus] ++ pairs k ++ [plus]) [minus]
    ([plus,zero] ++ pairs k ++ [plus]) [minus] (-1)
    (by simp <;> omega) (by simp <;> omega) (by simp)
  have e (i : ℕ) :
      f i ([minus,zero,plus] ++ pairs k ++ [plus]) =
        (-1 : ℂ) * f i ([minus,plus,zero] ++ pairs k ++ [plus]) := by
    have e1 := (C.rules i).mz [] ([plus] ++ pairs k ++ [plus])
    have e2 := (C.rules i).mpz [] (pairs k ++ [plus])
    calc
      f i ([minus,zero,plus] ++ pairs k ++ [plus])
          = -f i ([zero,minus,plus] ++ pairs k ++ [plus]) := by
            simpa [List.append_assoc] using e1
      _ = (-1 : ℂ) * f i ([minus,plus,zero] ++ pairs k ++ [plus]) := by
            rw [show f i ([zero,minus,plus] ++ pairs k ++ [plus]) =
                 f i ([minus,plus,zero] ++ pairs k ++ [plus]) by
                   simpa [List.append_assoc] using e2.symm]
            simp
  have h' := h (by simpa [List.append_assoc] using e (j + ([zero,plus] ++ pairs k ++ [plus]).length))
  simpa [List.append_assoc] using h'

/-- §2.3: two paths have opposite signs. The length is any even L≥4,
    parametrized as L=2k+4. First take the cut at the single zero. -/
theorem single_minus_single_zero_at_zero {f : ℕ → Word → ℂ} (k j : ℕ)
    (C : CyclicCuts (2*k+4) f) :
    f j ([zero] ++ pairs (k+1) ++ [minus]) = 0 := by
  have hI : f j ([zero] ++ pairs (k+1) ++ [minus]) =
      -sgn k * f j (pairs (k+1) ++ [zero,minus]) := by
    simpa [sgn_succ, List.append_assoc] using
      transport_right (C.zeros j) (k+1) [] [minus]
  have hII : f j ([zero] ++ pairs (k+1) ++ [minus]) =
      sgn k * f j (pairs (k+1) ++ [zero,minus]) := by
    calc
      f j ([zero] ++ pairs (k+1) ++ [minus]) =
          f j ([zero,plus] ++ pairs k ++ [plus,minus]) := by
            rw [pairs_succ_middle] <;> simp [List.append_assoc]
      _ = -f j ([plus,zero] ++ pairs k ++ [plus,minus]) := single_zero_seam_start k j C
      _ = -(sgn k * f j ([plus] ++ pairs k ++ [zero,plus,minus])) := by
            have e := transport_right (C.zeros j) k [plus] [plus,minus]
            rw [show f j ([plus,zero] ++ pairs k ++ [plus,minus]) =
                sgn k * f j ([plus] ++ pairs k ++ [zero,plus,minus]) by
                  simpa [List.append_assoc] using e]
      _ = -(sgn k * f j ([plus] ++ pairs k ++ [plus,minus,zero])) := by
            have e := (C.oneMinus j).zpm ([plus] ++ pairs k) []
            simp only [List.append_nil] at e
            rw [e]
      _ = sgn k * f j (pairs (k+1) ++ [zero,minus]) := by
            have e := (C.rules j).mz ([plus] ++ pairs k ++ [plus]) []
            have e' : f j ([plus] ++ pairs k ++ [plus,minus,zero]) =
                 -f j (pairs (k+1) ++ [zero,minus]) := by
              rw [pairs_succ_middle]
              simpa [List.append_assoc] using e
            rw [e'] <;> ring
  have h : 2 * f j ([zero] ++ pairs (k+1) ++ [minus]) = 0 := by
    linear_combination hI + hII
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

/-- §2.3 in the canonical cut +^(2k+2) - 0. -/
theorem even_plus_one_zero_vanish {f : ℕ → Word → ℂ} (k j : ℕ)
    (C : CyclicCuts (2*k+4) f) :
    f j (pairs (k+1) ++ [minus,zero]) = 0 := by
  have e := C.rotate j (pairs (k+1) ++ [minus]) [zero] (by simp <;> omega)
  rw [show pairs (k+1) ++ [minus,zero] = (pairs (k+1) ++ [minus]) ++ [zero] by simp [List.append_assoc], e]
  simpa [List.append_assoc] using single_minus_single_zero_at_zero k
    (j + (pairs (k+1) ++ [minus]).length) C

/-- Last seam move of the adjacent-zero cycle in §2.4. -/
theorem adjacent_zero_seam {f : ℕ → Word → ℂ} (k j : ℕ)
    (C : CyclicCuts (2*k+4) f) :
    f j ([zero] ++ pairs (k+1) ++ [zero]) =
      f j (pairs (k+1) ++ [zero,zero]) := by
  have e := seam C j ([zero,plus] ++ pairs k) [plus,zero]
    ([plus,plus] ++ pairs k) [zero,zero] 1
    (by simp <;> omega) (by simp <;> omega) (by simp)
    (by simpa [List.append_assoc] using C.pzz (j+([zero,plus] ++ pairs k).length) [] ([plus] ++ pairs k))
  calc
    f j ([zero] ++ pairs (k+1) ++ [zero]) =
        f j (([zero,plus] ++ pairs k) ++ [plus,zero]) := by
          rw [pairs_succ_middle] <;> simp [List.append_assoc]
    _ = f j (pairs (k+1) ++ [zero,zero]) := by simpa [pairs, List.append_assoc] using e

/-- §2.4, L ≡ 0 (mod 4). The adjacent-zero configuration vanishes.
    k+1 counts the pairs, hence must be odd. -/
theorem adjacent_zero_vanish {f : ℕ → Word → ℂ} (k j : ℕ)
    (C : CyclicCuts (2*k+4) f) (hk : (k+1)%2 = 1) :
    f j (pairs (k+1) ++ [zero,zero]) = 0 := by
  have e : f j (pairs (k+1) ++ [zero,zero]) =
      sgn (k+1) * f j ([zero] ++ pairs (k+1) ++ [zero]) := by
    simpa [List.append_assoc] using transport_left (C.zeros j) (k+1) [] [zero]
  rw [adjacent_zero_seam k j C, sgn_odd (k+1) hk, neg_one_mul] at e
  have h : 2 * f j (pairs (k+1) ++ [zero,zero]) = 0 := by linear_combination e
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

/-- The two final moves of the gapped-zero cycle in §2.4. -/
theorem gapped_zero_seam {f : ℕ → Word → ℂ} (k j : ℕ)
    (C : CyclicCuts (2*k+6) f) :
    f j ([plus,zero] ++ pairs (k+1) ++ [plus,zero]) =
      f j ([plus] ++ pairs (k+1) ++ [zero,plus,zero]) := by
  have e1 : f j ([plus,zero] ++ pairs k ++ [plus,plus,plus,zero]) =
      -f j ([plus,zero] ++ pairs k ++ [plus,zero,plus,plus]) := by
    have e := (C.zeros j).zpp ([plus,zero] ++ pairs k ++ [plus]) []
    simp only [List.append_nil] at e
    have e' : f j ([plus,zero] ++ pairs k ++ [plus,zero,plus,plus]) =
      -f j ([plus,zero] ++ pairs k ++ [plus,plus,plus,zero]) := by
        simpa [List.append_assoc] using e
    rw [e'] <;> simp
  have e2 := seam C j ([plus,zero] ++ pairs k ++ [plus,zero,plus]) [plus]
    ([plus,plus] ++ pairs k ++ [plus,zero,plus]) [zero] (-1)
    (by simp <;> omega) (by simp <;> omega) (by simp)
    (by
      have e := (C.zeros (j+([plus,zero] ++ pairs k ++ [plus,zero,plus]).length)).zpp [] (pairs k ++ [plus,zero,plus])
      have e' : f (j+([plus,zero] ++ pairs k ++ [plus,zero,plus]).length)
          ([zero,plus,plus] ++ pairs k ++ [plus,zero,plus]) =
          -f (j+([plus,zero] ++ pairs k ++ [plus,zero,plus]).length)
          ([plus,plus,zero] ++ pairs k ++ [plus,zero,plus]) := by
            simpa [List.append_assoc] using e
      have e'' : f (j+([plus,zero] ++ pairs k ++ [plus,zero,plus]).length)
          ([plus,plus,zero] ++ pairs k ++ [plus,zero,plus]) =
          (-1 : ℂ) * f (j+([plus,zero] ++ pairs k ++ [plus,zero,plus]).length)
          ([zero,plus,plus] ++ pairs k ++ [plus,zero,plus]) := by
            rw [e'] <;> simp
      simpa [List.append_assoc] using e'')
  calc
    f j ([plus,zero] ++ pairs (k+1) ++ [plus,zero]) =
        f j ([plus,zero] ++ pairs k ++ [plus,plus,plus,zero]) := by
          rw [pairs_succ_right] <;> simp [List.append_assoc]
    _ = -f j ([plus,zero] ++ pairs k ++ [plus,zero,plus,plus]) := e1
    _ = f j ([plus] ++ pairs (k+1) ++ [zero,plus,zero]) := by
          rw [pairs_succ_middle]
          have e' : f j ([plus,zero] ++ pairs k ++ [plus,zero,plus,plus]) =
              -f j ([plus,plus] ++ pairs k ++ [plus,zero,plus,zero]) := by
                simpa [List.append_assoc] using e2
          rw [e'] <;> simp [List.append_assoc]

/-- §2.4, L ≡ 2 (mod 4), L≥6. The gapped-zero configuration vanishes. -/
theorem gapped_zero_vanish {f : ℕ → Word → ℂ} (k j : ℕ)
    (C : CyclicCuts (2*k+6) f) (hk : (k+1)%2 = 1) :
    f j ([plus] ++ pairs (k+1) ++ [zero,plus,zero]) = 0 := by
  have e : f j ([plus] ++ pairs (k+1) ++ [zero,plus,zero]) =
      sgn (k+1) * f j ([plus,zero] ++ pairs (k+1) ++ [plus,zero]) := by
    simpa [List.append_assoc] using transport_left (C.zeros j) (k+1) [plus] [plus,zero]
  rw [gapped_zero_seam k j C, sgn_odd (k+1) hk, neg_one_mul] at e
  have h : 2 * f j ([plus] ++ pairs (k+1) ++ [zero,plus,zero]) = 0 := by linear_combination e
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

/-- The top single-minus representative at cut j has weight L-2. -/
def top (f : ℕ → Word → ℂ) (k j : ℕ) : ℂ :=
  f j ([plus] ++ pairs k ++ [minus])

/-- Rotate one plus away from the front of the canonical representative. -/
theorem top_rotate_one {f : ℕ → Word → ℂ} (k j : ℕ)
    (C : CyclicCuts (2*k+2) f) :
    top f k j = f (j+1) (pairs k ++ [minus,plus]) := by
  unfold top
  simpa [List.append_assoc] using C.rotate j [plus] (pairs k ++ [minus]) (by simp <;> omega)

/-- The two-step shift is independent of the chain-length congruence. -/
theorem top_shift_two {f : ℕ → Word → ℂ} (k j : ℕ)
    (C : CyclicCuts (2*k+4) f) :
    top f (k+1) j = top f (k+1) (j+2) := by
  have e := C.rotate j [plus,plus] ([plus] ++ pairs k ++ [minus]) (by simp <;> omega)
  calc
    top f (k+1) j = f (j+2) ([plus] ++ pairs k ++ [minus,plus,plus]) := by
      simpa [top, pairs, List.append_assoc] using e
    _ = top f (k+1) (j+2) := by
      unfold top
      rw [pairs_succ_right]
      simpa [List.append_assoc] using (C.rules (j+2)).mpp ([plus] ++ pairs k) []

/-- L ≡ 0 (mod 4): the two opposite-parity representatives sum to zero. -/
theorem top_next_neg {f : ℕ → Word → ℂ} (k j : ℕ)
    (C : CyclicCuts (2*k+4) f) (hk : (k+1)%2 = 1) :
    top f (k+1) (j+1) = -top f (k+1) j := by
  have C' : CyclicCuts (2*(k+1)+2) f := by
    simpa only [show 2*(k+1)+2 = 2*k+4 by omega] using C
  have e := (C.zeros (j+1)).zz (pairs (k+1)) []
  have z := adjacent_zero_vanish k (j+1) C hk
  have rot := top_rotate_one (k+1) j C'
  have h : f (j+1) (pairs (k+1) ++ [plus,minus]) + top f (k+1) j = 0 := by
    simp only [List.append_nil, z, mul_zero, add_zero] at e
    rw [rot]
    exact e
  have h' : top f (k+1) (j+1) + top f (k+1) j = 0 := by
    have hc : [plus] ++ pairs (k+1) ++ [minus] = pairs (k+1) ++ [plus,minus] := by
      rw [← pairs_plus_commute] <;> simp [List.append_assoc]
    simpa only [top, hc] using h
  linear_combination h'

/-- L ≡ 2 (mod 4): the two opposite-parity representatives are equal. -/
theorem top_next_pos {f : ℕ → Word → ℂ} (k j : ℕ)
    (C : CyclicCuts (2*k+6) f) (hk : (k+1)%2 = 1) :
    top f (k+2) (j+1) = top f (k+2) j := by
  have C' : CyclicCuts (2*(k+2)+2) f := by
    simpa only [show 2*(k+2)+2 = 2*k+6 by omega] using C
  have e := (C.zeros (j+1)).zpz ([plus] ++ pairs (k+1)) []
  have z := gapped_zero_vanish k (j+1) C hk
  have rot := top_rotate_one (k+2) j C'
  have a : f (j+1) (([plus] ++ pairs (k+1)) ++ [plus,plus,minus]) =
      top f (k+2) (j+1) := by
    unfold top
    rw [pairs_succ_right (k+1)]
    simp [List.append_assoc]
  have b : f (j+1) (([plus] ++ pairs (k+1)) ++ [plus,minus,plus]) = top f (k+2) j := by
    rw [rot, pairs_succ_middle (k+1)]
    simp [List.append_assoc]
  simp only [List.append_nil, z, mul_zero, zero_add, a, b] at e
  exact sub_eq_zero.mp e

/-- One top representative is sufficient in either length congruence.
    The length L=2*k+4 ranges over all even L≥4. -/
theorem top_determined {f : ℕ → Word → ℂ} (k : ℕ)
    (C : CyclicCuts (2*k+4) f) (h : top f (k+1) 0 = 0) (j : ℕ) :
    top f (k+1) j = 0 := by
  induction j with
  | zero => exact h
  | succ j ih =>
    by_cases hk : (k+1)%2 = 1
    · rw [top_next_neg k j C hk, ih, neg_zero]
    · obtain _ | t := k
      · omega
      · have ht : (t+1)%2 = 1 := by omega
        have C' : CyclicCuts (2*t+6) f := by
          simpa only [show 2*(t+1)+4 = 2*t+6 by omega] using C
        rw [top_next_pos t j C' ht, ih]

#print axioms even_plus_one_zero_vanish
#print axioms adjacent_zero_vanish
#print axioms gapped_zero_vanish
#print axioms top_shift_two
#print axioms top_next_neg
#print axioms top_next_pos
#print axioms top_determined

end PeriodicSeam
end PC3072WordReduction
end

-- PeriodicRepresentatives.lean
section
namespace PC3072WordReduction
open Letter
namespace PeriodicSeam

/-! PERIODIC_SOLUTION.md §§2.1–2.2. Independent of the official definitions.
The input CyclicCuts is exactly the interface used by PeriodicSeam.
-/

/-- The canonical representative used in the word-reduction proof. -/
def representative (f : ℕ → Word → ℂ) (p z j : ℕ) : ℂ :=
  f j (List.replicate p plus ++ minus :: List.replicate z zero)

private theorem odd_run (k : ℕ) :
    List.replicate (2*k+1) plus = pairs k ++ [plus] := by
  rw [pairs_plus_commute, pairs_replicate] <;> rfl

private theorem zeros_append_one (z : ℕ) :
    List.replicate z zero ++ [zero] = zero :: List.replicate z zero := by
  induction z with
  | zero => rfl
  | succ z ih => simp [List.replicate_succ, ih]

/-- §2.1, with p=2k+1 and z+1 zeros. Move the first zero left
    past the last plus and minus, and then across k plus pairs. -/
theorem odd_positive_step_aux {f : ℕ → Word → ℂ} (k z j : ℕ)
    (C : CyclicCuts (2*k+z+3) f) :
    f j (pairs k ++ [plus,minus,zero] ++ List.replicate z zero) =
      sgn k * f (j+1) (pairs k ++ [plus,minus,zero] ++ List.replicate z zero) := by
  let v : Word := [plus,minus] ++ List.replicate z zero
  have e1 : f j (pairs k ++ [plus,minus,zero] ++ List.replicate z zero) =
      f j (pairs k ++ [zero] ++ v) := by
    simpa [v, List.append_assoc] using
      ((C.oneMinus j).zpm (pairs k) (List.replicate z zero)).symm
  have e2 : f j (pairs k ++ [zero] ++ v) =
      sgn k * f j ([zero] ++ pairs k ++ v) := by
    simpa [List.append_assoc] using transport_left (C.zeros j) k [] v
  have e3 := C.rotate j [zero] (pairs k ++ v) (by simp [v] <;> omega)
  calc
    _ = f j (pairs k ++ [zero] ++ v) := e1
    _ = sgn k * f j ([zero] ++ pairs k ++ v) := e2
    _ = sgn k * f (j+1) (pairs k ++ [plus,minus,zero] ++ List.replicate z zero) := by
      rw [show [zero] ++ pairs k ++ v = [zero] ++ (pairs k ++ v) by simp [List.append_assoc], e3]
      -- Rotating the leading zero to the end restores the canonical word.
      -- The remaining zeros and the moved zero are identical.
      simp [v, List.append_assoc, zeros_append_one]

/-- Move a minus right past k pairs, until it meets a second minus.
    The entire original amplitude vanishes, for arbitrary outside context. -/
theorem minus_pairs_adjacent_vanish {g : Word → ℂ} (R : Rules g)
    (k : ℕ) (u v : Word) :
    g (u ++ [minus] ++ pairs k ++ [minus] ++ v) = 0 := by
  induction k generalizing u with
  | zero => simpa [pairs, List.append_assoc] using R.mm u v
  | succ k ih =>
    have e := R.mpp u (pairs k ++ [minus] ++ v)
    calc
      _ = g ((u ++ [plus,plus]) ++ [minus] ++ pairs k ++ [minus] ++ v) := by
        simpa [pairs, List.append_assoc] using e
      _ = 0 := ih (u ++ [plus,plus])

/-- Before crossing the pairs, the same minus can cross any zero run.
    No extra local constraints beyond Rules are required. -/
theorem minus_zeros_pairs_vanish {g : Word → ℂ} (R : Rules g)
    (z k : ℕ) (u v : Word) :
    g (u ++ [minus] ++ List.replicate z zero ++ pairs k ++ [minus] ++ v) = 0 := by
  induction z generalizing u with
  | zero => simpa using minus_pairs_adjacent_vanish R k u v
  | succ z ih =>
    have e := R.mz u (List.replicate z zero ++ pairs k ++ [minus] ++ v)
    calc
      _ = -g ((u ++ [zero]) ++ [minus] ++ List.replicate z zero ++ pairs k ++ [minus] ++ v) := by
        simpa [List.replicate_succ, List.append_assoc] using e
      _ = 0 := by rw [ih (u ++ [zero]), neg_zero]

/-- §2.2, with p=2k and z+2 zeros. The two-minus word is rotated
    to the second minus, so the remaining moves are ordinary linear
    word moves. This avoids a second seam-transport induction. -/
theorem even_at_least_two_aux {f : ℕ → Word → ℂ} (k z j : ℕ)
    (C : CyclicCuts (2*k+z+3) f) :
    f j (pairs k ++ [minus,zero,zero] ++ List.replicate z zero) = 0 := by
  let v : Word := List.replicate z zero
  let a : Word := pairs k ++ [minus,plus]
  let b : Word := [minus] ++ v
  have hr := C.rotate j a b (by simp [a,b,v] <;> omega)
  have hz : f (j+a.length) (b ++ a) = 0 := by
    simpa [a,b,v,List.append_assoc] using
      minus_zeros_pairs_vanish (C.rules (j+a.length)) z k [] [plus]
  have htwo : f j (a ++ b) = 0 := hr.trans hz
  have htwo' : f j (pairs k ++ [minus,plus,minus] ++ v) = 0 := by
    simpa [a,b,List.append_assoc] using htwo
  have e1 := (C.rules j).mpm (pairs k) v
  rw [htwo'] at e1
  have hm : f j (pairs k ++ [zero,minus,zero] ++ v) = 0 := by
    have h : 2 * f j (pairs k ++ [zero,minus,zero] ++ v) = 0 := e1.symm
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have e2 := (C.rules j).mz (pairs k) (zero :: v)
  calc
    _ = -f j (pairs k ++ [zero,minus,zero] ++ v) := by
      simpa [v,List.append_assoc] using e2
    _ = 0 := by rw [hm, neg_zero]

/-- §2.1 in the original canonical notation. No length parity assumption
    is necessary: hence this holds for every allowed even chain length. -/
theorem odd_plus_positive_zeros_step {N : ℕ} {f : ℕ → Word → ℂ}
    (C : CyclicCuts N f) (p z j : ℕ) (hp : p % 2 = 1) (hz : 0 < z)
    (hN : p+z+1 = N) :
    representative f p z j = sgn (p/2) * representative f p z (j+1) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = 2*k+1 := ⟨p/2, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, z = t+1 := ⟨z-1, by omega⟩
  have hlen : N = 2*k+t+3 := by omega
  have C' : CyclicCuts (2*k+t+3) f := hlen ▸ C
  have hk : (2*k+1)/2 = k := by omega
  rw [hk]
  unfold representative
  rw [odd_run k]
  simpa [List.replicate_succ, List.append_assoc] using
    odd_positive_step_aux k t j C'

/-- The exact cut dependence, not merely vanishing propagation. -/
theorem odd_plus_positive_zeros_determined {N : ℕ} {f : ℕ → Word → ℂ}
    (C : CyclicCuts N f) (p z : ℕ) (hp : p % 2 = 1) (hz : 0 < z)
    (hN : p+z+1 = N) (j : ℕ) :
    representative f p z j = (sgn (p/2))^j * representative f p z 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e := odd_plus_positive_zeros_step C p z j hp hz hN
    calc
      representative f p z (j+1) =
          sgn (p/2) * (sgn (p/2) * representative f p z (j+1)) := by
            rw [← mul_assoc, sgn_sq, one_mul]
      _ = sgn (p/2) * representative f p z j := by rw [← e]
      _ = (sgn (p/2))^(j+1) * representative f p z 0 := by
            rw [ih, pow_succ', mul_assoc]

/-- Form used by the injectivity argument in the periodic kernel proof. -/
theorem odd_plus_positive_zeros_vanish {N : ℕ} {f : ℕ → Word → ℂ}
    (C : CyclicCuts N f) (p z : ℕ) (hp : p % 2 = 1) (hz : 0 < z)
    (hN : p+z+1 = N) (h0 : representative f p z 0 = 0) (j : ℕ) :
    representative f p z j = 0 := by
  rw [odd_plus_positive_zeros_determined C p z hp hz hN j, h0, mul_zero]

/-- §2.2 in the original canonical notation. Includes p=0. -/
theorem even_plus_at_least_two_zeros_vanish {N : ℕ} {f : ℕ → Word → ℂ}
    (C : CyclicCuts N f) (p z j : ℕ) (hp : p % 2 = 0) (hz : 2 ≤ z)
    (hN : p+z+1 = N) : representative f p z j = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = 2*k := ⟨p/2, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, z = t+2 := ⟨z-2, by omega⟩
  have hlen : N = 2*k+t+3 := by omega
  have C' : CyclicCuts (2*k+t+3) f := hlen ▸ C
  unfold representative
  rw [← pairs_replicate k]
  simpa [List.replicate_succ, List.append_assoc] using
    even_at_least_two_aux k t j C'

#print axioms odd_plus_positive_zeros_step
#print axioms odd_plus_positive_zeros_determined
#print axioms odd_plus_positive_zeros_vanish
#print axioms even_plus_at_least_two_zeros_vanish

end PeriodicSeam
end PC3072WordReduction
end

-- OfficialCutGeometry.lean
section
open PC003072
open scoped Matrix
namespace PC3072OfficialBridge
open PC3072BlockTensor PC3072CyclicGeometry PC3072WordReduction
noncomputable section

def letterSpin : Letter ≃ Spin where
  toFun
    | .plus => .plus
    | .zero => .zero
    | .minus => .minus
  invFun
    | .plus => .plus
    | .zero => .zero
    | .minus => .minus
  left_inv a := by cases a <;> rfl
  right_inv a := by cases a <;> rfl

def tripleWord (s : Config 3) : Word := List.ofFn (letterSpin.symm ∘ s)

@[simp] theorem tripleWord_length (s : Config 3) : (tripleWord s).length = 3 := by
  simp [tripleWord]

def cutSite {n : ℕ} (hn : 0 < n) (j : ℕ) : Fin n := ⟨j % n, Nat.mod_lt _ hn⟩

def cutConfig {n : ℕ} (j : ℕ) (w : Word) (h : w.length = n) : Config n :=
  fun i => letterSpin (readSite j w h i)

/-- Amplitudes, extended by zero on words of the wrong size. -/
def cutAmp {n : ℕ} (v : Config n → ℂ) (j : ℕ) (w : Word) : ℂ :=
  if h : w.length = n then v (cutConfig j w h) else 0

theorem cutAmp_rotate {n : ℕ} (v : Config n → ℂ) (j : ℕ) (a b : Word) :
    cutAmp v j (a ++ b) = cutAmp v (j + a.length) (b ++ a) := by
  by_cases h : (a ++ b).length = n
  · have h' : (b ++ a).length = n := by simpa [Nat.add_comm] using h
    rw [cutAmp, dif_pos h, cutAmp, dif_pos h']
    congr 1
    funext i
    unfold cutConfig
    rw [readSite_append_cut]
  · have h' : ¬ (b ++ a).length = n := by simpa [Nat.add_comm] using h
    simp only [cutAmp, dif_neg h, dif_neg h']

theorem cutBlockSite {n : ℕ} (hn : 0 < n) (j : ℕ) (k : Fin 3) (hk : k.val < n) :
    blockSite (cutSite hn j) k = position j ⟨k.val,hk⟩ :=
  Fin.ext (Nat.mod_add_mod _ _ _)

theorem front_loc {n : ℕ} (hn : 3 ≤ n) (j : ℕ) (s : Config 3) (w : Word)
    (h : (tripleWord s ++ w).length = n) (k : Fin 3) :
    cutConfig j (tripleWord s ++ w) h (blockSite (cutSite (by omega) j) k) = s k := by
  rw [cutBlockSite _ _ _ (by omega : k.val < n)]
  have hk : k.val < (tripleWord s).length := by simp
  unfold cutConfig
  rw [readSite_front j (tripleWord s) w h (⟨k.val,hk⟩ : Fin (tripleWord s).length)]
  fin_cases k <;> simp [tripleWord, List.get_eq_getElem]

theorem front_outside {n : ℕ} (hn : 3 ≤ n) (j : ℕ) (s t : Config 3) (w : Word)
    (hs : (tripleWord s ++ w).length = n) (ht : (tripleWord t ++ w).length = n)
    (i : Outside (k := 3) (cutSite (by omega : 0 < n) j)) :
    cutConfig j (tripleWord s ++ w) hs i.val =
      cutConfig j (tripleWord t ++ w) ht i.val := by
  unfold cutConfig
  apply congrArg letterSpin
  apply readSite_same_exterior j (tripleWord s) (tripleWord t) w hs ht i.val
  intro k hk he
  have hk' : k.val < 3 := by simpa using hk
  have hsite : blockSite (cutSite (by omega : 0 < n) j) (⟨k.val,hk'⟩ : Fin 3) = position j k :=
    cutBlockSite _ _ _ k.isLt
  exact i.property ⟨⟨k.val,hk'⟩, hsite.trans he.symm⟩

theorem front_fiber {n : ℕ} (hn : 3 ≤ n) (j : ℕ) (v : Config n → ℂ)
    (w : Word) (hw : 3 + w.length = n) :
    ∃ o : Outside (k := 3) (cutSite (by omega : 0 < n) j) → Spin,
      ∀ s : Config 3,
        fiber (cutSite (by omega : 0 < n) j) hn v o s =
          cutAmp v j (tripleWord s ++ w) := by
  let st : Config 3 := fun _ => .plus
  let et := coord (k := 3) (cutSite (by omega : 0 < n) j) hn
  let ht : (tripleWord st ++ w).length = n := by simpa using hw
  let o : Outside (k := 3) (cutSite (by omega : 0 < n) j) → Spin :=
    fun i => cutConfig j (tripleWord st ++ w) ht i.val
  refine ⟨o, ?_⟩
  intro s
  have hs : (tripleWord s ++ w).length = n := by simpa using hw
  let y := cutConfig j (tripleWord s ++ w) hs
  have he : et y = (s,o) := by
    apply Prod.ext
    · funext k
      exact front_loc hn j s w hs k
    · funext i
      exact front_outside hn j s st w hs ht i
  have hy : et.symm (s,o) = y := et.symm_apply_eq.mpr he.symm
  rw [cutAmp, dif_pos hs]
  exact congrArg v hy

/-- All the explicit official tests in word coordinates at a movable cut. -/
theorem official_front_cut_tests {n : ℕ} (hn : 3 ≤ n) (v : Config n → ℂ)
    (hv : ∀ j : Fin n, embedBlock j bulkProjector *ᵥ v = 0)
    (j : ℕ) (w : Word) (i : Fin 25) :
    ((testPattern i).map fun (s,c) => (c : ℂ) * cutAmp v j (tripleWord s ++ w)).sum = 0 := by
  by_cases hw : 3 + w.length = n
  · obtain ⟨o,ho⟩ := front_fiber hn j v w hw
    have e := official_bulk_pattern _ hn v (hv _) o i
    simp_rw [ho] at e
    exact e
  · simp [cutAmp, hw]

#print axioms cutAmp_rotate
#print axioms official_front_cut_tests
end
end PC3072OfficialBridge
end

-- MPSCutTrace.lean
section
open PC3072WordReduction
open scoped Matrix

namespace PC3072IntegerMPS

theorem phaseAfter_add (phase : Bool) (a b : ℕ) :
    phaseAfter (phaseAfter phase a) b = phaseAfter phase (a+b) := by
  induction a generalizing phase with
  | zero => simp [phaseAfter]
  | succ a ih =>
    rw [show a+1+b = (a+b)+1 by omega]
    exact ih (!phase)

theorem phaseAfter_even (phase : Bool) (k : ℕ) : phaseAfter phase (2*k) = phase := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+2 by omega, ← phaseAfter_add, ih]
    cases phase <;> rfl

/-- A trace does not change when the origin and its alternating phase move
together. Even length is used to match the phase after passing the seam. -/
theorem trace_word_cut (phase : Bool) (u v : Word) (h : Even (u ++ v).length) :
    Matrix.trace (wordProduct phase (u ++ v)) =
      Matrix.trace (wordProduct (phaseAfter phase u.length) (v ++ u)) := by
  have hp : phaseAfter (phaseAfter phase u.length) v.length = phase := by
    rw [phaseAfter_add]
    obtain ⟨k,hk⟩ := h
    have e : u.length + v.length = 2*k := by simp at hk; omega
    rw [e, phaseAfter_even]
  rw [wordProduct_append, wordProduct_append, hp, Matrix.trace_mul_comm]

/-- Exterior coefficients for a fixed trace pairing, in the verified row order. -/
def exteriorCoeffs (X : Mat) : Fin 4 → ℤ :=
  ![X 0 0, X 1 0, X 0 1, X 1 1]

theorem trace_pairing (T X : Mat) :
    Matrix.trace (T * X) = ∑ j : Fin 4, flatten T j * exteriorCoeffs X j := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_succ,
    flatten, exteriorCoeffs]
  ring

theorem trace_coherent_fiber (phase : Bool) (X : Mat) (i : Fin 27) :
    Matrix.trace (wordProduct phase (triple i) * X) = (W phase *ᵥ exteriorCoeffs X) i := by
  rw [trace_pairing]
  rfl

#print axioms trace_word_cut
#print axioms trace_coherent_fiber
end PC3072IntegerMPS
end

-- OfficialCoherentTrace.lean
section
open PC003072 Matrix
open scoped Matrix
namespace PC3072OfficialBridge
open PC3072BlockTensor PC3072CyclicGeometry PC3072WordReduction PC3072IntegerMPS
noncomputable section

def wordOfConfig {n : ℕ} (s : Config n) : Word :=
  List.ofFn (letterSpin.symm ∘ s)

def coherentTrace {n : ℕ} (s : Config n) : ℂ :=
  (Matrix.trace (wordProduct true (wordOfConfig s)) : ℤ)

theorem wordOf_cutConfig {n : ℕ} (j : ℕ) (w : Word) (h : w.length = n) :
    wordOfConfig (cutConfig j w h) = physical j w := by
  subst n
  apply List.ext_get
  · simp [wordOfConfig]
  · intro i hl hr
    simp [wordOfConfig, cutConfig, readSite, List.get_eq_getElem]

theorem trace_rotate_at (w : Word) (j : ℕ) (hj : j ≤ w.length)
    (he : Even w.length) :
    Matrix.trace (wordProduct true w) =
      Matrix.trace (wordProduct (phaseAfter true j) (w.rotate j)) := by
  have hl : (w.take j).length = j := by simp [Nat.min_eq_left hj]
  have hw : w.take j ++ w.drop j = w := List.take_append_drop j w
  have hrot : w.rotate j = w.drop j ++ w.take j := by
    calc
      w.rotate j = (w.take j ++ w.drop j).rotate j := congrArg (fun l : Word => l.rotate j) hw.symm
      _ = w.drop j ++ w.take j := by
        simpa only [hl] using List.rotate_append_length_eq (w.take j) (w.drop j)
  simpa only [hw, hl, ← hrot] using
    (trace_word_cut true (w.take j) (w.drop j) (hw.symm ▸ he))

theorem coherent_at_cut {n : ℕ} (he : Even n) (j : Fin n) (w : Word)
    (h : w.length = n) :
    coherentTrace (cutConfig j.val w h) =
      (Matrix.trace (wordProduct (phaseAfter true j.val) w) : ℤ) := by
  unfold coherentTrace
  rw [wordOf_cutConfig]
  exact congrArg (fun x : ℤ => (x : ℂ)) (by
    simpa only [physical_rotate] using
      (trace_rotate_at (physical j.val w) j.val
        (by simpa [h] using j.isLt.le) (by simpa [h] using he)))

theorem tripleWord_cert (s : Config 3) : tripleWord s = triple (certIndex s) := by
  have h (a b c : Spin) : tripleWord (![a,b,c] : Config 3) = triple (certIndex ![a,b,c]) := by
    cases a <;> cases b <;> cases c <;> decide
  have hs : (![s 0,s 1,s 2] : Config 3) = s := by
    funext i; fin_cases i <;> rfl
  simpa only [hs] using h (s 0) (s 1) (s 2)

theorem wordAtCut {n : ℕ} (j : ℕ) (s : Config n) :
    ∃ (w : Word) (h : w.length = n), cutConfig j w h = s := by
  let w := (wordOfConfig s).rotate j
  have h : w.length = n := by simp [w, wordOfConfig]
  refine ⟨w,h,?_⟩
  funext i
  have hp : physical j w = wordOfConfig s := rotate_physical _ _
  simp [cutConfig, readSite, List.get_eq_getElem, hp, wordOfConfig]

theorem tripleWord_at (s : Config 3) (i : Fin (tripleWord s).length) :
    (tripleWord s).get i = letterSpin.symm (s ⟨i.val, by simpa using i.isLt⟩) :=
  List.get_ofFn (letterSpin.symm ∘ s) i

theorem outside_cast_val {n k : ℕ} {a b : Fin n} (h : a = b)
    (i : Outside (k := k) a) : ((h ▸ i : Outside (k := k) b) : Fin n) = i.val := by
  subst b
  rfl

theorem scalarExterior {n : ℕ} (hn : 3 ≤ n) (j : Fin n)
    (o : Outside (k:=3) j → Spin) :
    ∃ w : Word, ∀ s : Config 3, ∃ h : (tripleWord s ++ w).length = n,
      (coord j hn).symm (s,o) = cutConfig j.val (tripleWord s ++ w) h := by
  let e := coord (k:=3) j hn
  let t : Config 3 := fun _ => .plus
  obtain ⟨u,hu,hmatch⟩ := wordAtCut j.val (e.symm (t,o))
  have htake : u.take 3 = tripleWord t := by
    apply List.ext_get
    · simp [hu, Nat.min_eq_left hn]
    · intro k h₁ h₂
      let i : Fin 3 := ⟨k, by simpa using h₂⟩
      have hb := cutBlockSite (by omega : 0 < n) j.val i (by have := i.isLt; omega)
      have jEq : cutSite (by omega : 0 < n) j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
      rw [jEq] at hb
      have hpos := readSite_position j.val u hu (⟨i.val, by have := i.isLt; omega⟩ : Fin n)
      have hx := congrFun hmatch (blockSite j i)
      change letterSpin (readSite j.val u hu (blockSite j i)) =
        (e.symm (t,o)) (blockSite j i) at hx
      rw [hb, hpos] at hx
      have ht : (e.symm (t,o)) (blockSite j i) = t i := by
        have ee := congrArg Prod.fst (e.apply_symm_apply (t,o))
        exact congrFun ee i
      rw [hb] at ht
      rw [ht] at hx
      have hy := congrArg letterSpin.symm hx
      rw [tripleWord_at]
      simpa only [List.get_eq_getElem, List.getElem_take, Equiv.symm_apply_apply,
        Function.comp_apply, i] using hy
  have hsplit : tripleWord t ++ u.drop 3 = u := by rw [← htake, List.take_append_drop]
  refine ⟨u.drop 3, ?_⟩
  intro s
  have ht : (tripleWord t ++ u.drop 3).length = n := hsplit ▸ hu
  have hs : (tripleWord s ++ u.drop 3).length = n := by
    simpa using ht
  have ht' : cutConfig j.val (tripleWord t ++ u.drop 3) ht = e.symm (t,o) := by
    exact (congrArg (fun p : {u : Word // u.length = n} => cutConfig j.val p.val p.property)
      (show (⟨tripleWord t ++ u.drop 3, ht⟩ : {u : Word // u.length = n}) = ⟨u, hu⟩ from
        Subtype.ext hsplit)).trans hmatch
  have jEq : cutSite (by omega : 0 < n) j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  refine ⟨hs, e.symm_apply_eq.mpr ?_⟩
  symm
  apply Prod.ext
  · funext k
    have h := front_loc hn j.val s (u.drop 3) hs k
    change cutConfig j.val (tripleWord s ++ u.drop 3) hs (blockSite j k) = s k
    simpa only [jEq] using h
  · funext i
    have h := front_outside hn j.val s t (u.drop 3) hs ht
    have hi := congrArg Prod.snd (e.apply_symm_apply (t,o))
    have out := congrFun hi i
    change (e.symm (t,o)) i.val = o i at out
    specialize h (jEq.symm ▸ i)
    rw [outside_cast_val jEq.symm i, ht', out] at h
    exact h

theorem coherent_fiber_official {n : ℕ} (hn : 3 ≤ n) (he : Even n)
    (j : Fin n) (o : Outside (k:=3) j → Spin) :
    WithLp.toLp 2 (fiber j hn coherentTrace o) ∈ tripleScarSpace := by
  obtain ⟨w,hw⟩ := scalarExterior hn j o
  let phase := phaseAfter true j.val
  let X := wordProduct (phaseAfter phase 3) w
  let A : Matrix (Fin 4) (Fin 1) ℤ := fun b _ => exteriorCoeffs X b
  have h : WithLp.toLp 2 (fiber j hn coherentTrace o) =
      physicalColumn (W phase * A) (0 : Fin 1) := by
    apply WithLp.ofLp_injective 2
    funext s
    obtain ⟨hs,heq⟩ := hw s
    change coherentTrace ((coord j hn).symm (s,o)) = (((W phase * A) (certIndex s) 0 : ℤ) : ℂ)
    rw [heq, coherent_at_cut he j _ hs, wordProduct_append, tripleWord_length, tripleWord_cert]
    change ((Matrix.trace (wordProduct phase (triple (certIndex s)) * X) : ℤ) : ℂ) = _
    rw [trace_coherent_fiber]
    rfl
  rw [h]
  exact coherent_combination_mem phase A 0

theorem official_bulk_of_all_fibers {n : ℕ} (hn : 3 ≤ n) (j : Fin n) (v : Config n → ℂ)
    (h : ∀ o, WithLp.toLp 2 (fiber j hn v o) ∈ tripleScarSpace) :
    embedBlock j bulkProjector *ᵥ v = 0 := by
  funext s
  let e := coord (k:=3) j hn
  have w := embedBlock_mulVec_fiber j hn bulkProjector v (e s).2 (e s).1
  change (embedBlock j bulkProjector *ᵥ v) (e.symm ((e s).1,(e s).2)) =
    (bulkProjector *ᵥ fiber j hn v (e s).2) (e s).1 at w
  rw [e.symm_apply_apply] at w
  rw [w]
  let p : State 3 := WithLp.toLp 2 (fiber j hn v (e s).2)
  have hproj : tripleScarSpaceᗮ.starProjection p = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff _).mpr (by simpa using h (e s).2)
  have hlin : bulkProjector.toEuclideanLin p = 0 := by
    simpa only [bulkProjector, projector, LinearEquiv.apply_symm_apply,
      ContinuousLinearMap.coe_coe] using hproj
  exact congrArg (fun t : State 3 => t.ofLp (e s).1) hlin

theorem periodic_coherent_annihilation {n : ℕ} (hn : 3 ≤ n) (he : Even n)
    (j : Fin n) : embedBlock j bulkProjector *ᵥ coherentTrace = 0 :=
  official_bulk_of_all_fibers hn j _ (coherent_fiber_official hn he j)

#print axioms periodic_coherent_annihilation
#print axioms coherent_at_cut
#print axioms scalarExterior
#print axioms coherent_fiber_official
end
end PC3072OfficialBridge
end

-- OfficialCyclicCuts.lean
section
open PC003072
open scoped Matrix
namespace PC3072OfficialBridge
open PC3072WordReduction PC3072WordReduction.Letter PC3072WordReduction.PeriodicSeam

@[simp] theorem tripleWord_vec (a b c : Spin) :
    tripleWord ![a,b,c] = [letterSpin.symm a, letterSpin.symm b, letterSpin.symm c] := by
  simp [tripleWord, List.ofFn_succ, Function.comp_def]

@[simp] theorem letterSpin_symm_minus : letterSpin.symm Spin.minus = minus := rfl
@[simp] theorem letterSpin_symm_zero : letterSpin.symm Spin.zero = zero := rfl
@[simp] theorem letterSpin_symm_plus : letterSpin.symm Spin.plus = plus := rfl

variable {n : ℕ} (hn : 3 ≤ n) (v : Config n → ℂ)
  (hv : ∀ j : Fin n, embedBlock j bulkProjector *ᵥ v = 0)

include hn hv in
private theorem pair_front (j : ℕ) (w : Word) :
    cutAmp v j ([minus,minus] ++ w) = 0 ∧
    cutAmp v j ([minus,zero] ++ w) = -cutAmp v j ([zero,minus] ++ w) ∧
    cutAmp v j ([plus,minus] ++ w) + cutAmp v j ([minus,plus] ++ w) +
      2 * cutAmp v j ([zero,zero] ++ w) = 0 := by
  rcases w with - | ⟨x,w⟩
  · have he : 2 ≠ n := by omega
    simp [cutAmp, he]
  · simp only [List.cons_append, List.nil_append]
    cases x
    · have e0 := official_front_cut_tests hn v hv j w 2
      have e1 := official_front_cut_tests hn v hv j w 8
      have e2 := official_front_cut_tests hn v hv j w 14
      simp [testPattern] at e0 e1 e2
      refine ⟨e0, ?_, ?_⟩
      · linear_combination e1
      · linear_combination e2
    · have e0 := official_front_cut_tests hn v hv j w 1
      have e1 := official_front_cut_tests hn v hv j w 7
      have e2 := official_front_cut_tests hn v hv j w 13
      simp [testPattern] at e0 e1 e2
      refine ⟨e0, ?_, ?_⟩
      · linear_combination e1
      · linear_combination e2
    · have e0 := official_front_cut_tests hn v hv j w 0
      have e1 := official_front_cut_tests hn v hv j w 6
      have e2 := official_front_cut_tests hn v hv j w 12
      simp [testPattern] at e0 e1 e2
      refine ⟨e0, ?_, ?_⟩
      · linear_combination e1
      · linear_combination e2

include hn hv in
private theorem triple_front (j : ℕ) (w : Word) :
    cutAmp v j ([minus,plus,plus] ++ w) = cutAmp v j ([plus,plus,minus] ++ w) ∧
    cutAmp v j ([minus,plus,zero] ++ w) = cutAmp v j ([zero,minus,plus] ++ w) ∧
    cutAmp v j ([minus,plus,minus] ++ w) = 2 * cutAmp v j ([zero,minus,zero] ++ w) ∧
    cutAmp v j ([zero,plus,plus] ++ w) = -cutAmp v j ([plus,plus,zero] ++ w) ∧
    2 * cutAmp v j ([zero,plus,zero] ++ w) + cutAmp v j ([plus,plus,minus] ++ w) -
      cutAmp v j ([plus,minus,plus] ++ w) = 0 ∧
    cutAmp v j ([zero,plus,minus] ++ w) = cutAmp v j ([plus,minus,zero] ++ w) ∧
    cutAmp v j ([plus,zero,zero] ++ w) = cutAmp v j ([zero,zero,plus] ++ w) := by
  have e18 := official_front_cut_tests hn v hv j w 18
  have e19 := official_front_cut_tests hn v hv j w 19
  have e20 := official_front_cut_tests hn v hv j w 20
  have e21 := official_front_cut_tests hn v hv j w 21
  have e22 := official_front_cut_tests hn v hv j w 22
  have e23 := official_front_cut_tests hn v hv j w 23
  have e24 := official_front_cut_tests hn v hv j w 24
  simp [testPattern] at e18 e19 e20 e21 e22 e23 e24
  simp only [List.cons_append, List.nil_append]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination -e19
  · linear_combination -e21
  · linear_combination e23
  · linear_combination e20
  · linear_combination e24
  · linear_combination e22
  · linear_combination -e18

private theorem cutAmp_context (j : ℕ) (u p w : Word) :
    cutAmp v j (u ++ p ++ w) = cutAmp v (j+u.length) (p ++ (w ++ u)) := by
  simpa only [List.append_assoc] using cutAmp_rotate v j u (p ++ w)

include hn hv in
/-- Physical ring amplitudes in the common kernel obey the verified
cut-coordinate interface. No spatial translation symmetry of the state is assumed. -/
theorem official_cyclicCuts : CyclicCuts n (cutAmp v) := by
  refine ⟨fun j a b _ => cutAmp_rotate v j a b, ?_, ?_, ?_, ?_⟩
  · intro j
    constructor
    · intro u w
      rw [cutAmp_context v j u]
      exact (pair_front hn v hv _ _).1
    · intro u w
      rw [cutAmp_context v j u, cutAmp_context v j u]
      exact (pair_front hn v hv _ _).2.1
    · intro u w
      rw [cutAmp_context v j u, cutAmp_context v j u]
      exact (triple_front hn v hv _ _).1
    · intro u w
      rw [cutAmp_context v j u, cutAmp_context v j u]
      exact (triple_front hn v hv _ _).2.1
    · intro u w
      rw [cutAmp_context v j u, cutAmp_context v j u]
      exact (triple_front hn v hv _ _).2.2.1
  · intro j
    constructor
    · intro u w
      rw [cutAmp_context v j u, cutAmp_context v j u]
      exact (triple_front hn v hv _ _).2.2.2.1
    · intro u w
      rw [cutAmp_context v j u, cutAmp_context v j u, cutAmp_context v j u]
      exact (pair_front hn v hv _ _).2.2
    · intro u w
      rw [cutAmp_context v j u, cutAmp_context v j u, cutAmp_context v j u]
      exact (triple_front hn v hv _ _).2.2.2.2.1
  · intro j
    constructor
    intro u w
    rw [cutAmp_context v j u, cutAmp_context v j u]
    exact (triple_front hn v hv _ _).2.2.2.2.2.1
  · intro j u w
    rw [cutAmp_context v j u, cutAmp_context v j u]
    exact (triple_front hn v hv _ _).2.2.2.2.2.2

#print axioms official_cyclicCuts
end PC3072OfficialBridge
end

-- PeriodicSingleZero.lean
section
namespace PC3072WordReduction.PeriodicSeam
open Letter

def singleZero (f : ℕ → Word → ℂ) (n j : ℕ) : ℂ :=
  f j (zero :: List.replicate (n-1) plus)

theorem singleZero_step {n : ℕ} {f : ℕ → Word → ℂ} (C : CyclicCuts n f) (hn : 3 ≤ n)
    (j : ℕ) : singleZero f n j = -singleZero f n (j+2) := by
  let a : Word := [plus,plus]
  let b : Word := zero :: List.replicate (n-3) plus
  have h : (a ++ b).length = n := by simp [a,b]; omega
  have e := (C.zeros j).zpp [] (List.replicate (n-3) plus)
  have hr := C.rotate j a b h
  have hrep : List.replicate (n-1) plus =
      plus :: plus :: List.replicate (n-3) plus := by
    rw [show n - 1 = (n - 3) + 1 + 1 by omega]
    rfl
  unfold singleZero
  rw [hrep]
  calc
    f j (zero :: plus :: plus :: List.replicate (n-3) plus) =
      -f j (a ++ b) := by simpa [a,b] using e
    _ = -f (j+2) (zero :: plus :: plus :: List.replicate (n-3) plus) := by
      rw [hr]
      have htail : List.replicate (n-3) plus ++ [plus,plus] =
          plus :: plus :: List.replicate (n-3) plus := by
        change List.replicate (n-3) plus ++ List.replicate 2 plus = _
        rw [← List.replicate_add]
        rfl
      simp [a,b,htail]

theorem singleZero_iter {n : ℕ} {f : ℕ → Word → ℂ} (C : CyclicCuts n f) (hn : 3 ≤ n)
    (j k : ℕ) :
    singleZero f n (j+2*k) = (-1 : ℂ)^k * singleZero f n j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show j+2*(k+1) = (j+2*k)+2 by omega]
    have e := singleZero_step C hn (j + 2*k)
    rw [ih] at e
    rw [pow_succ]
    linear_combination e

theorem singleZero_vanish_even_half_odd {n : ℕ} {f : ℕ → Word → ℂ}
    (C : CyclicCuts n f) (hn : 3 ≤ n) {k : ℕ} (hlen : n = 2*k) (hk : k%2 = 1)
    (hper : ∀ j, singleZero f n (j+n) = singleZero f n j) (j : ℕ) :
    singleZero f n j = 0 := by
  have e := singleZero_iter C hn j k
  change singleZero f n (j+2*k) = sgn k * singleZero f n j at e
  rw [← hlen, hper, sgn_odd _ hk] at e
  linear_combination e / 2

theorem singleZero_determined_by_parities {n : ℕ} {f : ℕ → Word → ℂ}
    (C : CyclicCuts n f) (hn : 3 ≤ n)
    (h0 : singleZero f n 0 = 0) (h1 : singleZero f n 1 = 0) (j : ℕ) :
    singleZero f n j = 0 := by
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · rw [show j = 0 + 2*(j/2) by omega, singleZero_iter C hn, h0, mul_zero]
  · rw [show j = 1 + 2*(j/2) by omega, singleZero_iter C hn, h1, mul_zero]

#print axioms singleZero_step
#print axioms singleZero_vanish_even_half_odd
#print axioms singleZero_determined_by_parities
end PC3072WordReduction.PeriodicSeam
end

-- PeriodicWordReduction.lean
section
namespace PC3072WordReduction
open Letter

/-!
Development patch for WordReduction.lean.  This is a source-level draft;
it has not been compiled in the collaboration thread's environment.
No additional axioms or unfinished proof placeholders are used.
-/

/-- A one-minus word whose suffix is already all zero is determined by
    words `+^p - 0^z`. Unlike one_minus_left_sort, the base here has only
    two natural-number parameters. On a ring cut immediately after the
    unique minus, the initial zero suffix is empty. -/
theorem one_minus_left_sort_zeros {f : Word → ℂ}
    (R : Rules f) (Z : ZeroRules f) (S : OneMinusRules f) (N : ℕ)
    (base : ∀ p z : ℕ,
      (List.replicate p plus ++ minus :: List.replicate z zero).length = N →
      f (List.replicate p plus ++ minus :: List.replicate z zero) = 0)
    (u : Word) (z : ℕ) (hu : minus ∉ u)
    (hl : (u ++ minus :: List.replicate z zero).length = N) :
    f (u ++ minus :: List.replicate z zero) = 0 := by
  generalize he : u.count zero = k
  induction k using Nat.strongRecOn generalizing u z with
  | ind k ih =>
    by_cases hz : zero ∈ u
    · obtain ⟨a,b,hb,rfl⟩ := last_zero u hz
      have ham : minus ∉ a := by
        intro ha'
        exact hu (by simp [ha'])
      have hbm : minus ∉ b := by
        intro hb'
        exact hu (by simp [hb'])
      have eb := all_plus b hbm hb
      rw [eb, List.append_assoc, List.cons_append]
      apply (one_minus_push_zero R Z S b.length a (List.replicate z zero)).mpr
      have he' : a.count zero < k := by
        have hh : b.count zero = 0 := List.count_eq_zero_of_not_mem hb
        simp [hh] at he
        omega
      have hn : minus ∉ a ++ List.replicate b.length plus := by
        simp [ham, List.mem_replicate]
      have hc' : (a ++ List.replicate b.length plus).count zero = a.count zero := by
        rw [List.count_append, add_eq_left]
        exact List.count_eq_zero_of_not_mem (by simp [List.mem_replicate])
      have hl' : ((a ++ List.replicate b.length plus) ++
          minus :: List.replicate (z+1) zero).length = N := by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hl
      have h := ih (a.count zero) he' (a ++ List.replicate b.length plus)
        (z+1) hn hl' hc'
      simpa only [List.replicate_succ, List.append_assoc] using h
    · rw [all_plus u hu hz]
      apply base
      simpa using hl

#print axioms one_minus_left_sort_zeros
end PC3072WordReduction
end

-- PeriodicDetermination.lean
section
namespace PC3072WordReduction.PeriodicSeam
open Letter

theorem top_eq_representative (f : ℕ → Word → ℂ) (k j : ℕ) :
    top f k j = representative f (2*k+1) 0 j := by
  simp [top, representative, pairs_replicate, List.replicate_succ, List.append_assoc]

theorem representative_all_vanish {n : ℕ} {f : ℕ → Word → ℂ}
    (C : CyclicCuts n f) (hn : 4 ≤ n) (heven : Even n)
    (h0 : ∀ p z : ℕ, p % 2 = 1 → p+z+1 = n → representative f p z 0 = 0)
    (p z j : ℕ) (hlen : p+z+1 = n) : representative f p z j = 0 := by
  obtain ⟨half, hhalf⟩ := heven
  have hhn : n = 2*half := by omega
  rcases Nat.mod_two_eq_zero_or_one p with hp | hp
  · by_cases hz : 2 ≤ z
    · exact even_plus_at_least_two_zeros_vanish C p z j hp hz hlen
    have hz1 : z = 1 := by omega
    subst z
    have hh : n = 2*(half-2)+4 := by omega
    have cc : CyclicCuts (2*(half-2)+4) f := hh ▸ C
    have he := even_plus_one_zero_vanish (half-2) j cc
    have pp : 2*(half-2+1) = p := by omega
    simpa [representative, pairs_replicate, pp] using he
  · by_cases hz : 0 < z
    · exact odd_plus_positive_zeros_vanish C p z hp hz hlen (h0 p z hp hlen) j
    have hz0 : z = 0 := by omega
    subst z
    have hh : n = 2*(half-2)+4 := by omega
    have cc : CyclicCuts (2*(half-2)+4) f := hh ▸ C
    have pp : 2*(half-2+1)+1 = p := by omega
    have htop : top f (half-2+1) 0 = 0 := by
      rw [top_eq_representative, pp]
      exact h0 p 0 hp hlen
    have he := top_determined (half-2) cc htop j
    rwa [top_eq_representative, pp] at he

theorem exactly_one_minus_vanish {n : ℕ} {f : ℕ → Word → ℂ}
    (C : CyclicCuts n f)
    (base : ∀ p z j : ℕ, p+z+1 = n → representative f p z j = 0)
    (j : ℕ) (w : Word) (hl : w.length = n) (hc : negs w = 1) : f j w = 0 := by
  have hm : minus ∈ w := List.count_pos_iff.mp (by change 0 < negs w; omega)
  obtain ⟨a,b,ha,rfl⟩ := first_minus w hm
  have hb : minus ∉ b := by
    have hza : negs a = 0 := List.count_eq_zero.mpr ha
    apply List.count_eq_zero.mp
    change negs b = 0
    simp [hza] at hc
    omega
  have hcut := C.rotate j (a ++ [minus]) b (by simpa [List.append_assoc] using hl)
  rw [show a ++ minus :: b = (a ++ [minus]) ++ b by simp, hcut]
  rw [← List.append_assoc]
  let j' := j + (a ++ [minus]).length
  change f j' ((b ++ a) ++ minus :: List.replicate 0 zero) = 0
  apply one_minus_left_sort_zeros (C.rules j') (C.zeros j') (C.oneMinus j') n
  · intro p z hl'
    exact base p z j' (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hl')
  · simp [ha,hb]
  · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hl

theorem zero_minus_at_most_one_zero {n : ℕ} {f : ℕ → Word → ℂ}
    (C : CyclicCuts n f) (j : ℕ)
    (allP : f j (List.replicate n plus) = 0)
    (oneZ : ∀ j', singleZero f n j' = 0)
    (w : Word) (hl : w.length = n) (hm : negs w = 0) (hz : w.count zero ≤ 1) :
    f j w = 0 := by
  have hmn : minus ∉ w := List.count_eq_zero.mp hm
  by_cases h : zero ∈ w
  · obtain ⟨u,t,hu,rfl⟩ := first_zero w h
    have huz : u.count zero = 0 := List.count_eq_zero.mpr hu
    have htz : zero ∉ t := by
      apply List.count_eq_zero.mp
      simp [huz] at hz
      omega
    have hum : minus ∉ u := by
      intro hm'
      exact hmn (by simp [hm'])
    have htm : minus ∉ t := by
      intro hm'
      exact hmn (by simp [hm'])
    have hl' : t.length + u.length = n-1 := by simp at hl; omega
    rw [C.rotate j u (zero :: t) hl]
    conv_lhs =>
      arg 2
      rw [all_plus t htm htz, all_plus u hum hu]
    simpa only [List.cons_append, ← List.replicate_add, hl', singleZero] using oneZ (j+u.length)
  · have he := all_plus w hmn h
    rw [hl] at he
    rw [he, allP]

/-- At a fixed cut, the odd-plus representatives and the all-plus and one-zero
sectors determine the full cyclic amplitude, via vanishing of differences. -/
theorem periodic_determined_from_sectors {n : ℕ} {f : ℕ → Word → ℂ}
    (C : CyclicCuts n f) (hn : 4 ≤ n) (he : Even n)
    (hrep : ∀ p z : ℕ, p % 2 = 1 → p+z+1 = n → representative f p z 0 = 0)
    (j : ℕ) (allP : f j (List.replicate n plus) = 0)
    (oneZ : ∀ j', singleZero f n j' = 0)
    (w : Word) (hl : w.length = n) : f j w = 0 := by
  apply determined_by_one_minus_and_single_zero (C.rules j) (C.zeros j) n _ _ w hl
  · exact exactly_one_minus_vanish C (representative_all_vanish C hn he hrep) j
  · exact zero_minus_at_most_one_zero C j allP oneZ

#print axioms periodic_determined_from_sectors
#print axioms representative_all_vanish
#print axioms exactly_one_minus_vanish
end PC3072WordReduction.PeriodicSeam
end

-- OfficialPeriodicDetermination.lean
section
open PC003072
open scoped Matrix
namespace PC3072OfficialBridge
open PC3072WordReduction PC3072WordReduction.PeriodicSeam PC3072CyclicGeometry

theorem cutAmp_period {n : ℕ} (v : Config n → ℂ) (j : ℕ) (w : Word) :
    cutAmp v (j+n) w = cutAmp v j w := by
  by_cases h : w.length = n
  · simp only [cutAmp, dif_pos h]
    congr 1
    funext i
    have e : physical (j+n) w = physical j w := by
      simp [physical, h]
    unfold cutConfig readSite
    simp only [List.get_eq_getElem]
    congr 2
  · simp [cutAmp, h]

/-- Every labeled configuration is represented at the fixed cut 0. -/
theorem cutAmp_at_actual_configuration {n : ℕ} (v : Config n → ℂ) (s : Config n) :
    cutAmp v 0 (List.ofFn (letterSpin.symm ∘ s)) = v s := by
  let w := List.ofFn (letterSpin.symm ∘ s)
  have hw : w.length = n := by simp [w]
  change cutAmp v 0 w = v s
  rw [cutAmp, dif_pos hw]
  congr 1
  funext i
  have hi := readSite_position 0 w hw i
  have hip : position 0 i = i := Fin.ext (by simp [position, Nat.mod_eq_of_lt i.isLt])
  rw [hip] at hi
  unfold cutConfig
  rw [hi]
  simp [w, List.get_eq_getElem, List.getElem_ofFn, Function.comp_def]

/-- The selected periodic representatives detect every vector in the actual
official common kernel of the embedded three-site bulk projectors. -/
theorem official_periodic_detects_zero {n : ℕ} (hn : 4 ≤ n) (he : Even n)
    (v : Config n → ℂ) (hv : ∀ j : Fin n, embedBlock j bulkProjector *ᵥ v = 0)
    (hrep : ∀ p z : ℕ, p % 2 = 1 → p+z+1 = n → representative (cutAmp v) p z 0 = 0)
    (hplus : cutAmp v 0 (List.replicate n Letter.plus) = 0)
    (hz0 : singleZero (cutAmp v) n 0 = 0)
    (hz1 : singleZero (cutAmp v) n 1 = 0) :
    v = 0 := by
  have hn3 : 3 ≤ n := by omega
  have C := official_cyclicCuts hn3 v hv
  have hz := singleZero_determined_by_parities C hn3 hz0 hz1
  funext s
  rw [← cutAmp_at_actual_configuration v s]
  exact periodic_determined_from_sectors C hn he hrep 0 hplus hz
    (List.ofFn (letterSpin.symm ∘ s)) (by simp)

theorem official_one_zero_vanish_two_mod_four {n : ℕ} (hn : 4 ≤ n) (hmod : n % 4 = 2)
    (v : Config n → ℂ) (hv : ∀ j : Fin n, embedBlock j bulkProjector *ᵥ v = 0) (j : ℕ) :
    singleZero (cutAmp v) n j = 0 := by
  have hn3 : 3 ≤ n := by omega
  have C := official_cyclicCuts hn3 v hv
  apply singleZero_vanish_even_half_odd C hn3 (k := n/2) (by omega) (by omega)
  intro j'
  exact cutAmp_period v j' _
  
#print axioms official_periodic_detects_zero
#print axioms official_one_zero_vanish_two_mod_four
end PC3072OfficialBridge
end

-- OfficialPeriodicBound.lean
section
open PC003072 Matrix
open scoped Matrix
namespace PC3072OfficialBridge
open PC3072WordReduction PC3072WordReduction.PeriodicSeam

/-- The official periodic bulk common kernel. -/
noncomputable def periodicKernel (n : ℕ) : Submodule ℂ (Config n → ℂ) :=
  ⨅ j : Fin n, LinearMap.ker (embedBlock j bulkProjector).mulVecLin

theorem periodicKernel_mem {n : ℕ} {v : Config n → ℂ} (h : v ∈ periodicKernel n)
    (j : Fin n) : embedBlock j bulkProjector *ᵥ v = 0 :=
  LinearMap.mem_ker.mp
    ((iInf_le (fun j : Fin n => LinearMap.ker (embedBlock j bulkProjector).mulVecLin) j) h)

def extraCount (n : ℕ) : ℕ := if n % 4 = 2 then 1 else 3
abbrev Probe (n : ℕ) := Sum (Fin (n/2)) (Fin (extraCount n))

def probeWord (n : ℕ) : Probe n → ℕ × Word
  | .inl k => (0,List.replicate (2*k.val+1) Letter.plus ++
      Letter.minus :: List.replicate (n-(2*k.val+2)) Letter.zero)
  | .inr i =>
    if i.val = 0 then (0,List.replicate n Letter.plus)
    else (i.val-1,Letter.zero :: List.replicate (n-1) Letter.plus)

noncomputable def evalLabeledWord {n : ℕ} (q : ℕ × Word) : (Config n → ℂ) →ₗ[ℂ] ℂ :=
  if h : q.2.length = n then
    LinearMap.proj (cutConfig q.1 q.2 h)
  else 0

theorem evalLabeledWord_apply {n : ℕ} (q : ℕ × Word) (v : Config n → ℂ) :
    evalLabeledWord q v = cutAmp v q.1 q.2 := by
  simp only [evalLabeledWord, cutAmp]
  split <;> rfl

noncomputable def representativeEval (n : ℕ) : periodicKernel n →ₗ[ℂ] (Probe n → ℂ) :=
  LinearMap.pi fun i => (evalLabeledWord (probeWord n i)).comp (periodicKernel n).subtype

theorem representativeEval_injective {n : ℕ} (hn : 4 ≤ n) (he : Even n) :
    Function.Injective (representativeEval n) := by
  apply (LinearMap.ker_eq_bot).mp
  rw [LinearMap.ker_eq_bot']
  intro u hu
  let v : Config n → ℂ := u.val
  have hv := periodicKernel_mem u.property
  have ep (i : Probe n) : cutAmp v (probeWord n i).1 (probeWord n i).2 = 0 := by
    rw [← evalLabeledWord_apply]
    exact congrFun hu i
  have hrep (p z : ℕ) (hodd : p % 2 = 1) (hlen : p+z+1 = n) :
      representative (cutAmp v) p z 0 = 0 := by
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = 2*k+1 := ⟨p/2, by omega⟩
    have hk : k < n/2 := by omega
    have hz : n-(2*k+2) = z := by omega
    simpa [probeWord, representative, hz] using ep (.inl ⟨k,hk⟩)
  have h0 : 0 < extraCount n := by simp [extraCount]; split <;> decide
  have hplus : cutAmp v 0 (List.replicate n Letter.plus) = 0 := by
    simpa [probeWord] using ep (.inr ⟨0,h0⟩)
  have hz (j : ℕ) (hj : j ≤ 1) : singleZero (cutAmp v) n j = 0 := by
    by_cases hmod : n % 4 = 2
    · exact official_one_zero_vanish_two_mod_four hn hmod v hv j
    · have hj' : j+1 < extraCount n := by simp [extraCount, hmod]; omega
      simpa [probeWord, singleZero] using ep (.inr ⟨j+1,hj'⟩)
  exact Subtype.ext (official_periodic_detects_zero hn he v hv hrep hplus
    (hz 0 (by decide)) (hz 1 (by decide)))

/-- Exact analytical upper bound, proved in Lean for every allowed size. -/
theorem official_periodic_finrank_le {n : ℕ} (hn : 4 ≤ n) (he : Even n) :
    Module.finrank ℂ (periodicKernel n) ≤ n/2 + (if n%4 = 2 then 1 else 3) := by
  have h := LinearMap.finrank_le_finrank_of_injective (representativeEval_injective hn he)
  have e : Fintype.card (Probe n) = n/2 + extraCount n := by
    change Fintype.card (Sum (Fin (n/2)) (Fin (extraCount n))) = _
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  rw [Module.finrank_fintype_fun_eq_card, e] at h
  exact h

#print axioms representativeEval_injective
#print axioms official_periodic_finrank_le
end PC3072OfficialBridge
end

-- OfficialPeriodicStates.lean
section
open PC003072 Matrix
open scoped Matrix
namespace PC3072OfficialBridge
open PC3072BlockTensor PC3072IntegerMPS

noncomputable section

theorem mem_periodicKernel_iff {n : ℕ} (v : Config n → ℂ) :
    v ∈ periodicKernel n ↔ ∀ j : Fin n, embedBlock j bulkProjector *ᵥ v = 0 := by
  refine ⟨periodicKernel_mem, ?_⟩
  intro h
  exact (Submodule.mem_iInf (fun j : Fin n => LinearMap.ker (embedBlock j bulkProjector).mulVecLin)).mpr
    (fun j => LinearMap.mem_ker.mpr (h j))

theorem periodic_coherent_mem {n : ℕ} (hn : 3 ≤ n) (he : Even n) :
    (coherentTrace : Config n → ℂ) ∈ periodicKernel n :=
  (mem_periodicKernel_iff _).mpr (periodic_coherent_annihilation hn he)

def allPlus (n : ℕ) : Config n := fun _ => .plus

theorem triple_plus_cert : physicalColumn high (0 : Fin 3) =
    EuclideanSpace.single (allPlus 3) (1 : ℂ) := by
  classical
  apply WithLp.ofLp_injective 2
  funext s
  have e (a b c : Spin) :
      (physicalColumn high (0 : Fin 3)).ofLp (![a,b,c] : Config 3) =
        (EuclideanSpace.single (allPlus 3) (1 : ℂ)).ofLp ![a,b,c] := by
    rw [PiLp.ofLp_single, Pi.single_apply]
    change ((high (certIndex ![a,b,c]) 0 : ℤ) : ℂ) = _
    have h (a b c : Spin) : high (certIndex ![a,b,c]) 0 =
        if ![a,b,c] = allPlus 3 then (1 : ℤ) else 0 := by
      cases a <;> cases b <;> cases c <;> decide
    rw [h]
    split <;> simp
  have hs : (![s 0,s 1,s 2] : Config 3) = s := by
    funext k; fin_cases k <;> rfl
  simpa only [hs] using e (s 0) (s 1) (s 2)

theorem plus_fiber_mem {n : ℕ} (hn : 3 ≤ n) (j : Fin n) (o : Outside (k := 3) j → Spin) :
    WithLp.toLp 2 (fiber j hn (Pi.single (allPlus n) 1) o) ∈ tripleScarSpace := by
  classical
  let e := coord (k:=3) j hn
  let t := allPlus 3
  let p := e (allPlus n)
  have ep : p.1 = t := rfl
  have h (s : Config 3) : fiber j hn (Pi.single (allPlus n) 1) o s =
      if (s,o) = p then 1 else 0 := by
    change (Pi.single (allPlus n) (1 : ℂ) : Config n → ℂ) (e.symm (s,o)) = _
    rw [Pi.single_apply]
    have h' : e.symm (s,o) = allPlus n ↔ (s,o) = p := e.symm_apply_eq
    simp only [h']
  by_cases ho : o = p.2
  · have hh : WithLp.toLp 2 (fiber j hn (Pi.single (allPlus n) 1) o) =
        EuclideanSpace.single t 1 := by
      apply WithLp.ofLp_injective 2
      funext s
      change fiber j hn (Pi.single (allPlus n) 1) o s = (EuclideanSpace.single t (1 : ℂ)).ofLp s
      rw [h, PiLp.ofLp_single, Pi.single_apply]
      simp [Prod.ext_iff, ho, ep, eq_comm]
    rw [hh, show t = allPlus 3 from rfl, ← triple_plus_cert]
    exact high_weight_column_mem 0
  · have hh : WithLp.toLp 2 (fiber j hn (Pi.single (allPlus n) 1) o) = (0 : State 3) := by
      apply WithLp.ofLp_injective 2
      funext s
      change fiber j hn (Pi.single (allPlus n) 1) o s = 0
      simp [h, Prod.ext_iff, ho]
    rw [hh]
    exact tripleScarSpace.zero_mem

theorem periodic_allPlus_mem {n : ℕ} (hn : 3 ≤ n) :
    Pi.single (allPlus n) 1 ∈ periodicKernel n :=
  (mem_periodicKernel_iff _).mpr fun j => official_bulk_of_all_fibers hn j _ (plus_fiber_mem hn j)

#print axioms periodic_allPlus_mem
#print axioms periodic_coherent_mem
end
end PC3072OfficialBridge
end

-- ExactRange.lean
section
open scoped BigOperators
open PC003072

/- Auxiliary theorems about the registered locality notion. These do not prove
   that the selected remainder belongs to the bond algebra. -/
namespace AKLTSingleLiftAux
noncomputable section

theorem embed_zero_aux {n r : ℕ} (j : Fin n) :
    embedBlock j (0 : Operator r) = 0 := by
  classical
  ext a b
  simp [embedBlock]

theorem embed_add_aux {n r : ℕ} (j : Fin n) (A B : Operator r) :
    embedBlock j (A + B) = embedBlock j A + embedBlock j B := by
  classical
  ext a b
  simp only [embedBlock, Matrix.add_apply]
  split_ifs <;> simp

theorem embed_smul_aux {n r : ℕ} (j : Fin n) (c : ℂ) (A : Operator r) :
    embedBlock j (c • A) = c • embedBlock j A := by
  classical
  ext a b
  simp only [embedBlock, Matrix.smul_apply]
  split_ifs <;> simp

theorem isLocal_zero_aux (bc : Boundary) (r n : ℕ) : IsLocal bc r (0 : Operator n) := by
  refine ⟨fun _ => 0, ?_, ?_⟩
  · intro j
    exact ⟨(by simp [Matrix.IsHermitian]), fun _ => rfl⟩
  · simp [embed_zero_aux]

theorem isLocal_add_aux {bc : Boundary} {r n : ℕ} {A B : Operator n}
    (ha : IsLocal bc r A) (hb : IsLocal bc r B) : IsLocal bc r (A + B) := by
  obtain ⟨a, ah, ae⟩ := ha
  obtain ⟨b, bh, be⟩ := hb
  refine ⟨fun j => a j + b j, ?_, ?_⟩
  · intro j
    exact ⟨(ah j).1.add (bh j).1, fun bad => by simp [(ah j).2 bad, (bh j).2 bad]⟩
  · simp only [embed_add_aux, Finset.sum_add_distrib, ← ae, ← be]

theorem isLocal_real_smul_aux {bc : Boundary} {r n : ℕ} {A : Operator n}
    (c : ℝ) (ha : IsLocal bc r A) : IsLocal bc r ((c : ℂ) • A) := by
  obtain ⟨a, ah, ae⟩ := ha
  refine ⟨fun j => (c : ℂ) • a j, ?_, ?_⟩
  · intro j
    constructor
    · change ((c : ℂ) • a j).conjTranspose = (c : ℂ) • a j
      have hs : star (c : ℂ) = (c : ℂ) := Complex.conj_ofReal c
      rw [Matrix.conjTranspose_smul, hs, (ah j).1.eq]
    · intro bad
      simp [(ah j).2 bad]
  · simp only [embed_smul_aux, ← Finset.smul_sum, ← ae]

def singleZ {n : ℕ} (i : Fin n) : Operator n :=
  Matrix.diagonal (fun s => spinZ (s i))

theorem singleZ_hermitian {n : ℕ} (i : Fin n) : (singleZ i).IsHermitian := by
  classical
  change (singleZ i).conjTranspose = singleZ i
  rw [singleZ, Matrix.diagonal_conjTranspose]
  congr 1
  funext s
  change star (spinZ (s i)) = spinZ (s i)
  cases h : s i <;> simp [spinZ]

theorem embed_singleZ {n r : ℕ} (j : Fin n) (k : Fin r) :
    embedBlock j (singleZ k) = singleZ (blockSite j k) := by
  classical
  ext a b
  by_cases hout : ∀ i : Fin n, i ∉ Set.range (blockSite (k := r) j) → a i = b i
  · rw [embedBlock, ite_eq_left hout]
    simp only [singleZ, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst b
      simp
    · have hcut : (fun k : Fin r => a (blockSite j k)) ≠ fun k : Fin r => b (blockSite j k) := by
        intro e
        apply hab
        funext i
        by_cases hi : i ∈ Set.range (blockSite (k := r) j)
        · obtain ⟨u, rfl⟩ := hi
          exact congrFun e u
        · exact hout i hi
      simp [hab, hcut]
  · have hab : a ≠ b := by
      intro e
      subst b
      exact hout (fun _ _ => rfl)
    rw [embedBlock, ite_eq_right hout]
    simp [singleZ, hab]

theorem site_in_fitting_block {n r : ℕ} (bc : Boundary) (hr : 0 < r) (hle : r ≤ n)
    (i : Fin n) : ∃ (j : Fin n) (k : Fin r), blockFits bc j r ∧ blockSite j k = i := by
  cases bc with
  | periodic =>
    refine ⟨i, ⟨0, hr⟩, ⟨hle, by simp⟩, ?_⟩
    apply Fin.ext
    simpa [blockSite] using Nat.mod_eq_of_lt i.isLt
  | openEnds =>
    let p := min i.val (n-r)
    have hp : p ≤ i.val := min_le_left _ _
    have hp' : p ≤ n-r := min_le_right _ _
    have hi := i.isLt
    have hk : i.val-p < r := by
      by_cases h : i.val ≤ n-r
      · have ep : p = i.val := min_eq_left h
        omega
      · have ep : p = n-r := min_eq_right (by omega)
        omega
    refine ⟨⟨p, by omega⟩, ⟨i.val-p, hk⟩, ⟨hle, by intro _; change p + r ≤ n; omega⟩, ?_⟩
    apply Fin.ext
    have eqv : p+(i.val-p) = i.val := by omega
    simpa [blockSite, eqv] using Nat.mod_eq_of_lt hi

theorem singleZ_local_aux {n r : ℕ} (bc : Boundary) (hr : 0 < r) (hle : r ≤ n)
    (i : Fin n) : IsLocal bc r (singleZ i) := by
  classical
  obtain ⟨j,k,hfit,e⟩ := site_in_fitting_block bc hr hle i
  refine ⟨fun t => if t = j then singleZ k else 0, ?_, ?_⟩
  · intro t
    by_cases h : t=j
    · subst t
      simpa using And.intro (singleZ_hermitian k) (fun bad => (bad hfit).elim : ¬ blockFits bc j r → singleZ k = 0)
    · simp [h, Matrix.IsHermitian]
  · have eqv (t : Fin n) :
        embedBlock t (if t=j then singleZ k else 0) =
          if t=j then singleZ i else 0 := by
      by_cases h : t=j
      · subst t
        simp [embed_singleZ, e]
      · simp [h, embed_zero_aux]
    simp [eqv]

theorem local_sum_aux {I : Type*} {n r : ℕ} (bc : Boundary)
    (s : Finset I) (H : I → Operator n) (h : ∀ i ∈ s, IsLocal bc r (H i)) :
    IsLocal bc r (∑ i ∈ s, H i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLocal_zero_aux bc r n
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact isLocal_add_aux (h i (Finset.mem_insert_self _ _))
      (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))

theorem totalZ_local_exact_range {n r : ℕ} (bc : Boundary) (hr : 0 < r) (hle : r ≤ n) :
    IsLocal bc r (totalZ n) := by
  classical
  have e : totalZ n = ∑ i : Fin n, singleZ i := by
    ext a b
    by_cases hab : a = b <;> simp [totalZ, singleZ, Matrix.sum_apply, hab]
  rw [e]
  exact local_sum_aux bc Finset.univ singleZ (fun i _ => singleZ_local_aux bc hr hle i)

theorem subtraction_keeps_exact_range {n r : ℕ} {bc : Boundary}
    {H : Operator n} (h : IsLocal bc r H) (hr : 0 < r) (hle : r ≤ n) (c : ℝ) :
    IsLocal bc r (H - (c : ℂ) • totalZ n) := by
  rw [sub_eq_add_neg, ← neg_smul, ← Complex.ofReal_neg]
  exact isLocal_add_aux h (isLocal_real_smul_aux (-c) (totalZ_local_exact_range bc hr hle))

theorem totalZ_hermitian_aux (n : ℕ) : (totalZ n).IsHermitian := by
  classical
  change (totalZ n).conjTranspose = totalZ n
  rw [totalZ, Matrix.diagonal_conjTranspose]
  congr 1
  funext s
  change star (∑ j : Fin n, spinZ (s j)) = ∑ j : Fin n, spinZ (s j)
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro j _
  cases h : s j <;> simp [spinZ]

theorem assembly_from_bond_membership {n r : ℕ} {bc : Boundary} {H : Operator n}
    (hH : H.IsHermitian) (h : IsLocal bc r H) (hr : 0 < r) (hle : r ≤ n)
    (c : ℝ) (hc : H - (c : ℂ) • totalZ n ∈ bondAlgebra bc n) :
    ∃ (c : ℝ) (K : Operator n), K.IsHermitian ∧ IsLocal bc r K ∧
        K ∈ bondAlgebra bc n ∧ H = (c : ℂ) • totalZ n + K := by
  refine ⟨c, H - (c : ℂ) • totalZ n, ?_, subtraction_keeps_exact_range h hr hle c, hc, ?_⟩
  · have hs : star (c : ℂ) = (c : ℂ) := Complex.conj_ofReal c
    change (H - (c : ℂ) • totalZ n).conjTranspose = _
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hs, hH.eq, (totalZ_hermitian_aux n).eq]
  · abel

#print axioms totalZ_local_exact_range
#print axioms subtraction_keeps_exact_range
#print axioms assembly_from_bond_membership

end
end AKLTSingleLiftAux
end

-- OfficialChargeFilter.lean
section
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
end

-- OfficialOneZero.lean
section
open PC003072 Matrix
open scoped Matrix
namespace PC3072OfficialBridge
open PC3072BlockTensor PC3072IntegerMPS

noncomputable section

def oneZeroConfig {n : ℕ} (i : Fin n) : Config n :=
  fun s => if s = i then .zero else .plus

def oneZeroWave {n : ℕ} (c : Fin n → ℂ) : Config n → ℂ :=
  ∑ i : Fin n, c i • (Pi.single (oneZeroConfig i) 1 : Config n → ℂ)

theorem split_single_fiber {n k : ℕ} (j : Fin n) (hk : k ≤ n)
    (o : Outside (k:=k) j → Spin) (s : Config n) :
    fiber j hk (Pi.single s 1) o =
      if o = (coord j hk s).2 then (Pi.single (coord j hk s).1 1 : Config k → ℂ) else 0 := by
  classical
  funext t
  let e := coord j hk
  have he : e.symm (t,o) = s ↔ t = (e s).1 ∧ o = (e s).2 :=
    e.symm_apply_eq.trans Prod.ext_iff
  change (Pi.single s (1 : ℂ) : Config n → ℂ) (e.symm (t,o)) = _
  rw [Pi.single_apply]
  change (if e.symm (t,o) = s then (1 : ℂ) else 0) =
    (if o = (e s).2 then (Pi.single (e s).1 1 : Config k → ℂ) else 0) t
  simp only [he]
  by_cases h : o = (e s).2
  · simp only [he,h,and_true,if_true,Pi.single_apply]
  · simp only [he,h,and_false,if_false,Pi.zero_apply]

theorem oneZeroConfig_coord_inside {n : ℕ} (j : Fin n) (hn : 3 ≤ n) (i : Fin 3) :
    coord j hn (oneZeroConfig (blockSite j i)) = (oneZeroConfig i, fun _ => Spin.plus) := by
  apply Prod.ext
  · funext a
    change (if blockSite j a = blockSite j i then Spin.zero else Spin.plus) =
      (if a = i then Spin.zero else Spin.plus)
    simp only [(blockSite_injective j hn).eq_iff]
  · funext a
    change (if a.val = blockSite j i then Spin.zero else Spin.plus) = Spin.plus
    exact if_neg (fun h => a.property ⟨i,h.symm⟩)

theorem oneZeroConfig_coord_outside {n : ℕ} (j : Fin n) (hn : 3 ≤ n)
    (i : Outside (k:=3) j) : (coord j hn (oneZeroConfig i.val)).1 = allPlus 3 := by
  funext a
  exact if_neg fun h => i.property ⟨a,h⟩

theorem triple_zero_cert0 : physicalColumn high (1 : Fin 3) =
    EuclideanSpace.single (oneZeroConfig (1 : Fin 3)) (1 : ℂ) := by
  classical
  apply WithLp.ofLp_injective 2
  funext s
  have e (a b c : Spin) :
      (physicalColumn high (1 : Fin 3)).ofLp (![a,b,c] : Config 3) =
        (EuclideanSpace.single (oneZeroConfig (1 : Fin 3)) (1 : ℂ)).ofLp ![a,b,c] := by
    rw [PiLp.ofLp_single, Pi.single_apply]
    change ((high (certIndex ![a,b,c]) 1 : ℤ) : ℂ) = _
    have h (a b c : Spin) : high (certIndex ![a,b,c]) 1 =
        if ![a,b,c] = oneZeroConfig (1 : Fin 3) then (1 : ℤ) else 0 := by
      cases a <;> cases b <;> cases c <;> decide
    rw [h]
    split <;> simp
  have hs : (![s 0,s 1,s 2] : Config 3) = s := by
    funext k; fin_cases k <;> rfl
  simpa only [hs] using e (s 0) (s 1) (s 2)

theorem triple_zero_cert1 : physicalColumn high (2 : Fin 3) =
    EuclideanSpace.single (oneZeroConfig (2 : Fin 3)) (1 : ℂ) -
      EuclideanSpace.single (oneZeroConfig (0 : Fin 3)) (1 : ℂ) := by
  classical
  apply WithLp.ofLp_injective 2
  funext s
  have e (a b c : Spin) :
      (physicalColumn high (2 : Fin 3)).ofLp (![a,b,c] : Config 3) =
        ((EuclideanSpace.single (oneZeroConfig (2 : Fin 3)) (1 : ℂ)) -
         EuclideanSpace.single (oneZeroConfig (0 : Fin 3)) (1 : ℂ)).ofLp ![a,b,c] := by
    change ((high (certIndex ![a,b,c]) 2 : ℤ) : ℂ) =
      (EuclideanSpace.single (oneZeroConfig (2 : Fin 3)) (1 : ℂ)).ofLp ![a,b,c] -
        (EuclideanSpace.single (oneZeroConfig (0 : Fin 3)) (1 : ℂ)).ofLp ![a,b,c]
    simp only [PiLp.ofLp_single, Pi.single_apply]
    have h (a b c : Spin) : high (certIndex ![a,b,c]) 2 =
        (if ![a,b,c] = oneZeroConfig (2 : Fin 3) then (1 : ℤ) else 0) -
        (if ![a,b,c] = oneZeroConfig (0 : Fin 3) then (1 : ℤ) else 0) := by
      cases a <;> cases b <;> cases c <;> decide
    rw [h, Int.cast_sub]
    split <;> split <;> simp_all
  have hs : (![s 0,s 1,s 2] : Config 3) = s := by
    funext k; fin_cases k <;> rfl
  simpa only [hs] using e (s 0) (s 1) (s 2)


theorem fiber_wave_sum {n : ℕ} (hn : 3 ≤ n) (j : Fin n) (o : Outside (k:=3) j → Spin)
    (c : Fin n → ℂ) :
    fiber j hn (oneZeroWave c) o =
      ∑ i : Fin n, c i • fiber j hn (Pi.single (oneZeroConfig i) 1) o := by
  funext s
  simp only [fiber,oneZeroWave,Finset.sum_apply,Pi.smul_apply]

theorem oneZeroWave_fiber_mem {n : ℕ} (hn : 3 ≤ n) (j : Fin n)
    (o : Outside (k:=3) j → Spin) (c : Fin n → ℂ)
    (hc : c (blockSite j (0 : Fin 3)) = -c (blockSite j (2 : Fin 3))) :
    WithLp.toLp 2 (fiber j hn (oneZeroWave c) o) ∈ tripleScarSpace := by
  classical
  rw [fiber_wave_sum]
  let F : Fin n → (Config 3 → ℂ) := fun i => c i • fiber j hn (Pi.single (oneZeroConfig i) 1) o
  change WithLp.toLp 2 (∑ i : Fin n, F i) ∈ tripleScarSpace
  rw [← (sitesEquiv j hn).sum_comp F, Fintype.sum_sum_type]
  change WithLp.toLp 2 ((∑ i : Fin 3, F (blockSite j i)) + ∑ i : Outside (k:=3) j, F i.val) ∈ tripleScarSpace
  have inBlock (i : Fin 3) : F (blockSite j i) =
      if o = (fun _ => Spin.plus) then c (blockSite j i) • (Pi.single (oneZeroConfig i) 1 : Config 3 → ℂ)
      else 0 := by
    unfold F
    rw [split_single_fiber, oneZeroConfig_coord_inside]
    split <;> simp_all
  have left : WithLp.toLp 2 (∑ i : Fin 3, F (blockSite j i)) ∈ tripleScarSpace := by
    simp_rw [inBlock]
    by_cases h : o = (fun _ => Spin.plus)
    · simp only [if_pos h, Fin.sum_univ_three, add_assoc]
      have e₀ := high_weight_column_mem (0 : Fin 3)
      have e₁ := high_weight_column_mem (1 : Fin 3)
      have e₂ := high_weight_column_mem (2 : Fin 3)
      rw [triple_zero_cert0] at e₁
      rw [triple_zero_cert1] at e₂
      have hh :
          WithLp.toLp 2
            (c (blockSite j (0 : Fin 3)) • Pi.single (oneZeroConfig (0 : Fin 3)) 1 +
              (c (blockSite j (1 : Fin 3)) • Pi.single (oneZeroConfig (1 : Fin 3)) 1 +
              c (blockSite j (2 : Fin 3)) • Pi.single (oneZeroConfig (2 : Fin 3)) 1)) =
            c (blockSite j (1 : Fin 3)) • EuclideanSpace.single (oneZeroConfig (1 : Fin 3)) 1 +
            c (blockSite j (2 : Fin 3)) •
            (EuclideanSpace.single (oneZeroConfig (2 : Fin 3)) 1 -
              EuclideanSpace.single (oneZeroConfig (0 : Fin 3)) 1) := by
        apply WithLp.ofLp_injective 2
        simp only [PiLp.ofLp_single, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub,
          WithLp.ofLp_toLp, hc, neg_smul, smul_sub]
        abel
      convert tripleScarSpace.add_mem (tripleScarSpace.smul_mem (c (blockSite j (1 : Fin 3))) e₁)
        (tripleScarSpace.smul_mem (c (blockSite j (2 : Fin 3))) e₂) using 1
    · simp [h]
  have right : WithLp.toLp 2 (∑ i : Outside (k:=3) j, F i.val) ∈ tripleScarSpace := by
    rw [WithLp.toLp_sum]
    apply Submodule.sum_mem
    intro i _
    unfold F
    rw [split_single_fiber, oneZeroConfig_coord_outside]
    by_cases h : o = (coord j hn (oneZeroConfig i.val)).2
    · rw [if_pos h]
      change c i.val • EuclideanSpace.single (allPlus 3) 1 ∈ tripleScarSpace
      rw [← triple_plus_cert]
      exact tripleScarSpace.smul_mem _ (high_weight_column_mem 0)
    · simp [h]
  exact tripleScarSpace.add_mem left right

theorem periodic_oneZero_mem {n : ℕ} (hn : 3 ≤ n) (c : Fin n → ℂ)
    (hc : ∀ j : Fin n, c (blockSite j (0 : Fin 3)) = -c (blockSite j (2 : Fin 3))) :
    oneZeroWave c ∈ periodicKernel n :=
  (mem_periodicKernel_iff _).mpr fun j =>
    official_bulk_of_all_fibers hn j _ (fun o => oneZeroWave_fiber_mem hn j o c (hc j))

#print axioms periodic_oneZero_mem

#print axioms triple_zero_cert0
#print axioms triple_zero_cert1
end
end PC3072OfficialBridge
end

-- OfficialEndRankOne.lean
section
open PC003072 Matrix
open scoped Matrix InnerProductSpace ComplexStarModule

namespace PC3072OfficialBridge
open PC3072BlockTensor
noncomputable section

def endAllowed (right : Bool) : Submodule ℂ (State 2) :=
  Submodule.span ℂ ({
    ket₂ .plus .zero - ket₂ .zero .plus,
    (if right then ket₂ .minus .plus else ket₂ .plus .minus) - ket₂ .zero .zero,
    ket₂ .plus .plus} : Set (State 2))

theorem endProjector_eq (right : Bool) :
    (if right then rightProjector else leftProjector) = projector (endAllowed right)ᗮ := by
  cases right <;> rfl

theorem allMinusPair_end_forbidden (right : Bool) :
    ket₂ .minus .minus ∈ (endAllowed right)ᗮ := by
  apply (Submodule.mem_orthogonal' _ _).mpr
  intro v hv
  unfold endAllowed at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · simp [ket₂, EuclideanSpace.inner_single_left, PiLp.single_apply,
        Pi.single_apply, Matrix.cons_val_zero]
    · cases right <;> simp [ket₂, EuclideanSpace.inner_single_left, PiLp.single_apply,
        Pi.single_apply, Matrix.cons_val_zero]
    · simp [ket₂, EuclideanSpace.inner_single_left, PiLp.single_apply,
        Pi.single_apply, Matrix.cons_val_zero]
  | zero => simp
  | add x y _ _ hx hy => simp [inner_add_right,hx,hy]
  | smul c x _ hx => simp [inner_smul_right,hx]

theorem end_rank_one_mem {n : ℕ} (hn : 2 ≤ n) (j : Fin n) (right : Bool)
    (hj : if right then j.val+2 = n else j.val = 0)
    (x y : State 2) (hx : x ∈ (endAllowed right)ᗮ) (hy : y ∈ (endAllowed right)ᗮ) :
    embedBlock j (Matrix.vecMulVec x.ofLp (star y.ofLp)) ∈ bondAlgebra .openEnds n := by
  have hsub : compressedAt j (projector (endAllowed right)ᗮ) ⊆ bondAlgebra .openEnds n := by
    intro G hG
    apply Algebra.subset_adjoin
    apply Set.mem_union_right
    simp only [if_pos rfl]
    refine ⟨hn,j,?_⟩
    cases right
    · left
      refine ⟨hj,?_⟩
      rwa [show leftProjector = projector (endAllowed false)ᗮ by rfl]
    · right
      refine ⟨hj,?_⟩
      rwa [show rightProjector = projector (endAllowed true)ᗮ by rfl]
  have e := compression_mem_of_hermitian_mem (bondAlgebra .openEnds n) j
    (projector (endAllowed right)ᗮ) hsub (Matrix.vecMulVec x.ofLp (star y.ofLp))
  rwa [compression_fixes_rank_one _ _ _ hx hy] at e

#print axioms allMinusPair_end_forbidden
#print axioms end_rank_one_mem
end
end PC3072OfficialBridge
end

-- OfficialDoubleMinus.lean
section
open PC003072 Matrix
open scoped Matrix InnerProductSpace

namespace PC3072OfficialBridge
open PC3072LocalCertificate PC3072BlockTensor

def doubleMinusConfig (right : Bool) (s : Spin) : Config 3 :=
  if right then ![s,.minus,.minus] else ![.minus,.minus,s]

def doubleMinusRow (right : Bool) (s : Spin) : Fin 25 :=
  ⟨(if right then 3 else 0) + (spinDigit s).val, by split <;> omega⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem doubleMinus_test_row (r : Bool) (s : Spin) (i : Fin 27) :
    tests (doubleMinusRow r s) i = if i = certIndex (doubleMinusConfig r s) then 1 else 0 := by
  cases r <;> cases s <;> fin_cases i <;> decide

theorem scar_doubleMinus_zero {v : State 3} (hv : v ∈ tripleScarSpace) (r : Bool) (s : Spin) :
    v (doubleMinusConfig r s) = 0 := by
  classical
  have h := congrFun (official_scar_satisfies_tests hv) (doubleMinusRow r s)
  change (∑ i : Fin 27, (tests (doubleMinusRow r s) i : ℂ) * v (certIndex.symm i)) = 0 at h
  simp [doubleMinus_test_row, Int.cast_ite, ite_mul] at h
  exact h

theorem doubleMinus_mem_forbidden (r : Bool) (s : Spin) :
    EuclideanSpace.single (doubleMinusConfig r s) (1 : ℂ) ∈ tripleScarSpaceᗮ := by
  rw [Submodule.mem_orthogonal']
  intro v hv
  simpa [EuclideanSpace.inner_single_left] using scar_doubleMinus_zero hv r s

/-- These are actual official generators, not a model of the algebra. -/
theorem official_doubleMinus_unit {n : ℕ} {bc : Boundary} (j : Fin n)
    (hj : blockFits bc j 3) (r₁ r₂ : Bool) (s t : Spin) :
    embedBlock j (Matrix.vecMulVec
      (EuclideanSpace.single (doubleMinusConfig r₁ s) (1 : ℂ)).ofLp
      (star (EuclideanSpace.single (doubleMinusConfig r₂ t) (1 : ℂ)).ofLp)) ∈
      bondAlgebra bc n :=
  bulk_rank_one_mem j hj _ _ (doubleMinus_mem_forbidden _ _) (doubleMinus_mem_forbidden _ _)

#print axioms scar_doubleMinus_zero
#print axioms official_doubleMinus_unit
end PC3072OfficialBridge
end

-- OfficialBondSeed.lean
section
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
end

-- BondGate.lean
section
open PC003072 Matrix
open scoped Matrix Kronecker

namespace PC3072OfficialBridge
open PC3072BlockTensor

/-- The registered embedding acts on a computational column without changing
a single exterior coordinate. The identity is valid for wrapping blocks. -/
theorem embed_single_action {n k : ℕ} (j : Fin n) (hk : k ≤ n) (s t : Config k)
    (o : Outside (k := k) j → Spin) (z : Config n) :
    embedBlock j (Matrix.single s t (1 : ℂ)) * Matrix.single ((coord j hk).symm (t,o)) z 1 =
      Matrix.single ((coord j hk).symm (s,o)) z 1 := by
  classical
  let e := coord j hk
  ext a b
  by_cases h : b = z
  · subst b
    rw [Matrix.mul_single_apply_same, mul_one]
    have eM := congrFun (congrFun (reindex_embedBlock j hk (Matrix.single s t (1 : ℂ))) (e a)) (t,o)
    change embedBlock j (Matrix.single s t (1 : ℂ)) (e.symm (e a)) (e.symm (t,o)) =
      ((Matrix.single s t (1 : ℂ)) (e a).1 t) *
        (1 : Matrix (Outside (k := k) j → Spin) (Outside (k := k) j → Spin) ℂ) (e a).2 o at eM
    rw [Equiv.symm_apply_apply] at eM
    change embedBlock j (Matrix.single s t (1 : ℂ)) a (e.symm (t,o)) =
      Matrix.single (e.symm (s,o)) z 1 a z
    rw [eM, Matrix.single_apply, Matrix.single_apply, Matrix.one_apply]
    simp only [and_true]
    by_cases h' : e a = (s,o)
    · have haa : e.symm (s,o) = a := e.symm_apply_eq.mpr h'.symm
      simp [h', haa]
    · have haa : e.symm (s,o) ≠ a := fun ha => h' ((e.symm_apply_eq.mp ha).symm)
      rw [if_neg haa]
      by_cases hs : s = (e a).1
      · have ho : (e a).2 ≠ o := fun ho => h' (Prod.ext hs.symm ho)
        simp [ho]
      · simp [hs]
  · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ h]
    simp [Ne.symm h]

theorem single_action_embed {n k : ℕ} (j : Fin n) (hk : k ≤ n) (s t : Config k)
    (o : Outside (k := k) j → Spin) (z : Config n) :
    Matrix.single z ((coord j hk).symm (t,o)) (1 : ℂ) * embedBlock j (Matrix.single t s 1) =
      Matrix.single z ((coord j hk).symm (s,o)) 1 := by
  have h := congrArg Matrix.conjTranspose (embed_single_action j hk s t o z)
  simpa only [Matrix.conjTranspose_mul, embedBlock_conjTranspose, Matrix.conjTranspose_single, star_one] using h

theorem euclidean_single_pair_eq_matrix_single {k : ℕ} (s t : Config k) :
    Matrix.vecMulVec (EuclideanSpace.single s (1 : ℂ)).ofLp
      (star (EuclideanSpace.single t (1 : ℂ)).ofLp) =
      Matrix.single s t 1 := by
  classical
  ext i j
  by_cases hs : s = i <;> by_cases ht : t = j <;>
    simp [Matrix.vecMulVec_apply, Matrix.single_apply, PiLp.ofLp_single, Pi.single_apply,
      hs, ht, eq_comm]

#print axioms embed_single_action
#print axioms single_action_embed
#print axioms euclidean_single_pair_eq_matrix_single
end PC3072OfficialBridge
end

-- BondSweepGeometry.lean
section
open PC003072 Matrix
namespace PC3072OfficialBridge
open PC3072BlockTensor

/-- An interval [a,b) is still all minus; outside it the target word is filled. -/
def sweepFill {n : ℕ} (w : Config n) (a b : ℕ) : Config n :=
  fun i => if i.val < a ∨ b ≤ i.val then w i else .minus

theorem blockSite_nonwrap_val {n k : ℕ} (j : Fin n) (h : j.val+k ≤ n) (i : Fin k) :
    (blockSite j i).val = j.val+i.val := by
  exact Nat.mod_eq_of_lt (by have := i.isLt; omega)

theorem sweepFill_empty_exterior {n : ℕ} (w : Config n) :
    sweepFill w 0 n = fun _ => Spin.minus := by
  funext i
  simp [sweepFill, not_le.mpr i.isLt]

theorem sweepFill_pair_end {n : ℕ} (w : Config n) (a : ℕ)
    (hw : ∀ i : Fin n, i.val = a ∨ i.val = a+1 → w i = .minus) :
    sweepFill w a (a+2) = w := by
  funext i
  by_cases he : i.val < a ∨ a+2 ≤ i.val
  · simp [sweepFill, he]
  · have hi : i.val = a ∨ i.val = a+1 := by omega
    simp [sweepFill, he, hw i hi]

private theorem equal_outside_left {n : ℕ} (w : Config n)
    (a b : ℕ) (h : a+3 ≤ b) (hb : b ≤ n) (j : Fin n) (hj : j.val = a)
    (i : Outside (k := 3) j) :
    sweepFill w a b i.1 = sweepFill w (a+1) b i.1 := by
  have hn : j.val+3 ≤ n := by omega
  have hne : i.val.val ≠ a := by
    intro he
    apply i.property
    refine ⟨0,Fin.ext ?_⟩
    rw [blockSite_nonwrap_val j hn]
    simpa [hj] using he.symm
  have he : i.val.val < a ∨ b ≤ i.val.val ↔ i.val.val < a+1 ∨ b ≤ i.val.val := by omega
  simp only [sweepFill, he]

private theorem equal_outside_right {n : ℕ} (w : Config n)
    (a b : ℕ) (h : a+3 ≤ b) (hb : b ≤ n) (j : Fin n) (hj : j.val = b-3)
    (i : Outside (k := 3) j) :
    sweepFill w a b i.1 = sweepFill w a (b-1) i.1 := by
  have hn : j.val+3 ≤ n := by omega
  have hne : i.val.val ≠ b-1 := by
    intro he
    apply i.property
    refine ⟨2,Fin.ext ?_⟩
    rw [blockSite_nonwrap_val j hn]
    change j.val+2 = i.val.val
    omega
  have he : i.val.val < a ∨ b ≤ i.val.val ↔ i.val.val < a ∨ b-1 ≤ i.val.val := by omega
  simp only [sweepFill, he]

/-- A left step changes only the first coordinate of the current triple. -/
theorem left_sweep_coords {n : ℕ} (w : Config n)
    (a b : ℕ) (h : a+3 ≤ b) (hb : b ≤ n) (j : Fin n) (hj : j.val = a) :
    ∃ o : Outside (k := 3) j → Spin,
      coord (k := 3) j (by omega) (sweepFill w a b) = (![.minus,.minus,.minus], o) ∧
      coord (k := 3) j (by omega) (sweepFill w (a+1) b) = (![w j,.minus,.minus], o) := by
  have hn : j.val+3 ≤ n := by omega
  refine ⟨fun i => sweepFill w a b i.1, ?_, ?_⟩
  · apply Prod.ext
    · funext k
      change sweepFill w a b (blockSite j k) = (![.minus,.minus,.minus] : Config 3) k
      have hval := blockSite_nonwrap_val j hn k
      have hk := k.isLt
      have he : ¬((blockSite j k).val < a ∨ b ≤ (blockSite j k).val) := by omega
      unfold sweepFill
      rw [if_neg he]
      fin_cases k <;> rfl
    · rfl
  · apply Prod.ext
    · funext k
      change sweepFill w (a+1) b (blockSite j k) = (![w j,.minus,.minus] : Config 3) k
      fin_cases k
      · have hval := blockSite_nonwrap_val j hn (0 : Fin 3)
        have hi : blockSite (k := 3) j 0 = j := Fin.ext (by simpa using hval)
        simp [sweepFill, hi, hj]
      · have hval := blockSite_nonwrap_val j hn (1 : Fin 3)
        change (blockSite j (1 : Fin 3)).val = j.val + 1 at hval
        have he : ¬((blockSite j (1 : Fin 3)).val < a+1 ∨ b ≤ (blockSite j (1 : Fin 3)).val) := by omega
        change sweepFill w (a+1) b (blockSite j (1 : Fin 3)) = Spin.minus
        unfold sweepFill
        rw [if_neg he] <;> rfl
      · have hval := blockSite_nonwrap_val j hn (2 : Fin 3)
        change (blockSite j (2 : Fin 3)).val = j.val + 2 at hval
        have he : ¬((blockSite j (2 : Fin 3)).val < a+1 ∨ b ≤ (blockSite j (2 : Fin 3)).val) := by omega
        change sweepFill w (a+1) b (blockSite j (2 : Fin 3)) = Spin.minus
        unfold sweepFill
        rw [if_neg he] <;> rfl
    · funext i
      exact (equal_outside_left w a b h hb j hj i).symm

/-- A right step changes only the last coordinate of the current triple. -/
theorem right_sweep_coords {n : ℕ} (w : Config n)
    (a b : ℕ) (h : a+3 ≤ b) (hb : b ≤ n) (j : Fin n) (hj : j.val = b-3) :
    ∃ o : Outside (k := 3) j → Spin,
      coord (k := 3) j (by omega) (sweepFill w a b) = (![.minus,.minus,.minus], o) ∧
      coord (k := 3) j (by omega) (sweepFill w a (b-1)) =
        (![.minus,.minus,w (blockSite j (2 : Fin 3))], o) := by
  have hn : j.val+3 ≤ n := by omega
  refine ⟨fun i => sweepFill w a b i.1, ?_, ?_⟩
  · apply Prod.ext
    · funext k
      change sweepFill w a b (blockSite j k) = (![.minus,.minus,.minus] : Config 3) k
      have hval := blockSite_nonwrap_val j hn k
      have hk := k.isLt
      have he : ¬((blockSite j k).val < a ∨ b ≤ (blockSite j k).val) := by omega
      unfold sweepFill
      rw [if_neg he]
      fin_cases k <;> rfl
    · rfl
  · apply Prod.ext
    · funext k
      change sweepFill w a (b-1) (blockSite j k) =
        (![.minus,.minus,w (blockSite j (2 : Fin 3))] : Config 3) k
      fin_cases k
      · have hval := blockSite_nonwrap_val j hn (0 : Fin 3)
        change (blockSite j (0 : Fin 3)).val = j.val + 0 at hval
        have he : ¬((blockSite j (0 : Fin 3)).val < a ∨ b-1 ≤ (blockSite j (0 : Fin 3)).val) := by omega
        change sweepFill w a (b-1) (blockSite j (0 : Fin 3)) = Spin.minus
        unfold sweepFill
        rw [if_neg he] <;> rfl
      · have hval := blockSite_nonwrap_val j hn (1 : Fin 3)
        change (blockSite j (1 : Fin 3)).val = j.val + 1 at hval
        have he : ¬((blockSite j (1 : Fin 3)).val < a ∨ b-1 ≤ (blockSite j (1 : Fin 3)).val) := by omega
        change sweepFill w a (b-1) (blockSite j (1 : Fin 3)) = Spin.minus
        unfold sweepFill
        rw [if_neg he] <;> rfl
      · have hval := blockSite_nonwrap_val j hn (2 : Fin 3)
        change (blockSite j (2 : Fin 3)).val = j.val + 2 at hval
        have he : (blockSite j (2 : Fin 3)).val < a ∨ b-1 ≤ (blockSite j (2 : Fin 3)).val := by omega
        change sweepFill w a (b-1) (blockSite j (2 : Fin 3)) = w (blockSite j (2 : Fin 3))
        unfold sweepFill
        rw [if_pos he] <;> rfl
    · funext i
      exact (equal_outside_right w a b h hb j hj i).symm

#print axioms left_sweep_coords
#print axioms right_sweep_coords
end PC3072OfficialBridge
end

-- OfficialBondSweep.lean
section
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
end

-- BondFiberGate.lean
section
open PC003072 Matrix
open scoped Matrix Kronecker
namespace PC3072OfficialBridge
open PC3072BlockTensor
noncomputable section

/-- An arbitrary vector on the ordered block, with exactly one fixed exterior. -/
def fixedExterior {n k : ℕ} (j : Fin n) (hk : k ≤ n)
    (x : Config k → ℂ) (o : Outside (k := k) j → Spin) : Config n → ℂ := by
  classical
  exact fun a => if (coord j hk a).2 = o then x (coord j hk a).1 else 0

theorem embed_vecMulVec_on_reference {n k : ℕ} (j : Fin n) (hk : k ≤ n)
    (x : Config k → ℂ) (t : Config k) (o : Outside (k := k) j → Spin) :
    embedBlock j (Matrix.vecMulVec x (star (Pi.single t (1 : ℂ)))) *ᵥ
      Pi.single ((coord j hk).symm (t,o)) 1 = fixedExterior j hk x o := by
  classical
  let e := coord j hk
  rw [Matrix.mulVec_single_one]
  funext a
  have h := congrFun (congrFun (reindex_embedBlock j hk
    (Matrix.vecMulVec x (star (Pi.single t (1 : ℂ))))) (e a)) (t,o)
  change embedBlock j (Matrix.vecMulVec x (star (Pi.single t (1 : ℂ))))
    (e.symm (e a)) (e.symm (t,o)) =
    (Matrix.vecMulVec x (star (Pi.single t (1 : ℂ)))) (e a).1 t *
      (1 : Matrix (Outside (k := k) j → Spin) (Outside (k := k) j → Spin) ℂ) (e a).2 o at h
  rw [Equiv.symm_apply_apply] at h
  change embedBlock j (Matrix.vecMulVec x (star (Pi.single t (1 : ℂ))))
    a (e.symm (t,o)) = _
  rw [h]
  simp [Matrix.vecMulVec_apply, Matrix.one_apply, fixedExterior, e, mul_ite]

theorem embed_rankOne_fixedExterior {n k : ℕ} (j : Fin n) (hk : k ≤ n)
    (x : Config k → ℂ) (t : Config k) (o : Outside (k := k) j → Spin) (z : Config n) :
    embedBlock j (Matrix.vecMulVec x (star (Pi.single t (1 : ℂ)))) *
      Matrix.vecMulVec (Pi.single ((coord j hk).symm (t,o)) 1) (star (Pi.single z 1)) =
      Matrix.vecMulVec (fixedExterior j hk x o) (star (Pi.single z 1)) := by
  rw [Matrix.mul_vecMulVec, embed_vecMulVec_on_reference]

theorem fixedExterior_rankOne_embed {n k : ℕ} (j : Fin n) (hk : k ≤ n)
    (x : Config k → ℂ) (t : Config k) (o : Outside (k := k) j → Spin) (z : Config n) :
    Matrix.vecMulVec (Pi.single z 1) (star (Pi.single ((coord j hk).symm (t,o)) 1)) *
      embedBlock j (Matrix.vecMulVec (Pi.single t 1) (star x)) =
      Matrix.vecMulVec (Pi.single z 1) (star (fixedExterior j hk x o)) := by
  have h := congrArg Matrix.conjTranspose (embed_rankOne_fixedExterior j hk x t o z)
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_vecMulVec, embedBlock_conjTranspose,
    star_star] using h

theorem sum_fixedExterior_fibers {n k : ℕ} (j : Fin n) (hk : k ≤ n)
    (v : Config n → ℂ) :
    ∑ o : Outside (k := k) j → Spin, fixedExterior j hk (fiber j hk v o) o = v := by
  classical
  funext a
  rw [Finset.sum_apply]
  simp [fixedExterior, fiber]

#print axioms embed_rankOne_fixedExterior
#print axioms fixedExterior_rankOne_embed
#print axioms sum_fixedExterior_fibers
end
end PC3072OfficialBridge
end

-- BondSupportedMatrix.lean
section
open Matrix
open scoped Matrix InnerProductSpace

namespace PC3072OfficialBridge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The complementary sector is the sum of the ranges of the Hermitian
constraints, without an assumption of commutation between them. -/
theorem common_kernel_orthogonal {J : Type*} (Q : J → Matrix ι ι ℂ)
    (hQ : ∀ j, (Q j).IsHermitian) :
    (⨅ j, LinearMap.ker (Q j).toEuclideanLin)ᗮ =
      ⨆ j, LinearMap.range (Q j).toEuclideanLin := by
  have h (j : J) : LinearMap.ker (Q j).toEuclideanLin =
      (LinearMap.range (Q j).toEuclideanLin)ᗮ := by
    rw [LinearMap.orthogonal_range, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, (hQ j).eq]
  simp_rw [h]
  rw [Submodule.iInf_orthogonal, Submodule.orthogonal_orthogonal]

/-- Rank-one factors through a common normalized pivot. -/
theorem rankOne_pivot_factor (x y r : ι → ℂ)
    (hr : star r ⬝ᵥ r = 1) :
    Matrix.vecMulVec x (star r) * Matrix.vecMulVec r (star y) =
      Matrix.vecMulVec x (star y) := by
  rw [Matrix.vecMulVec_mul_vecMulVec, hr, one_smul]

/-- Sum of paired columns of a Hermitian right factor. -/
theorem mul_of_hermitian_right (D E : Matrix ι ι ℂ) (hE : E.IsHermitian) :
    D * E = ∑ k : ι, Matrix.vecMulVec (fun i => D i k) (star (fun i => E i k)) := by
  ext i j
  have h (k : ι) : star (E j k) = E k j := by
    exact congrFun (congrFun hE.eq k) j
  simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, h]

/-- Membership needs just rank-one coverage of the forbidden sector and a
right projection which acts as the identity on the error's domain. -/
theorem supported_error_mem (B : Subalgebra ℂ (Matrix ι ι ℂ))
    (U : Submodule ℂ (ι → ℂ)) (D E : Matrix ι ι ℂ)
    (hE : E.IsHermitian) (hDE : D * E = D)
    (hDcol : ∀ j, (fun i => D i j) ∈ U)
    (hEcol : ∀ j, (fun i => E i j) ∈ U)
    (hrank : ∀ x ∈ U, ∀ y ∈ U, Matrix.vecMulVec x (star y) ∈ B) :
    D ∈ B := by
  rw [← hDE, mul_of_hermitian_right D E hE]
  exact Subalgebra.sum_mem _ fun k _ => hrank _ (hDcol k) _ (hEcol k)

#print axioms common_kernel_orthogonal
#print axioms rankOne_pivot_factor
#print axioms supported_error_mem
end PC3072OfficialBridge
end

-- BondLinkedSpan.lean
section
open Matrix
open scoped Matrix ComplexStarModule
namespace PC3072OfficialBridge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def linkedVectors (B : Subalgebra ℂ (Matrix ι ι ℂ)) (r : ι → ℂ) :
    Submodule ℂ (ι → ℂ) where
  carrier := {x | Matrix.vecMulVec x (star r) ∈ B ∧ Matrix.vecMulVec r (star x) ∈ B}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨h₁,h₂⟩ ⟨h₃,h₄⟩
    refine ⟨?_, ?_⟩
    · rw [Matrix.add_vecMulVec]
      exact B.add_mem h₁ h₃
    · rw [star_add, Matrix.vecMulVec_add]
      exact B.add_mem h₂ h₄
  smul_mem' := by
    rintro c x ⟨h₁,h₂⟩
    refine ⟨?_, ?_⟩
    · rw [Matrix.smul_vecMulVec]
      exact B.smul_mem h₁ c
    · rw [star_smul, Matrix.vecMulVec_smul]
      exact B.smul_mem h₂ (star c)

def linkedStates (B : Subalgebra ℂ (Matrix ι ι ℂ)) (r : ι → ℂ) :
    Submodule ℂ (EuclideanSpace ℂ ι) :=
  (linkedVectors B r).comap (WithLp.linearEquiv 2 ℂ (ι → ℂ)).toLinearMap

theorem linked_rankOne_mem (B : Subalgebra ℂ (Matrix ι ι ℂ)) (r : ι → ℂ)
    (hr : star r ⬝ᵥ r = 1) {x y : ι → ℂ}
    (hx : x ∈ linkedVectors B r) (hy : y ∈ linkedVectors B r) :
    Matrix.vecMulVec x (star y) ∈ B := by
  change Matrix.vecMulVec x (star r) ∈ B ∧ _ at hx
  change _ ∧ Matrix.vecMulVec r (star y) ∈ B at hy
  rw [← rankOne_pivot_factor x y r hr]
  exact B.mul_mem hx.1 hy.2

theorem linked_of_ranges (B : Subalgebra ℂ (Matrix ι ι ℂ)) (r : ι → ℂ)
    {J : Type*} (Q : J → Matrix ι ι ℂ) (hQ : ∀ j, (Q j).IsHermitian)
    (h : ∀ j, LinearMap.range (Q j).toEuclideanLin ≤ linkedStates B r) :
    (⨅ j, LinearMap.ker (Q j).toEuclideanLin)ᗮ ≤ linkedStates B r := by
  rw [common_kernel_orthogonal Q hQ]
  exact iSup_le h

/-- Final generic algebra implication: a Hermitian error that kills the
common kernel belongs to the algebra once every forbidden state is pivot-linked. -/
theorem hermitian_error_mem_of_linked (B : Subalgebra ℂ (Matrix ι ι ℂ)) (r : ι → ℂ)
    (hr : star r ⬝ᵥ r = 1) (K : Submodule ℂ (EuclideanSpace ℂ ι))
    (D : Matrix ι ι ℂ) (hD : D.IsHermitian)
    (hkill : K ≤ LinearMap.ker D.toEuclideanLin)
    (hlink : Kᗮ ≤ linkedStates B r) : D ∈ B := by
  let U := Kᗮ.map (WithLp.linearEquiv 2 ℂ (ι → ℂ)).toLinearMap
  let E : Matrix ι ι ℂ := Matrix.toEuclideanLin.symm Kᗮ.starProjection.toLinearMap
  have heP : E.toEuclideanLin = Kᗮ.starProjection.toLinearMap :=
    LinearEquiv.apply_symm_apply _ _
  have hE : E.IsHermitian := by
    change E.conjTranspose = E
    apply Matrix.toEuclideanLin.injective
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, heP]
    exact Kᗮ.starProjection_isSymmetric.adjoint_eq
  have hsym : D.toEuclideanLin.IsSymmetric := by
    apply (LinearMap.isSymmetric_iff_isSelfAdjoint D.toEuclideanLin).mpr
    apply LinearMap.isSelfAdjoint_iff'.mpr
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hD.eq]
  have hDr : LinearMap.range D.toEuclideanLin ≤ Kᗮ := by
    have e := Submodule.orthogonal_le hkill
    rwa [← hsym.orthogonal_range, Submodule.orthogonal_orthogonal] at e
  have hDE : D * E = D := by
    apply Matrix.toEuclideanLin.injective
    rw [Matrix.toLpLin_mul_same, heP]
    ext v : 1
    have e := congrArg D.toEuclideanLin (K.starProjection_add_starProjection_orthogonal v)
    have hz : D.toEuclideanLin (K.starProjection v) = 0 :=
      LinearMap.mem_ker.mp (hkill (K.starProjection_apply_mem v))
    rw [map_add, hz, zero_add] at e
    exact e
  have hcol (A : Matrix ι ι ℂ) (i : ι) (ha : A.toEuclideanLin (EuclideanSpace.single i 1) ∈ Kᗮ) :
      (fun j => A j i) ∈ U := by
    apply Submodule.mem_map.mpr
    refine ⟨A.toEuclideanLin (EuclideanSpace.single i 1), ha, ?_⟩
    funext j
    change (A *ᵥ (EuclideanSpace.single i (1 : ℂ)).ofLp) j = A j i
    simp [PiLp.ofLp_single, Matrix.mulVec, dotProduct]
  apply supported_error_mem B U D E hE hDE
  · intro i
    exact hcol D i (hDr (LinearMap.mem_range_self _ _))
  · intro i
    apply hcol E i
    rw [heP]
    exact Kᗮ.starProjection_apply_mem _
  · intro x hx y hy
    obtain ⟨x',hx',rfl⟩ := Submodule.mem_map.mp hx
    obtain ⟨y',hy',rfl⟩ := Submodule.mem_map.mp hy
    exact linked_rankOne_mem B r hr (hlink hx') (hlink hy')

#print axioms linked_of_ranges
#print axioms hermitian_error_mem_of_linked
end PC3072OfficialBridge
end

-- BondProjectorRange.lean
section
open PC003072 Matrix
open scoped Matrix
namespace PC3072OfficialBridge
open PC3072BlockTensor

/-- All columns in the range of an embedded projector are linked if its
local rank-one operators are available and each reference exterior is linked. -/
theorem embedded_projector_range_linked {n k : ℕ}
    (B : Subalgebra ℂ (Operator n)) (j : Fin n) (hk : k ≤ n)
    (W : Submodule ℂ (State k)) (t : Config k) (r : Config n)
    (ht : EuclideanSpace.single t (1 : ℂ) ∈ W)
    (hgate : ∀ x ∈ W, ∀ y ∈ W,
      embedBlock j (Matrix.vecMulVec (WithLp.ofLp x) (star (WithLp.ofLp y))) ∈ B)
    (hpivot : ∀ o : Outside (k := k) j → Spin,
      Pi.single ((coord j hk).symm (t,o)) (1 : ℂ) ∈ linkedVectors B (Pi.single r 1)) :
    LinearMap.range (embedBlock j (projector W)).toEuclideanLin ≤
      linkedStates B (Pi.single r 1) := by
  intro v hv
  obtain ⟨u,rfl⟩ := LinearMap.mem_range.mp hv
  change embedBlock j (projector W) *ᵥ u.ofLp ∈ linkedVectors B (Pi.single r 1)
  let f := embedBlock j (projector W) *ᵥ u.ofLp
  have hF (o : Outside (k := k) j → Spin) :
      WithLp.toLp 2 (fiber j hk f o) ∈ W := by
    have h : fiber j hk f o = projector W *ᵥ fiber j hk u.ofLp o := by
      funext a
      exact embedBlock_mulVec_fiber j hk _ _ _ a
    rw [h]
    have hh : (projector W).toEuclideanLin (WithLp.toLp 2 (fiber j hk u.ofLp o)) ∈ W := by
      simpa only [projector, LinearEquiv.apply_symm_apply, ContinuousLinearMap.coe_coe] using
        W.starProjection_apply_mem (WithLp.toLp 2 (fiber j hk u.ofLp o))
    exact hh
  change f ∈ linkedVectors B (Pi.single r 1)
  rw [← sum_fixedExterior_fibers j hk f]
  apply Submodule.sum_mem
  intro o _
  have hL := hgate (WithLp.toLp 2 (fiber j hk f o)) (hF o) (EuclideanSpace.single t 1) ht
  have hR := hgate (EuclideanSpace.single t 1) ht (WithLp.toLp 2 (fiber j hk f o)) (hF o)
  have href := hpivot o
  change Matrix.vecMulVec (Pi.single ((coord j hk).symm (t,o)) 1) (star (Pi.single r 1)) ∈ B ∧
    Matrix.vecMulVec (Pi.single r 1) (star (Pi.single ((coord j hk).symm (t,o)) 1)) ∈ B at href
  have hL' : embedBlock j (Matrix.vecMulVec (fiber j hk f o) (star (Pi.single t 1))) ∈ B := by
    simpa only [WithLp.ofLp_toLp, PiLp.ofLp_single] using hL
  have hR' : embedBlock j (Matrix.vecMulVec (Pi.single t 1) (star (fiber j hk f o))) ∈ B := by
    simpa only [WithLp.ofLp_toLp, PiLp.ofLp_single] using hR
  constructor
  · rw [← embed_rankOne_fixedExterior j hk (fiber j hk f o) t o r]
    exact B.mul_mem hL' href.1
  · rw [← fixedExterior_rankOne_embed j hk (fiber j hk f o) t o r]
    exact B.mul_mem href.2 hR'

#print axioms embedded_projector_range_linked
end PC3072OfficialBridge
end

-- BondReferenceGeometry.lean
section
open PC003072 Matrix
namespace PC3072OfficialBridge
open PC3072BlockTensor

/-- A cyclic interval of three sites always contains two consecutively
labeled sites without crossing the seam, including n=3. -/
theorem triple_contains_ordinary_pair {n : ℕ} (hn : 3 ≤ n) (j : Fin n) :
    ∃ p : ℕ, p+2 ≤ n ∧ ∀ i : Fin n, i.val = p ∨ i.val = p+1 →
      i ∈ Set.range (blockSite (k := 3) j) := by
  have hj := j.isLt
  by_cases h : j.val+2 ≤ n
  · refine ⟨j.val,h,?_⟩
    intro i hi
    rcases hi with e | e
    · refine ⟨0, Fin.ext ?_⟩
      change (j.val+0) % n = i.val
      rw [Nat.add_zero, Nat.mod_eq_of_lt hj, e]
    · refine ⟨1, Fin.ext ?_⟩
      change (j.val+1) % n = i.val
      rw [Nat.mod_eq_of_lt (by omega : j.val+1 < n), e]
  · have hj' : j.val+1 = n := by omega
    refine ⟨0,by omega,?_⟩
    intro i hi
    rcases hi with e | e
    · refine ⟨1,Fin.ext ?_⟩
      change (j.val+1) % n = i.val
      rw [hj', Nat.mod_self, e]
    · refine ⟨2,Fin.ext ?_⟩
      change (j.val+2) % n = i.val
      rw [show j.val+2 = n+1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : 1 < n)]
      omega

/-- Both spins of a nonwrapping length-two interval form such a pair. -/
theorem boundary_pair_is_ordinary {n : ℕ} (j : Fin n) (h : j.val+2 ≤ n) :
    ∀ i : Fin n, i.val = j.val ∨ i.val = j.val+1 →
      i ∈ Set.range (blockSite (k := 2) j) := by
  intro i hi
  rcases hi with e | e
  · refine ⟨0,Fin.ext ?_⟩
    change (j.val+0) % n = i.val
    rw [Nat.add_zero, Nat.mod_eq_of_lt j.isLt, e]
  · refine ⟨1,Fin.ext ?_⟩
    change (j.val+1) % n = i.val
    rw [Nat.mod_eq_of_lt (by omega : j.val+1 < n), e]

theorem allMinus_block_reference {n k : ℕ} (j : Fin n) (hk : k ≤ n)
    (o : Outside (k := k) j → Spin)
    (i : Fin n) (hi : i ∈ Set.range (blockSite (k := k) j)) :
    ((coord j hk).symm (fun _ : Fin k => Spin.minus,o)) i = Spin.minus := by
  obtain ⟨a,rfl⟩ := hi
  have e := congrArg Prod.fst ((coord j hk).apply_symm_apply (fun _ : Fin k => Spin.minus,o))
  exact congrFun e a

#print axioms triple_contains_ordinary_pair
#print axioms boundary_pair_is_ordinary
#print axioms allMinus_block_reference
end PC3072OfficialBridge
end

-- OfficialBondCompletion.lean
section
open PC003072 Matrix
open scoped Matrix
namespace PC3072OfficialBridge
open PC3072BlockTensor
noncomputable section

/-- All actual embedded projectors underlying the registered bond algebra. -/
inductive BondConstraint (bc : Boundary) (n : ℕ) where
  | bulk (j : Fin n) (fits : blockFits bc j 3)
  | edge (openProof : bc = .openEnds) (htwo : 2 ≤ n) (j : Fin n) (right : Bool)
      (fits : if right then j.val+2 = n else j.val = 0)

def constraintOperator {bc : Boundary} {n : ℕ} :
    BondConstraint bc n → Operator n
  | .bulk j _ => embedBlock j bulkProjector
  | .edge _ _ j right _ => embedBlock j (projector (endAllowed right)ᗮ)

theorem constraint_hermitian {bc : Boundary} {n : ℕ} (q : BondConstraint bc n) :
    (constraintOperator q).IsHermitian := by
  cases q with
  | bulk j h =>
    change (embedBlock j (projector tripleScarSpaceᗮ)).conjTranspose = _
    rw [embedBlock_conjTranspose, (projector_hermitian _).eq]
    rfl
  | edge ho hn j right fits =>
    change (embedBlock j (projector (endAllowed right)ᗮ)).conjTranspose = _
    rw [embedBlock_conjTranspose, (projector_hermitian _).eq]
    rfl

theorem pair_pivotLinked_as_vector {bc : Boundary} {n : ℕ} {s : Config n}
    (hs : pivotLinked bc s) :
    Pi.single s (1 : ℂ) ∈ linkedVectors (bondAlgebra bc n) (Pi.single (allMinus n) 1) := by
  change Matrix.vecMulVec _ _ ∈ _ ∧ Matrix.vecMulVec _ _ ∈ _
  have e (x y : Config n) :
      Matrix.vecMulVec (Pi.single x (1 : ℂ)) (star (Pi.single y 1)) = Matrix.single x y 1 := by
    simpa only [PiLp.ofLp_single] using euclidean_single_pair_eq_matrix_single x y
  rw [e, e]
  exact hs

theorem constraint_range_linked {bc : Boundary} {n : ℕ} (hn : 3 ≤ n)
    (q : BondConstraint bc n) :
    LinearMap.range (constraintOperator q).toEuclideanLin ≤
      linkedStates (bondAlgebra bc n) (Pi.single (allMinus n) 1) := by
  cases q with
  | bulk j fits =>
    change LinearMap.range (embedBlock j (projector tripleScarSpaceᗮ)).toEuclideanLin ≤ _
    let t : Config 3 := allMinus 3
    have ht : EuclideanSpace.single t (1 : ℂ) ∈ tripleScarSpaceᗮ := by
      simpa only [doubleMinus_allMinus, t] using doubleMinus_mem_forbidden false .minus
    apply embedded_projector_range_linked (bondAlgebra bc n) j hn _ t (allMinus n) ht
      (fun x hx y hy => bulk_rank_one_mem j fits x y hx hy)
    intro o
    apply pair_pivotLinked_as_vector
    obtain ⟨p,hp,hi⟩ := triple_contains_ordinary_pair hn j
    refine official_sweep_to_pair bc hn _ p hp ?_
    intro i hi'
    exact allMinus_block_reference j hn o i (hi i hi')
  | edge hbc htwo j right fits =>
    subst bc
    change LinearMap.range (embedBlock j (projector (endAllowed right)ᗮ)).toEuclideanLin ≤ _
    let t : Config 2 := fun _ => .minus
    have ht : EuclideanSpace.single t (1 : ℂ) ∈ (endAllowed right)ᗮ := by
      have e : (![Spin.minus,Spin.minus] : Config 2) = t := by funext i; fin_cases i <;> rfl
      simpa [ket₂,e] using allMinusPair_end_forbidden right
    apply embedded_projector_range_linked (bondAlgebra .openEnds n) j htwo _ t (allMinus n) ht
      (fun x hx y hy => end_rank_one_mem htwo j right fits x y hx hy)
    intro o
    have hj : j.val+2 ≤ n := by cases right <;> simp_all <;> omega
    apply pair_pivotLinked_as_vector
    refine official_sweep_to_pair .openEnds hn _ j.val hj ?_
    intro i hi
    exact allMinus_block_reference j htwo o i (boundary_pair_is_ordinary j hj i hi)

def officialCommonKernel (bc : Boundary) (n : ℕ) : Submodule ℂ (State n) :=
  ⨅ q : BondConstraint bc n, LinearMap.ker (constraintOperator q).toEuclideanLin

/-- The global forbidden sector is covered by exact legal local generators,
so a Hermitian error which kills the entire common kernel belongs to B. -/
theorem official_kill_commonKernel_mem {bc : Boundary} {n : ℕ} (hn : 3 ≤ n)
    (D : Operator n) (hD : D.IsHermitian)
    (hkill : officialCommonKernel bc n ≤ LinearMap.ker D.toEuclideanLin) :
    D ∈ bondAlgebra bc n := by
  classical
  refine hermitian_error_mem_of_linked (bondAlgebra bc n) (Pi.single (allMinus n) 1)
    ?_ (officialCommonKernel bc n) D hD hkill ?_
  · rw [dotProduct_single_one]
    change star ((Pi.single (allMinus n) (1 : ℂ) : Config n → ℂ) (allMinus n)) = 1
    simp
  · exact linked_of_ranges _ _ constraintOperator constraint_hermitian (constraint_range_linked hn)

#print axioms constraint_range_linked
#print axioms official_kill_commonKernel_mem
end
end PC3072OfficialBridge
end

-- OfficialKernelScalars.lean
section
open PC003072 Matrix
open scoped Matrix
namespace PC3072OfficialBridge
open PC3072BlockTensor AKLTSingleLiftAux

noncomputable section

def kernelScalars {n : ℕ} (K : Submodule ℂ (State n)) : Subalgebra ℂ (Operator n) where
  carrier := {A | ∃ c : ℂ, ∀ v ∈ K, A.toEuclideanLin v = c • v}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨1, by simp⟩
  add_mem' := by
    rintro A B ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a+b, fun v hv => by
      rw [map_add, LinearMap.add_apply, ha v hv, hb v hv, add_smul]⟩
  mul_mem' := by
    rintro A B ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨b*a, fun v hv => by
      rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, hb v hv, map_smul, ha v hv, smul_smul]⟩
  algebraMap_mem' c := ⟨c, fun v _ => by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply]
    simp⟩

theorem compressed_kill_kernel {n k : ℕ} (j : Fin n) (hk : k ≤ n)
    (P : Operator k) {G : Operator n} (hg : G ∈ compressedAt j P)
    (v : State n) (hv : (embedBlock j P).toEuclideanLin v = 0) :
    G.toEuclideanLin v = 0 := by
  obtain ⟨h, _, rfl⟩ := hg
  simp only [embedBlock_mul j hk, Matrix.toLpLin_mul_same, LinearMap.comp_apply, hv, map_zero]

theorem commonKernel_annihilate {bc : Boundary} {n : ℕ} {v : State n}
    (hv : v ∈ officialCommonKernel bc n) (q : BondConstraint bc n) :
    (constraintOperator q).toEuclideanLin v = 0 :=
  LinearMap.mem_ker.mp
    ((iInf_le (fun q : BondConstraint bc n => LinearMap.ker (constraintOperator q).toEuclideanLin) q) hv)

theorem bond_uniform_on_commonKernel {bc : Boundary} {n : ℕ}
    {A : Operator n} (ha : A ∈ bondAlgebra bc n) :
    ∃ c : ℂ, ∀ v ∈ officialCommonKernel bc n, A.toEuclideanLin v = c • v := by
  have hle : bondAlgebra bc n ≤ kernelScalars (officialCommonKernel bc n) := by
    unfold bondAlgebra
    apply Algebra.adjoin_le
    intro G hG
    refine ⟨0, fun v hv => ?_⟩
    rw [zero_smul]
    rcases hG with ⟨j,fit,h⟩ | h
    · exact compressed_kill_kernel j fit.1 bulkProjector h v
        (commonKernel_annihilate hv (.bulk j fit))
    · by_cases hbc : bc = .openEnds
      · subst bc
        have he : G ∈ endGenerators n := by simpa using h
        obtain ⟨htwo,j,⟨hle,hg⟩ | ⟨hright,hg⟩⟩ := he
        · exact compressed_kill_kernel j htwo leftProjector hg v
            (commonKernel_annihilate hv (.edge rfl htwo j false hle))
        · exact compressed_kill_kernel j htwo rightProjector hg v
            (commonKernel_annihilate hv (.edge rfl htwo j true hright))
      · simpa [hbc] using h
  exact hle ha

theorem official_affine_implies_target {bc : Boundary} {n r : ℕ}
    (hn : 3 ≤ n) (hr : 0 < r) (hfit : r ≤ n) {H : Operator n}
    (hH : H.IsHermitian) (hlocal : IsLocal bc r H) (a c : ℝ)
    (haffine : ∀ v ∈ officialCommonKernel bc n,
      H.toEuclideanLin v = (a : ℂ) • v + (c : ℂ) • (totalZ n).toEuclideanLin v) :
    ∃ (c : ℝ) (K : Operator n), K.IsHermitian ∧ IsLocal bc r K ∧
        K ∈ bondAlgebra bc n ∧ H = (c : ℂ) • totalZ n + K := by
  let D := H - (c : ℂ) • totalZ n - (a : ℂ) • 1
  have hD : D.IsHermitian := by
    change (H - (c : ℂ) • totalZ n - (a : ℂ) • 1).conjTranspose = _
    have hc : star (c : ℂ) = (c : ℂ) := Complex.conj_ofReal c
    have ha : star (a : ℂ) = (a : ℂ) := Complex.conj_ofReal a
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, hc, ha, hH.eq,
      (totalZ_hermitian_aux n).eq, Matrix.conjTranspose_one]
  have hkill : officialCommonKernel bc n ≤ LinearMap.ker D.toEuclideanLin := by
    intro v hv
    apply LinearMap.mem_ker.mpr
    unfold D
    rw [map_sub, LinearMap.sub_apply, map_sub, LinearMap.sub_apply, map_smul,
      LinearMap.smul_apply, map_smul, LinearMap.smul_apply, haffine v hv]
    simp
  have hm := official_kill_commonKernel_mem hn D hD hkill
  have ha : (a : ℂ) • (1 : Operator n) ∈ bondAlgebra bc n :=
    (bondAlgebra bc n).smul_mem (bondAlgebra bc n).one_mem _
  have e : H - (c : ℂ) • totalZ n = D + (a : ℂ) • 1 := by dsimp [D]; abel
  exact assembly_from_bond_membership hH hlocal hr hfit c
    (e ▸ (bondAlgebra bc n).add_mem hm ha)

#print axioms bond_uniform_on_commonKernel
#print axioms official_affine_implies_target
end
end PC3072OfficialBridge
end

-- OfficialLiftWeights.lean
section
open PC003072 Matrix
open scoped Matrix
namespace PC3072OfficialBridge

noncomputable section

/-- Equal-charge common kernel vectors share a single eigenvalue for any
operator in the official lifted algebra. No nonzero assumption is needed. -/
theorem official_lift_shares_charge {bc : Boundary} {n : ℕ} {H : Operator n}
    (hH : H ∈ liftedAlgebra bc n) {v w : State n}
    (hv : v ∈ officialCommonKernel bc n) (hw : w ∈ officialCommonKernel bc n)
    {q : ℂ} (hZv : (totalZ n).toEuclideanLin v = q • v)
    (hZw : (totalZ n).toEuclideanLin w = q • w) :
    ∃ c : ℂ, H.toEuclideanLin v = c • v ∧ H.toEuclideanLin w = c • w := by
  let T : Subalgebra ℂ (Operator n) :=
    { carrier := {A | ∃ c : ℂ, A.toEuclideanLin v = c • v ∧ A.toEuclideanLin w = c • w}
      zero_mem' := ⟨0, by simp⟩
      one_mem' := ⟨1, by simp⟩
      add_mem' := by
        rintro A B ⟨a, av, aw⟩ ⟨b, bv, bw⟩
        exact ⟨a+b, by simp [av,bv,add_smul], by simp [aw,bw,add_smul]⟩
      mul_mem' := by
        rintro A B ⟨a,av,aw⟩ ⟨b,bv,bw⟩
        exact ⟨b*a, by simp [Matrix.toLpLin_mul_same,bv,av,smul_smul],
          by simp [Matrix.toLpLin_mul_same,bw,aw,smul_smul]⟩
      algebraMap_mem' c := ⟨c, by simp [Algebra.algebraMap_eq_smul_one],
        by simp [Algebra.algebraMap_eq_smul_one]⟩ }
  have hsub : liftedAlgebra bc n ≤ T := by
    unfold liftedAlgebra
    apply Algebra.adjoin_le
    intro M hM
    rcases hM with hB | hZ
    · obtain ⟨c,hc⟩ := bond_uniform_on_commonKernel hB
      exact ⟨c,hc v hv,hc w hw⟩
    · rcases Set.mem_singleton_iff.mp hZ with rfl
      exact ⟨q,hZv,hZw⟩
  exact hsub hH

/-- The charge sector supported by a vector exactly specifies its total-Z
eigenvalue; the implication also holds at coordinates where it vanishes. -/
theorem weight_eigen_of_support {n : ℕ} (v : Config n → ℂ) (q : ℂ)
    (hv : ∀ s, v s ≠ 0 → (∑ j : Fin n, spinZ (s j)) = q) :
    (totalZ n).toEuclideanLin (WithLp.toLp 2 v) =
      q • (WithLp.toLp 2 v : State n) := by
  apply WithLp.ofLp_injective 2
  change totalZ n *ᵥ v = q • v
  funext s
  rw [totalZ, Matrix.mulVec_diagonal]
  change (∑ j : Fin n, spinZ (s j)) * v s = q * v s
  by_cases h : v s = 0
  · simp [h]
  · rw [hv s h]

#print axioms official_lift_shares_charge
#print axioms weight_eigen_of_support
end
end PC3072OfficialBridge
end

-- OfficialChargeSymmetry.lean
section
open PC003072 Matrix
open scoped Matrix InnerProductSpace
namespace PC3072OfficialBridge
open PC3072BlockTensor AKLTSingleLiftAux

noncomputable section

theorem embed_totalZ_commute {n k : ℕ} (j : Fin n) (hk : k ≤ n) (A : Operator k)
    (h : Commute (totalZ k) A) : Commute (totalZ n) (embedBlock j A) := by
  apply (charge_zero_off_weight_iff _).mpr
  intro s t hst
  classical
  unfold embedBlock
  split
  next hout =>
    apply (charge_zero_off_weight_iff A).mp h
    intro he
    apply hst
    rw [charge_decomp j hk s, charge_decomp j hk t, he]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [hout i.val i.property]
  next => rfl

theorem totalZ_lin_symmetric (n : ℕ) : (totalZ n).toEuclideanLin.IsSymmetric := by
  apply (LinearMap.isSymmetric_iff_isSelfAdjoint _).mpr
  apply LinearMap.isSelfAdjoint_iff'.mpr
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, (totalZ_hermitian_aux n).eq]

theorem symmetric_orthogonal_stable {n : ℕ} (S : (State n) →ₗ[ℂ] State n) (K : Submodule ℂ (State n))
    (hs : S.IsSymmetric) (hK : ∀ v ∈ K, S v ∈ K) :
    ∀ v ∈ Kᗮ, S v ∈ Kᗮ := by
  intro v hv w hw
  rw [← hs]
  exact hv (S w) (hK w hw)

theorem totalZ_projector_commute {n : ℕ} (K : Submodule ℂ (State n))
    (hK : ∀ v ∈ K, (totalZ n).toEuclideanLin v ∈ K) :
    Commute (totalZ n) (projector K) := by
  let S := (totalZ n).toEuclideanLin
  have ho := symmetric_orthogonal_stable S K (totalZ_lin_symmetric n) hK
  change totalZ n * projector K = projector K * totalZ n
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same]
  simp only [projector, LinearEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro v
  change S (K.starProjection v) = K.starProjection (S v)
  symm
  apply K.eq_starProjection_of_mem_orthogonal (hK _ (Submodule.coe_mem _))
  rw [← map_sub]
  exact ho _ (K.sub_starProjection_mem_orthogonal v)

theorem totalZ_stable_span_of_eigen {n : ℕ} (G : Set (State n))
    (hg : ∀ v ∈ G, ∃ c : ℂ, (totalZ n).toEuclideanLin v = c • v) :
    ∀ v ∈ Submodule.span ℂ G, (totalZ n).toEuclideanLin v ∈ Submodule.span ℂ G := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c,hc⟩ := hg x hx
    rw [hc]
    exact (Submodule.span ℂ G).smul_mem c (Submodule.subset_span hx)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact (Submodule.span ℂ G).add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact (Submodule.span ℂ G).smul_mem c hx

theorem ket2_charge (a b : Spin) :
    (totalZ 2).toEuclideanLin (ket₂ a b) = (spinZ a + spinZ b) • ket₂ a b := by
  apply WithLp.ofLp_injective 2
  change totalZ 2 *ᵥ (ket₂ a b).ofLp = (spinZ a + spinZ b) • (ket₂ a b).ofLp
  classical
  unfold ket₂
  rw [PiLp.ofLp_single, totalZ, Matrix.diagonal_mulVec_single]
  simp [Fin.sum_univ_two]
  funext s
  by_cases h : s = (![a,b] : Config 2) <;> simp [Pi.single_apply, h]

theorem spinTwo_charge_stable :
    ∀ v ∈ spinTwoSpace, (totalZ 2).toEuclideanLin v ∈ spinTwoSpace := by
  unfold spinTwoSpace
  apply totalZ_stable_span_of_eigen
  intro v hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact ⟨2, by norm_num [spinZ] at *; convert ket2_charge .plus .plus using 1 <;> norm_num [spinZ]⟩
  · exact ⟨1, by simp [map_add, ket2_charge, spinZ]⟩
  · exact ⟨0, by simp [map_add, map_smul, ket2_charge, spinZ]⟩
  · exact ⟨-1, by simp [map_add, ket2_charge, spinZ, smul_add]⟩
  · exact ⟨-2, by convert ket2_charge .minus .minus using 1 <;> norm_num [spinZ]⟩

theorem end_charge_stable (right : Bool) :
    ∀ v ∈ endAllowed right, (totalZ 2).toEuclideanLin v ∈ endAllowed right := by
  unfold endAllowed
  apply totalZ_stable_span_of_eigen
  intro v hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl
  · exact ⟨1, by simp [map_sub,ket2_charge,spinZ]⟩
  · exact ⟨0, by cases right <;> simp [map_sub,ket2_charge,spinZ]⟩
  · exact ⟨2, by norm_num [spinZ] at *; convert ket2_charge .plus .plus using 1 <;> norm_num [spinZ]⟩

theorem ground_charge_stable :
    ∀ v ∈ threeSiteGround, (totalZ 3).toEuclideanLin v ∈ threeSiteGround := by
  intro v hv
  let A := embedBlock (0 : Fin 3) (projector spinTwoSpace)
  let B := embedBlock (1 : Fin 3) (projector spinTwoSpace)
  have hl := totalZ_projector_commute spinTwoSpace spinTwo_charge_stable
  have ha := embed_totalZ_commute (0 : Fin 3) (by decide) _ hl
  have hb := embed_totalZ_commute (1 : Fin 3) (by decide) _ hl
  have hc : Commute (totalZ 3) (A + B) := ha.add_right hb
  have he : ((A+B).toEuclideanLin ∘ₗ (totalZ 3).toEuclideanLin) =
      (totalZ 3).toEuclideanLin ∘ₗ (A+B).toEuclideanLin := by
    rw [← Matrix.toLpLin_mul_same, ← Matrix.toLpLin_mul_same, hc.eq]
  have hz : (A+B).toEuclideanLin v = 0 := LinearMap.mem_ker.mp hv
  apply LinearMap.mem_ker.mpr
  change ((A+B).toEuclideanLin ∘ₗ (totalZ 3).toEuclideanLin) v = 0
  rw [he, LinearMap.comp_apply, hz, map_zero]


theorem raising_charge_support (s t : Config 3)
    (h : chainCharge s ≠ chainCharge t + 2) : tripleRaising s t = 0 := by
  classical
  simp only [tripleRaising, Matrix.sum_apply, Matrix.smul_apply]
  apply Finset.sum_eq_zero
  intro j _
  change _ * embedBlock j raiseSquared s t = 0
  suffices e : embedBlock j raiseSquared s t = 0 by simp [e]
  unfold embedBlock
  split
  next hout =>
    unfold raiseSquared
    split
    next he =>
      exfalso
      apply h
      have H : (∑ i : Outside (k:=1) j, spinZ (s i.val)) =
          ∑ i : Outside (k:=1) j, spinZ (t i.val) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hout i.val i.property]
      rw [charge_decomp j (by decide : 1 ≤ 3) s, charge_decomp j (by decide : 1 ≤ 3) t, H]
      rcases he with ⟨ha,hb⟩
      simp [chainCharge, Fin.sum_univ_one, ha,hb,spinZ]
      ring
    next => rfl
  next => rfl

theorem raising_weight_commutator :
    totalZ 3 * tripleRaising = tripleRaising * totalZ 3 + (2 : ℂ) • tripleRaising := by
  classical
  ext s t
  change (Matrix.diagonal (chainCharge (n:=3)) * tripleRaising : Operator 3) s t =
    (tripleRaising * Matrix.diagonal (chainCharge (n:=3)) + (2 : ℂ) • tripleRaising : Operator 3) s t
  rw [Matrix.diagonal_mul, Matrix.add_apply, Matrix.mul_diagonal, Matrix.smul_apply]
  change chainCharge s * tripleRaising s t =
    tripleRaising s t * chainCharge t + 2 * tripleRaising s t
  by_cases hs : chainCharge s = chainCharge t + 2
  · rw [hs]; ring
  · rw [raising_charge_support s t hs]; simp

theorem raising_pow_weight_commutator (m : ℕ) :
    totalZ 3 * tripleRaising ^ m =
      tripleRaising ^ m * totalZ 3 + (2 * (m : ℂ)) • tripleRaising ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, ih, add_mul, Matrix.smul_mul, mul_assoc _ (totalZ 3),
      raising_weight_commutator, mul_add, ← mul_assoc, Matrix.mul_smul, add_assoc, ← add_smul]
    push_cast
    congr 1
    ring

theorem scar_charge_stable :
    ∀ v ∈ tripleScarSpace, (totalZ 3).toEuclideanLin v ∈ tripleScarSpace := by
  have h : tripleScarSpace.map (totalZ 3).toEuclideanLin ≤ tripleScarSpace := by
    unfold tripleScarSpace
    rw [Submodule.map_iSup]
    apply iSup_le
    intro m
    rintro x ⟨y,⟨u,hu,rfl⟩,rfl⟩
    have e := congrArg (fun A : Operator 3 => A.toEuclideanLin u) (raising_pow_weight_commutator m)
    simp only [Matrix.toLpLin_mul_same, LinearMap.comp_apply, map_add, LinearMap.add_apply,
      map_smul, LinearMap.smul_apply] at e
    rw [e]
    have hin : threeSiteGround.map (tripleRaising ^ m).toEuclideanLin ≤
        ⨆ k : ℕ, threeSiteGround.map (tripleRaising ^ k).toEuclideanLin :=
      le_iSup (fun k : ℕ => threeSiteGround.map (tripleRaising ^ k).toEuclideanLin) m
    exact Submodule.add_mem _ (hin (Submodule.mem_map_of_mem (ground_charge_stable u hu)))
      (Submodule.smul_mem _ _ (hin (Submodule.mem_map_of_mem hu)))
  intro v hv
  exact h (Submodule.mem_map_of_mem hv)

theorem bulk_charge_commute : Commute (totalZ 3) bulkProjector :=
  totalZ_projector_commute _ (symmetric_orthogonal_stable _ _ (totalZ_lin_symmetric 3)
    scar_charge_stable)

theorem end_projector_charge_commute (r : Bool) :
    Commute (totalZ 2) (projector (endAllowed r)ᗮ) :=
  totalZ_projector_commute _ (symmetric_orthogonal_stable _ _ (totalZ_lin_symmetric 2)
    (end_charge_stable r))

theorem all_constraints_charge_commute {bc : Boundary} {n : ℕ} (q : BondConstraint bc n) :
    Commute (totalZ n) (constraintOperator q) := by
  cases q with
  | bulk j h => exact embed_totalZ_commute j h.1 _ bulk_charge_commute
  | edge e hk j r f => exact embed_totalZ_commute j hk _ (end_projector_charge_commute r)

theorem commonKernel_weightPart {bc : Boundary} {n : ℕ} {v : State n}
    (hv : v ∈ officialCommonKernel bc n) (w : ℂ) :
    WithLp.toLp 2 (weightPart w v.ofLp) ∈ officialCommonKernel bc n := by
  apply (Submodule.mem_iInf (fun q : BondConstraint bc n =>
    LinearMap.ker (constraintOperator q).toEuclideanLin)).mpr
  intro q
  apply LinearMap.mem_ker.mpr
  apply WithLp.ofLp_injective 2
  change constraintOperator q *ᵥ weightPart w v.ofLp = 0
  rw [weightPart_mulVec_of_commute _ (all_constraints_charge_commute q)]
  have hz : constraintOperator q *ᵥ v.ofLp = 0 := congrArg WithLp.ofLp (commonKernel_annihilate hv q)
  rw [hz]
  funext s
  simp [weightPart]

#print axioms commonKernel_weightPart

#print axioms totalZ_projector_commute
#print axioms spinTwo_charge_stable
#print axioms end_charge_stable
#print axioms ground_charge_stable
end
end PC3072OfficialBridge
end

-- OpenChain.lean
section
/-! PC-3072, PROOF.md §2. The word arguments below use exactly the
existing WordReduction conventions. For a physical chain of length N, extend
its amplitudes by zero on words of any other length. The boundary span and
bulk rewrite assumptions are the interfaces to the official projectors.
The proof has no right-boundary, parity, or translation-invariance assumption.
This source has not yet been compiled in the collaboration thread. -/
namespace PC3072WordReduction
open Letter
namespace OpenChain

/-- The three literal left-end allowed vectors, in the normalized physical
spin basis. Nonzero overall normalization of each column is immaterial. -/
def leftA : Letter → Letter → ℂ
  | plus, zero => 1
  | zero, plus => -1
  | _, _ => 0

def leftB : Letter → Letter → ℂ
  | plus, minus => 1
  | zero, zero => -1
  | _, _ => 0

def leftC : Letter → Letter → ℂ
  | plus, plus => 1
  | _, _ => 0

/-- Necessary left-boundary equations, for each fixed unchanged suffix. -/
structure LeftBoundary (f : Word → ℂ) : Prop where
  minusFirst (a : Letter) (v : Word) : f (minus :: a :: v) = 0
  zeroMinus (v : Word) : f (zero :: minus :: v) = 0
  plusMinus (v : Word) : f (plus :: minus :: v) = - f (zero :: zero :: v)

/-- Derive the left equations directly from the literal allowed span.
For an out-of-length word the three scalars can all be taken to be zero. -/
theorem leftBoundary_of_span {f : Word → ℂ}
    (span : ∀ v : Word, ∃ a b c : ℂ, ∀ x y : Letter,
      f (x :: y :: v) = a * leftA x y + b * leftB x y + c * leftC x y) :
    LeftBoundary f := by
  constructor
  · intro x v
    obtain ⟨a,b,c,h⟩ := span v
    cases x <;> simp [h, leftA, leftB, leftC]
  · intro v
    obtain ⟨a,b,c,h⟩ := span v
    simp [h, leftA, leftB, leftC]
  · intro v
    obtain ⟨a,b,c,h⟩ := span v
    simp [h, leftA, leftB, leftC]

/-- Fixed-length version for the official amplitude function extended by zero.
Only physical suffixes of length N-2 need to satisfy the boundary span. -/
theorem leftBoundary_of_fixed_span {f : Word → ℂ} (N : ℕ)
    (outside : ∀ w : Word, w.length ≠ N → f w = 0)
    (span : ∀ v : Word, v.length + 2 = N →
      ∃ a b c : ℂ, ∀ x y : Letter,
        f (x :: y :: v) = a * leftA x y + b * leftB x y + c * leftC x y) :
    LeftBoundary f := by
  apply leftBoundary_of_span
  intro v
  by_cases h : v.length + 2 = N
  · exact span v h
  · refine ⟨0,0,0,?_⟩
    intro x y
    have hn : (x :: y :: v).length ≠ N := by simpa [Nat.add_assoc] using h
    simp [outside _ hn]

/-- In the normalized spin basis the *bulk* coefficient is 2, whereas
the left-end allowed vector has relative coefficient -1. -/
theorem left_m0_cancel (x y z : ℂ) (hleft : x = -z)
    (hforbid : y = 0) (hbulk : x + y + 2*z = 0) : x = 0 ∧ z = 0 := by
  have hz : z = 0 := by linear_combination hbulk - hleft - hforbid
  exact ⟨by rw [hleft, hz, neg_zero], hz⟩

/-- Both +- and 00 at the left end vanish, by the bulk two-site equation
embedded in the first triple. It is essential that its coefficient is 2. -/
theorem left_pm_zz {f : Word → ℂ} (B : LeftBoundary f)
    (Z : ZeroRules f) (v : Word) :
    f (plus :: minus :: v) = 0 ∧ f (zero :: zero :: v) = 0 := by
  apply left_m0_cancel _ _ _ (B.plusMinus v) (B.minusFirst plus v)
  simpa using Z.zz [] v

/-- Every minus at either of the first two physical positions is killed. -/
theorem left_second_minus {f : Word → ℂ} (B : LeftBoundary f)
    (Z : ZeroRules f) (a : Letter) (v : Word) : f (a :: minus :: v) = 0 := by
  cases a with
  | plus => exact (left_pm_zz B Z v).1
  | zero => exact B.zeroMinus v
  | minus => exact B.minusFirst minus v

/-- Induction on the distance of a marked minus from the left boundary.
The prefix is stored in reverse order to expose the previous two letters.
Every rewrite has exactly the same physical length. The marked minus
need not be the first minus: if an earlier minus is found, mark that one. -/
private theorem minus_rev_aux {f : Word → ℂ} (B : LeftBoundary f)
    (R : Rules f) (Z : ZeroRules f) (S : OneMinusRules f) (n : ℕ) :
    ∀ u v : Word, u.length = n → 2 ≤ (u.reverse ++ minus :: v).length →
      f (u.reverse ++ minus :: v) = 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u v hu hl
    cases u with
    | nil =>
      cases v with
      | nil => simp at hl
      | cons a t => simpa using B.minusFirst a t
    | cons a t =>
      cases a with
      | minus =>
        simpa [List.reverse_cons, List.append_assoc] using R.mm t.reverse v
      | zero =>
        have hlt : t.length < n := by simp at hu; omega
        have hlen : 2 ≤ (t.reverse ++ minus :: zero :: v).length := by
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hl
        have h := ih t.length hlt t (zero :: v) rfl hlen
        have h' : f (t.reverse ++ [minus,zero] ++ v) = 0 := by
          simpa [List.append_assoc] using h
        have e := R.mz t.reverse v
        rw [h'] at e
        have hz := neg_eq_zero.mp e.symm
        simpa [List.reverse_cons, List.append_assoc] using hz
      | plus =>
        cases t with
        | nil => simpa using left_second_minus B Z plus v
        | cons b s =>
          cases b with
          | minus =>
            have hlt : s.length < n := by simp at hu; omega
            have hlen : 2 ≤ (s.reverse ++ minus :: plus :: minus :: v).length := by
              simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hl
            have h := ih s.length hlt s (plus :: minus :: v) rfl hlen
            simpa [List.reverse_cons, List.append_assoc] using h
          | plus =>
            have hlt : s.length < n := by simp at hu; omega
            have hlen : 2 ≤ (s.reverse ++ minus :: plus :: plus :: v).length := by
              simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hl
            have h := ih s.length hlt s (plus :: plus :: v) rfl hlen
            have h' : f (s.reverse ++ [minus,plus,plus] ++ v) = 0 := by
              simpa [List.append_assoc] using h
            have e := R.mpp s.reverse v
            rw [h'] at e
            simpa [List.reverse_cons, List.append_assoc] using e.symm
          | zero =>
            have hlt : (plus :: s).length < n := by simp at hu ⊢; omega
            have hlen : 2 ≤ ((plus :: s).reverse ++ minus :: zero :: v).length := by
              simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hl
            have h := ih (plus :: s).length hlt (plus :: s) (zero :: v) rfl hlen
            have h' : f (s.reverse ++ [plus,minus,zero] ++ v) = 0 := by
              simpa [List.reverse_cons, List.append_assoc] using h
            have e := S.zpm s.reverse v
            rw [h'] at e
            simpa [List.reverse_cons, List.append_assoc] using e

/-- All words containing a minus have zero amplitude, not just one-minus
words. The theorem needs only the actual length of the word to be ≥ 2. -/
theorem minus_vanish {f : Word → ℂ} (B : LeftBoundary f) (R : Rules f)
    (Z : ZeroRules f) (S : OneMinusRules f) (w : Word)
    (hl : 2 ≤ w.length) (hm : minus ∈ w) : f w = 0 := by
  obtain ⟨u,v,_,rfl⟩ := first_minus w hm
  have hlen : 2 ≤ (u.reverse.reverse ++ minus :: v).length := by simpa using hl
  simpa using minus_rev_aux B R Z S u.reverse.length u.reverse v rfl hlen

/-- Two or more zeros are killed after all minus words are killed.
Reuse the already-developed arbitrary-gap lemma from WordReduction. -/
theorem many_zero_vanish {f : Word → ℂ} (B : LeftBoundary f) (R : Rules f)
    (Z : ZeroRules f) (S : OneMinusRules f) (N : ℕ) (hN : 2 ≤ N)
    (w : Word) (hlen : w.length = N) (hn : negs w = 0)
    (h : 2 ≤ w.count zero) : f w = 0 := by
  have one : ∀ a : Word, a.length = N → negs a = 1 → f a = 0 := by
    intro a ha hc
    have hm : minus ∈ a := List.count_pos_iff.mp (by unfold negs at hc; omega)
    exact minus_vanish B R Z S a (by omega) hm
  have hz : zero ∈ w := List.count_pos_iff.mp (by omega)
  obtain ⟨u,t,hu,rfl⟩ := first_zero w hz
  have he : u.count zero = 0 := List.count_eq_zero_of_not_mem hu
  have ht : zero ∈ t := List.count_pos_iff.mp (by simp only [List.count_append, List.count_cons_self, he, zero_add] at h; omega)
  obtain ⟨g,v,hg,rfl⟩ := first_zero t ht
  have hgm : minus ∉ g := by
    apply List.count_eq_zero.mp
    change negs g = 0
    simp at hn
    omega
  rw [all_plus g hgm hg] at hn hlen ⊢
  exact eliminate_two_zero Z N one g.length u v hlen hn

/-- Main support theorem: every disallowed physical configuration vanishes.
This is a fixed-length statement for every N ≥ 2 (in the actual bulk
embedding the physical chain has N ≥ 3). -/
theorem open_bad_word_zero {f : Word → ℂ} (B : LeftBoundary f) (R : Rules f)
    (Z : ZeroRules f) (S : OneMinusRules f) (N : ℕ) (hN : 2 ≤ N)
    (w : Word) (hlen : w.length = N)
    (hbad : minus ∈ w ∨ 2 ≤ w.count zero) : f w = 0 := by
  by_cases hm : minus ∈ w
  · exact minus_vanish B R Z S w (by omega) hm
  · have hn : negs w = 0 := List.count_eq_zero_of_not_mem hm
    exact many_zero_vanish B R Z S N hN w hlen hn (hbad.resolve_left hm)

/-- Nonzero coefficients have only plus letters, except possibly one zero. -/
theorem open_support {f : Word → ℂ} (B : LeftBoundary f) (R : Rules f)
    (Z : ZeroRules f) (S : OneMinusRules f) (N : ℕ) (hN : 2 ≤ N)
    (w : Word) (hlen : w.length = N) (hne : f w ≠ 0) :
    minus ∉ w ∧ w.count zero ≤ 1 := by
  constructor
  · intro hm
    exact hne (open_bad_word_zero B R Z S N hN w hlen (Or.inl hm))
  · by_contra h
    exact hne (open_bad_word_zero B R Z S N hN w hlen (Or.inr (by omega)))

/-- Explicit two-class form of the support statement. No claim about the
number of independent single-zero amplitudes is required or made. -/
theorem open_support_cases {f : Word → ℂ} (B : LeftBoundary f) (R : Rules f)
    (Z : ZeroRules f) (S : OneMinusRules f) (N : ℕ) (hN : 2 ≤ N)
    (w : Word) (hlen : w.length = N) (hne : f w ≠ 0) :
    w = List.replicate N plus ∨
      ∃ i j : ℕ, i+j+1 = N ∧
        w = List.replicate i plus ++ zero :: List.replicate j plus := by
  obtain ⟨hm,hz⟩ := open_support B R Z S N hN w hlen hne
  by_cases hz' : zero ∈ w
  · obtain ⟨u,v,hu,rfl⟩ := first_zero w hz'
    have huc : u.count zero = 0 := List.count_eq_zero_of_not_mem hu
    have hvc : v.count zero = 0 := by simp [huc] at hz; omega
    have hvz : zero ∉ v := List.count_eq_zero.mp hvc
    have hum : minus ∉ u := by
      intro h
      exact hm (by simp [h])
    have hvm : minus ∉ v := by
      intro h
      exact hm (by simp [h])
    refine Or.inr ⟨u.length, v.length, ?_, ?_⟩
    · simp at hlen; omega
    · rw [← all_plus u hum hu, ← all_plus v hvm hvz]
  · exact Or.inl (by simpa [hlen] using all_plus w hm hz')

#print axioms leftBoundary_of_span
#print axioms leftBoundary_of_fixed_span
#print axioms left_m0_cancel
#print axioms minus_vanish
#print axioms many_zero_vanish
#print axioms open_bad_word_zero
#print axioms open_support
#print axioms open_support_cases
end OpenChain
end PC3072WordReduction
end

-- OfficialOpenRows.lean
section
open PC003072 Matrix
open scoped Matrix
namespace PC3072OfficialBridge
open PC3072BlockTensor PC3072WordReduction PC3072WordReduction.Letter

noncomputable section
variable {n : ℕ} (hn : 3 ≤ n) (v : State n)
  (hv : ∀ j : Fin n, j.val+3 ≤ n → embedBlock j bulkProjector *ᵥ v.ofLp = 0)

include hn hv in
theorem official_open_row (u w : Word) (i : Fin 25) :
    ((testPattern i).map fun (s,c) => (c : ℂ) * cutAmp v.ofLp 0 (u ++ tripleWord s ++ w)).sum = 0 := by
  by_cases h : u.length + 3 + w.length = n
  · let j := cutSite (by omega : 0 < n) u.length
    have hj : j.val = u.length := Nat.mod_eq_of_lt (by omega)
    have hvanish : embedBlock j bulkProjector *ᵥ v.ofLp = 0 :=
      hv j (by omega)
    obtain ⟨o,ho⟩ := front_fiber hn u.length v.ofLp (w ++ u) (by simp; omega)
    have he := official_bulk_pattern (cutSite (by omega : 0 < n) u.length) hn v.ofLp hvanish o i
    simp_rw [ho] at he
    have hc (s : Config 3) : cutAmp v.ofLp 0 (u ++ tripleWord s ++ w) =
        cutAmp v.ofLp u.length (tripleWord s ++ (w ++ u)) := by
      simpa only [List.append_assoc, Nat.zero_add] using
        cutAmp_rotate v.ofLp 0 u (tripleWord s ++ w)
    simpa only [hc] using he
  · have he (s : Config 3) : cutAmp v.ofLp 0 (u ++ tripleWord s ++ w) = 0 := by
      rw [cutAmp,dif_neg]
      simp only [List.length_append,tripleWord_length]
      exact h
    simp only [← List.append_assoc, he,mul_zero]
    induction testPattern i <;> simp_all

include hn hv in
private theorem open_pair (u w : Word) :
    cutAmp v.ofLp 0 (u ++ [minus,minus] ++ w) = 0 ∧
    cutAmp v.ofLp 0 (u ++ [minus,zero] ++ w) = -cutAmp v.ofLp 0 (u ++ [zero,minus] ++ w) ∧
    cutAmp v.ofLp 0 (u ++ [plus,minus] ++ w) + cutAmp v.ofLp 0 (u ++ [minus,plus] ++ w) +
      2 * cutAmp v.ofLp 0 (u ++ [zero,zero] ++ w) = 0 := by
  cases w with
  | cons x w =>
    cases x
    · have e0 := official_open_row hn v hv u w 2
      have e1 := official_open_row hn v hv u w 8
      have e2 := official_open_row hn v hv u w 14
      simp [testPattern] at e0 e1 e2
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      refine ⟨e0, ?_, ?_⟩
      · linear_combination e1
      · linear_combination e2
    · have e0 := official_open_row hn v hv u w 1
      have e1 := official_open_row hn v hv u w 7
      have e2 := official_open_row hn v hv u w 13
      simp [testPattern] at e0 e1 e2
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      refine ⟨e0, ?_, ?_⟩
      · linear_combination e1
      · linear_combination e2
    · have e0 := official_open_row hn v hv u w 0
      have e1 := official_open_row hn v hv u w 6
      have e2 := official_open_row hn v hv u w 12
      simp [testPattern] at e0 e1 e2
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      refine ⟨e0, ?_, ?_⟩
      · linear_combination e1
      · linear_combination e2
  | nil =>
    induction u using List.reverseRecOn with
    | nil =>
      have he : 2 ≠ n := by omega
      simp [cutAmp, he]
    | append_singleton u x ih =>
      cases x
      · have e0 := official_open_row hn v hv u [] 5
        have e1 := official_open_row hn v hv u [] 11
        have e2 := official_open_row hn v hv u [] 17
        simp [testPattern] at e0 e1 e2
        simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
        refine ⟨e0, ?_, ?_⟩
        · linear_combination e1
        · linear_combination e2
      · have e0 := official_open_row hn v hv u [] 4
        have e1 := official_open_row hn v hv u [] 10
        have e2 := official_open_row hn v hv u [] 16
        simp [testPattern] at e0 e1 e2
        simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
        refine ⟨e0, ?_, ?_⟩
        · linear_combination e1
        · linear_combination e2
      · have e0 := official_open_row hn v hv u [] 3
        have e1 := official_open_row hn v hv u [] 9
        have e2 := official_open_row hn v hv u [] 15
        simp [testPattern] at e0 e1 e2
        simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
        refine ⟨e0, ?_, ?_⟩
        · linear_combination e1
        · linear_combination e2

include hn hv in
private theorem open_triple (u w : Word) :
    cutAmp v.ofLp 0 (u ++ [minus,plus,plus] ++ w) = cutAmp v.ofLp 0 (u ++ [plus,plus,minus] ++ w) ∧
    cutAmp v.ofLp 0 (u ++ [minus,plus,zero] ++ w) = cutAmp v.ofLp 0 (u ++ [zero,minus,plus] ++ w) ∧
    cutAmp v.ofLp 0 (u ++ [minus,plus,minus] ++ w) = 2 * cutAmp v.ofLp 0 (u ++ [zero,minus,zero] ++ w) ∧
    cutAmp v.ofLp 0 (u ++ [zero,plus,plus] ++ w) = -cutAmp v.ofLp 0 (u ++ [plus,plus,zero] ++ w) ∧
    2 * cutAmp v.ofLp 0 (u ++ [zero,plus,zero] ++ w) + cutAmp v.ofLp 0 (u ++ [plus,plus,minus] ++ w) -
      cutAmp v.ofLp 0 (u ++ [plus,minus,plus] ++ w) = 0 ∧
    cutAmp v.ofLp 0 (u ++ [zero,plus,minus] ++ w) = cutAmp v.ofLp 0 (u ++ [plus,minus,zero] ++ w) ∧
    cutAmp v.ofLp 0 (u ++ [plus,zero,zero] ++ w) = cutAmp v.ofLp 0 (u ++ [zero,zero,plus] ++ w) := by
  have e18 := official_open_row hn v hv u w 18
  have e19 := official_open_row hn v hv u w 19
  have e20 := official_open_row hn v hv u w 20
  have e21 := official_open_row hn v hv u w 21
  have e22 := official_open_row hn v hv u w 22
  have e23 := official_open_row hn v hv u w 23
  have e24 := official_open_row hn v hv u w 24
  simp [testPattern] at e18 e19 e20 e21 e22 e23 e24
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination -e19
  · linear_combination -e21
  · linear_combination e23
  · linear_combination e20
  · linear_combination e24
  · linear_combination e22
  · linear_combination -e18


include hn hv in
theorem official_open_rules :
    Rules (cutAmp v.ofLp 0) ∧ ZeroRules (cutAmp v.ofLp 0) ∧ OneMinusRules (cutAmp v.ofLp 0) := by
  refine ⟨⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_⟩⟩
  · exact fun u w => (open_pair hn v hv u w).1
  · exact fun u w => (open_pair hn v hv u w).2.1
  · exact fun u w => (open_triple hn v hv u w).1
  · exact fun u w => (open_triple hn v hv u w).2.1
  · exact fun u w => (open_triple hn v hv u w).2.2.1
  · exact fun u w => (open_triple hn v hv u w).2.2.2.1
  · exact fun u w => (open_pair hn v hv u w).2.2
  · exact fun u w => (open_triple hn v hv u w).2.2.2.2.1
  · exact fun u w => (open_triple hn v hv u w).2.2.2.2.2.1
#print axioms official_open_rules
end
end PC3072OfficialBridge
end

-- OfficialOpenLeft.lean
section
open PC003072 Matrix
open scoped Matrix
namespace PC3072OfficialBridge
open PC3072BlockTensor PC3072CyclicGeometry PC3072WordReduction
open PC3072WordReduction.Letter OpenChain

noncomputable section
variable {n : ℕ} (hn : 3 ≤ n) (v : State n)
  (hv : v ∈ officialCommonKernel .openEnds n)

include hn hv in
theorem left_end_fiber_in_span (o : Outside (k:=2) (⟨0, by omega⟩ : Fin n) → Spin) :
    WithLp.toLp 2 (fiber (⟨0, by omega⟩ : Fin n) (by omega : 2 ≤ n) v.ofLp o)
      ∈ endAllowed false := by
  let j : Fin n := ⟨0, by omega⟩
  let p : State 2 := WithLp.toLp 2 (fiber j (by omega : 2 ≤ n) v.ofLp o)
  have h := commonKernel_annihilate hv (.edge rfl (by omega) j false rfl)
  change (embedBlock j (projector (endAllowed false)ᗮ)).toEuclideanLin v = 0 at h
  have hz : (embedBlock j (projector (endAllowed false)ᗮ)) *ᵥ v.ofLp = 0 :=
    congrArg WithLp.ofLp h
  have hlocal : projector (endAllowed false)ᗮ *ᵥ p.ofLp = 0 := by
    funext a
    change (projector (endAllowed false)ᗮ *ᵥ fiber j (by omega : 2 ≤ n) v.ofLp o) a = 0
    rw [← embedBlock_mulVec_fiber, hz]
    rfl
  have hp : (endAllowed false)ᗮ.starProjection p = 0 := by
    have h' := congrArg (WithLp.toLp 2) hlocal
    simpa only [projector, LinearEquiv.apply_symm_apply, ContinuousLinearMap.coe_coe] using
      (show (projector (endAllowed false)ᗮ).toEuclideanLin p = 0 from h')
  simpa using (Submodule.starProjection_apply_eq_zero_iff _).mp hp

theorem left_span_equations (p : State 2) (hp : p ∈ endAllowed false) :
    (∀ x : Spin, p.ofLp ![.minus,x] = 0) ∧
    p.ofLp ![.zero,.minus] = 0 ∧ p.ofLp ![.plus,.minus] = -p.ofLp ![.zero,.zero] := by
  unfold endAllowed at hp
  induction hp using Submodule.span_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Bool.false_eq_true, if_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals
      refine ⟨?_, ?_, ?_⟩
      · intro s
        cases s <;> simp [ket₂, PiLp.ofLp_single, Pi.single_apply, Matrix.cons_val_zero]
      · simp [ket₂, PiLp.ofLp_single, Pi.single_apply, Matrix.cons_val_zero]
      · simp [ket₂, PiLp.ofLp_single, Pi.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  | zero => simp
  | add x y _ _ hx hy =>
    refine ⟨fun s => ?_, ?_, ?_⟩
    · change x.ofLp ![.minus,s] + y.ofLp ![.minus,s] = 0
      rw [hx.1, hy.1]; simp
    · change x.ofLp ![.zero,.minus] + y.ofLp ![.zero,.minus] = 0
      rw [hx.2.1, hy.2.1]; simp
    · change x.ofLp ![.plus,.minus] + y.ofLp ![.plus,.minus] =
        -(x.ofLp ![.zero,.zero] + y.ofLp ![.zero,.zero])
      rw [hx.2.2, hy.2.2, neg_add]
  | smul c x _ hx =>
    refine ⟨fun s => ?_, ?_, ?_⟩
    · change c * x.ofLp ![.minus,s] = 0
      rw [hx.1, mul_zero]
    · change c * x.ofLp ![.zero,.minus] = 0
      rw [hx.2.1, mul_zero]
    · change c * x.ofLp ![.plus,.minus] = -(c * x.ofLp ![.zero,.zero])
      rw [hx.2.2, mul_neg]

theorem pair_at_front {w : Word} (hw : w.length+2 = n) (a b : Letter)
    (j : Fin n) (hj : j.val = 0) :
    ∀ k : Fin 2, cutConfig 0 (a::b::w) (by simpa using hw) (blockSite j k) =
      ![letterSpin a,letterSpin b] k := by
  intro k
  have hk : k.val < n := by have := k.isLt; omega
  have hi : blockSite j k = position 0 (⟨k.val,hk⟩ : Fin n) := by
    apply Fin.ext
    simp [blockSite, position, hj]
  rw [hi]
  unfold cutConfig
  rw [readSite_position]
  fin_cases k <;> rfl

include hn hv in
theorem official_leftBoundary :
    LeftBoundary (cutAmp v.ofLp 0) := by
  have helper (w : Word) (hw : w.length+2 = n) :
      ∃ o : Outside (k:=2) (⟨0, by omega⟩ : Fin n) → Spin, ∀ a b : Letter,
        fiber (⟨0, by omega⟩ : Fin n) (by omega : 2 ≤ n) v.ofLp o ![letterSpin a,letterSpin b] =
          cutAmp v.ofLp 0 (a::b::w) := by
    let j : Fin n := ⟨0, by omega⟩
    let e := coord (k:=2) j (by omega : 2 ≤ n)
    let p := cutConfig 0 (plus::plus::w) (by simpa using hw)
    refine ⟨fun i => p i.val, ?_⟩
    intro a b
    have hlen : (a::b::w).length = n := by simpa using hw
    let q := cutConfig 0 (a::b::w) hlen
    have he : e q = (![letterSpin a,letterSpin b],fun i => p i.val) := by
      apply Prod.ext
      · funext k
        exact pair_at_front hw a b j rfl k
      · funext i
        change q i.val = p i.val
        unfold q p cutConfig
        apply congrArg letterSpin
        change readSite 0 ([a,b] ++ w) _ i.val =
          readSite 0 ([plus,plus] ++ w) _ i.val
        apply readSite_same_exterior
        intro k hk he
        have hk' : k.val < 2 := by simpa using hk
        have he' : blockSite (k:=2) j ⟨k.val,hk'⟩ = position 0 k := by
          apply Fin.ext
          rfl
        exact i.property ⟨⟨k.val,hk'⟩, he'.trans he.symm⟩
    have hq := e.symm_apply_eq.mpr he.symm
    rw [cutAmp,dif_pos hlen]
    exact congrArg v.ofLp hq
  constructor
  · intro a w
    by_cases h : w.length+2 = n
    · obtain ⟨o,ho⟩ := helper w h
      have e := left_span_equations _ (left_end_fiber_in_span hn v hv o)
      have ep := e.1 (letterSpin a)
      change fiber _ _ v.ofLp o ![letterSpin minus,letterSpin a] = 0 at ep
      rwa [ho] at ep
    · simp [cutAmp,h]
  · intro w
    by_cases h : w.length+2 = n
    · obtain ⟨o,ho⟩ := helper w h
      have ep := (left_span_equations _ (left_end_fiber_in_span hn v hv o)).2.1
      change fiber _ _ v.ofLp o ![letterSpin zero,letterSpin minus] = 0 at ep
      rwa [ho] at ep
    · simp [cutAmp,h]
  · intro w
    by_cases h : w.length+2 = n
    · obtain ⟨o,ho⟩ := helper w h
      have ep := (left_span_equations _ (left_end_fiber_in_span hn v hv o)).2.2
      change fiber _ _ v.ofLp o ![letterSpin plus,letterSpin minus] =
        -fiber _ _ v.ofLp o ![letterSpin zero,letterSpin zero] at ep
      simpa only [ho] using ep
    · simp [cutAmp,h]

include hn hv in
theorem official_open_word_support (w : Word) (hw : w.length = n)
    (h : cutAmp v.ofLp 0 w ≠ 0) :
    w = List.replicate n plus ∨
      ∃ i j : ℕ, i+j+1 = n ∧ w = List.replicate i plus ++ zero :: List.replicate j plus := by
  have hb (j : Fin n) (hj : j.val + 3 ≤ n) : embedBlock j bulkProjector *ᵥ v.ofLp = 0 :=
    congrArg WithLp.ofLp (commonKernel_annihilate hv (.bulk j ⟨hn, fun _ => hj⟩))
  obtain ⟨r,z,m⟩ := official_open_rules hn v hb
  exact open_support_cases (official_leftBoundary hn v hv) r z m n (by omega) w hw h

#print axioms official_leftBoundary
#print axioms official_open_word_support
end
end PC3072OfficialBridge
end

-- OfficialOpenWeights.lean
section
open PC003072 Matrix
open scoped Matrix InnerProductSpace
namespace PC3072OfficialBridge
open PC3072WordReduction PC3072WordReduction.Letter PC3072CyclicGeometry

noncomputable section

theorem word_charge {n : ℕ} (s : Config n) :
    chainCharge s = ((wordOfConfig s).map (spinZ ∘ letterSpin)).sum := by
  simp [chainCharge, wordOfConfig, List.map_ofFn, List.sum_ofFn, Function.comp_def]

theorem open_charge_support {n : ℕ} (hn : 3 ≤ n) {v : State n}
    (hv : v ∈ officialCommonKernel .openEnds n) (s : Config n) (hs : v.ofLp s ≠ 0) :
    chainCharge s = (n : ℂ) ∨ chainCharge s = (n : ℂ) - 1 := by
  obtain ⟨w,hw,hsw⟩ := wordAtCut 0 s
  have h : cutAmp v.ofLp 0 w ≠ 0 := by simpa only [cutAmp,dif_pos hw,hsw] using hs
  have he : wordOfConfig s = w := by
    rw [← hsw, wordOf_cutConfig]
    simp [physical]
  rcases official_open_word_support hn v hv w hw h with ha | ⟨i,j,hij,ha⟩
  · left
    rw [word_charge, he,ha]
    simp [spinZ,letterSpin,Function.comp_def]
  · right
    rw [word_charge,he,ha]
    have hc : ((i+j+1 : ℕ) : ℂ) = n := by exact_mod_cast hij
    simp [spinZ,letterSpin,Function.comp_def] at *
    linear_combination hc

theorem realEigenvalue_of_hermitian {n : ℕ} {H : Operator n} (hH : H.IsHermitian)
    {x : State n} (hx : x ≠ 0) {z : ℂ} (hz : H.toEuclideanLin x = z • x) :
    (z.re : ℂ) = z := by
  have hs : H.toEuclideanLin.IsSymmetric := by
    apply (LinearMap.isSymmetric_iff_isSelfAdjoint _).mpr
    apply LinearMap.isSelfAdjoint_iff'.mpr
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hH.eq]
  have he : Module.End.HasEigenvalue H.toEuclideanLin z :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hz,hx⟩
  exact RCLike.conj_eq_iff_re.mp (hs.conj_eigenvalue_eq_self he)

theorem uniform_real_on_charge {bc : Boundary} {n : ℕ} {H : Operator n}
    (hH : H.IsHermitian) (hL : H ∈ liftedAlgebra bc n) (q : ℂ) :
    ∃ E : ℝ, ∀ v ∈ officialCommonKernel bc n,
      (totalZ n).toEuclideanLin v = q • v → H.toEuclideanLin v = (E : ℂ) • v := by
  classical
  by_cases h : ∃ v ∈ officialCommonKernel bc n,
      (totalZ n).toEuclideanLin v = q • v ∧ v ≠ 0
  · obtain ⟨u,hu,huq,hun⟩ := h
    obtain ⟨E,heu,_⟩ := official_lift_shares_charge hL hu hu huq huq
    refine ⟨E.re, fun v hv hvq => ?_⟩
    obtain ⟨F,hfu,hfv⟩ := official_lift_shares_charge hL hu hv huq hvq
    have hFE : F = E := by
      apply eq_of_sub_eq_zero
      rcases smul_eq_zero.mp (show (F-E) • u = 0 by rw [sub_smul, ← hfu, ← heu,sub_self]) with h | h
      · exact h
      · exact (hun h).elim
    rwa [realEigenvalue_of_hermitian hH hun heu, ← hFE]
  · refine ⟨0, fun v hv hq => ?_⟩
    have hz : v = 0 := by
      by_contra hn
      exact h ⟨v,hv,hq,hn⟩
    simp [hz]

#print axioms open_charge_support
#print axioms uniform_real_on_charge
end
end PC3072OfficialBridge
end

-- OfficialTowerModes.lean
section
open PC003072 Matrix
open scoped Matrix
namespace PC3072OfficialBridge
open PC3072IntegerMPS PC3072CyclicGeometry PC3072WordReduction.Letter

noncomputable section

theorem periodicKernel_as_common {n : ℕ} (hn : 3 ≤ n) (x : State n) :
    x.ofLp ∈ periodicKernel n ↔ x ∈ officialCommonKernel .periodic n := by
  constructor
  · intro h
    apply (Submodule.mem_iInf (fun q : BondConstraint .periodic n =>
      LinearMap.ker (constraintOperator q).toEuclideanLin)).mpr
    intro q
    cases q with
    | bulk j hj =>
      apply LinearMap.mem_ker.mpr
      exact congrArg (WithLp.toLp 2) (periodicKernel_mem h j)
    | edge he h₂ j right hf => cases he
  · intro h
    apply (mem_periodicKernel_iff _).mpr
    intro j
    have he := commonKernel_annihilate h (.bulk j ⟨hn, fun h => by cases h⟩)
    exact congrArg WithLp.ofLp he

def towerMode (n k : ℕ) : State n :=
  WithLp.toLp 2 (weightPart (2 * (k : ℂ)) coherentTrace)

theorem towerMode_mem {n : ℕ} (hn : 3 ≤ n) (he : Even n) (k : ℕ) :
    towerMode n k ∈ officialCommonKernel .periodic n := by
  have hv : (WithLp.toLp 2 coherentTrace : State n) ∈ officialCommonKernel .periodic n :=
    (periodicKernel_as_common hn _).mp (periodic_coherent_mem hn he)
  exact commonKernel_weightPart hv (2*(k:ℂ))

theorem towerMode_totalZ (n k : ℕ) :
    (totalZ n).toEuclideanLin (towerMode n k) = (2*(k:ℂ)) • towerMode n k := by
  apply weight_eigen_of_support
  intro s h
  by_contra hq
  exact h (if_neg hq)

theorem tower_representative_probe {n : ℕ} (he : Even n) (k : Fin (n/2)) :
    cutAmp (towerMode n k).ofLp (probeWord n (.inl k)).1 (probeWord n (.inl k)).2 ≠ 0 := by
  let w := representative k.val (n/2-k.val-1)
  have hn : n = 2 * (n / 2) := by obtain ⟨a,ha⟩ := he; omega
  have hw : w.length = n := by
    rw [show w = representative k.val (n/2-k.val-1) by rfl, representative_length]
    have := k.isLt
    omega
  have hs : probeWord n (.inl k) = (0,w) := by
    have heq : n - (2*k.val+2) = 2*(n/2-k.val-1) := by have := k.isLt; omega
    simp [probeWord,w,representative,heq]
  rw [hs, cutAmp,dif_pos hw]
  have eword : wordOfConfig (cutConfig 0 w hw) = w := by
    rw [wordOf_cutConfig]
    simp [physical]
  have hc : chainCharge (cutConfig 0 w hw) = 2*(k.val : ℂ) := by
    rw [word_charge, eword]
    simp [w,representative,spinZ,letterSpin,Function.comp_def]
  change weightPart (2*(k.val:ℂ)) coherentTrace (cutConfig 0 w hw) ≠ 0
  rw [weightPart, if_pos hc]
  unfold coherentTrace
  rw [eword]
  exact_mod_cast representative_trace_ne_zero k.val (n/2-k.val-1)

#print axioms periodicKernel_as_common
#print axioms towerMode_mem
#print axioms towerMode_totalZ
#print axioms tower_representative_probe
end
end PC3072OfficialBridge
end

-- OfficialOneZeroModes.lean
section
open PC003072 Matrix
open scoped Matrix
namespace PC3072OfficialBridge
noncomputable section

def phase4 (p : Bool) (i : ℕ) : ℂ :=
  if i%4 = (if p then 1 else 0) then 1 else
    if i%4 = (if p then 3 else 2) then -1 else 0

theorem phase4_antiperiodic (p : Bool) (i : ℕ) :
    phase4 p (i+2) = - phase4 p i := by
  have e : i%4=0 ∨ i%4=1 ∨ i%4=2 ∨ i%4=3 := by omega
  rcases e with e | e | e | e <;> cases p <;>
    have h : (i+2)%4 = (i%4+2)%4 := by omega
  all_goals simp [phase4,h,e]

theorem phase4_site_antiperiodic {n : ℕ} (hn : 4 ≤ n) (hm : n%4 = 0)
    (p : Bool) (j : Fin n) :
    phase4 p (blockSite j (0 : Fin 3)).val = -phase4 p (blockSite j (2 : Fin 3)).val := by
  have h0 : (blockSite j (0 : Fin 3)).val = j.val := by
    simp [blockSite, Nat.mod_eq_of_lt j.isLt]
  have h2 : (blockSite j (2 : Fin 3)).val % 4 = (j.val+2)%4 := by
    change ((j.val+2)%n)%4 = (j.val+2)%4
    have hdiv : 4 ∣ n := Nat.dvd_of_mod_eq_zero hm
    exact Nat.mod_mod_of_dvd _ hdiv
  have h := phase4_antiperiodic p j.val
  have he : phase4 p (blockSite j (2 : Fin 3)).val = phase4 p (j.val+2) := by simp [phase4,h2]
  rw [h0,he,h,neg_neg]

def periodicZeroMode (n : ℕ) (p : Bool) : State n :=
  WithLp.toLp 2 (oneZeroWave fun i : Fin n => phase4 p i.val)

theorem periodicZeroMode_mem {n : ℕ} (hn : 4 ≤ n) (hm : n%4 = 0) (p : Bool) :
    periodicZeroMode n p ∈ officialCommonKernel .periodic n := by
  apply (periodicKernel_as_common (by omega) _).mp
  exact periodic_oneZero_mem (by omega) _ (phase4_site_antiperiodic hn hm p)

theorem oneZeroConfig_inj {n : ℕ} : Function.Injective (oneZeroConfig (n:=n)) := by
  intro i j h
  by_contra hn
  have e := congrFun h i
  simp [oneZeroConfig,hn] at e

theorem oneZeroWave_at_site {n : ℕ} (c : Fin n → ℂ) (i : Fin n) :
    oneZeroWave c (oneZeroConfig i) = c i := by
  classical
  simp only [oneZeroWave, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, oneZeroConfig_inj.eq_iff]
  simp [mul_ite]

theorem charge_oneZeroConfig {n : ℕ} (i : Fin n) :
    chainCharge (oneZeroConfig i) = (n:ℂ)-1 := by
  unfold chainCharge
  have e (j : Fin n) : spinZ (oneZeroConfig i j) = (1:ℂ) - if j=i then 1 else 0 := by
    by_cases h : j=i <;> simp [oneZeroConfig,spinZ,h]
  simp_rw [e]
  simp [Finset.sum_sub_distrib]

theorem oneZeroWave_support {n : ℕ} (c : Fin n → ℂ) (s : Config n)
    (h : oneZeroWave c s ≠ 0) : ∃ i : Fin n, s = oneZeroConfig i := by
  by_contra! hn
  apply h
  classical
  simp only [oneZeroWave,Finset.sum_apply,Pi.smul_apply,Pi.single_apply,hn,if_false,smul_zero,Finset.sum_const_zero]

theorem periodicZeroMode_totalZ (n : ℕ) (p : Bool) :
    (totalZ n).toEuclideanLin (periodicZeroMode n p) = ((n:ℂ)-1) • periodicZeroMode n p := by
  apply weight_eigen_of_support
  intro s hs
  obtain ⟨i,rfl⟩ := oneZeroWave_support _ _ hs
  exact charge_oneZeroConfig i

#print axioms periodicZeroMode_mem
#print axioms oneZeroWave_at_site
#print axioms periodicZeroMode_totalZ
end
end PC3072OfficialBridge
end

-- OfficialProbeSpan.lean
section
open PC003072 Matrix
open scoped Matrix
namespace PC3072OfficialBridge
noncomputable section

/-- A witness at each coordinate of the proven injective probe map suffices
for a full spanning result, with explicit reconstruction coefficients. -/
theorem periodic_span_of_diagonal_probes {n : ℕ} (hn : 4 ≤ n) (he : Even n)
    (V : Probe n → periodicKernel n)
    (hd : ∀ i, representativeEval n (V i) i ≠ 0)
    (hz : ∀ i j, i ≠ j → representativeEval n (V i) j = 0) :
    Submodule.span ℂ (Set.range V) = ⊤ := by
  classical
  have hsp := representativeEval_injective hn he
  apply top_unique
  intro x _
  let coeff := fun i => representativeEval n x i / representativeEval n (V i) i
  have heq : x = ∑ i, coeff i • V i := by
    apply hsp
    funext j
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single j]
    · rw [map_smul]
      change representativeEval n x j = coeff j * representativeEval n (V j) j
      rw [div_mul_cancel₀ _ (hd j)]
    · intro i hi hij
      rw [map_smul]
      change coeff i * representativeEval n (V i) j = 0
      rw [hz i j hij, mul_zero]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  rw [heq]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

#print axioms periodic_span_of_diagonal_probes
end
end PC3072OfficialBridge
end

-- OfficialProbeCoordinates.lean
section
open PC003072 Matrix
open scoped Matrix
namespace PC3072OfficialBridge
open PC3072CyclicGeometry PC3072WordReduction PC3072WordReduction.Letter

noncomputable section

theorem cutConfig_replicate_plus {n : ℕ} (j : ℕ) :
    cutConfig j (List.replicate n plus) (by simp) = allPlus n := by
  funext i
  obtain ⟨k,rfl⟩ := position_surjective j i
  unfold cutConfig
  rw [readSite_position]
  simp [allPlus, List.get_eq_getElem, letterSpin]

theorem cutConfig_single_zero {n : ℕ} (hn : 0 < n) (j : ℕ) :
    cutConfig j (zero :: List.replicate (n-1) plus) (by simp; omega) =
      oneZeroConfig (cutSite hn j) := by
  funext i
  obtain ⟨k,rfl⟩ := position_surjective j i
  unfold cutConfig
  rw [readSite_position]
  have hzero : position j k = cutSite hn j ↔ k.val = 0 := by
    constructor
    · intro h
      have e : (j+k.val)%n = j%n := congrArg Fin.val h
      have hb : j%n < n := Nat.mod_lt _ hn
      have hk := k.isLt
      rw [← Nat.mod_add_mod] at e
      by_cases h' : j%n+k.val < n
      · rw [Nat.mod_eq_of_lt h'] at e
        omega
      · rw [Nat.mod_eq_sub_mod (by omega : n ≤ j%n+k.val),
          Nat.mod_eq_of_lt (by omega : j%n+k.val-n<n)] at e
        omega
    · intro h
      apply Fin.ext
      change (j+k.val)%n = j%n
      simp [h]
  by_cases hk : k.val = 0
  · simp [oneZeroConfig,hzero.mpr hk,List.get_eq_getElem,hk,letterSpin]
  · have hh : 0 < k.val := Nat.pos_of_ne_zero hk
    simp [oneZeroConfig,show position j k ≠ cutSite hn j from fun h => hk (hzero.mp h),
      List.get_eq_getElem,List.getElem_cons_succ,letterSpin, List.getElem_cons, hk]

theorem periodic_allPlus_eval {n : ℕ} :
    cutAmp (Pi.single (allPlus n) 1) 0 (List.replicate n plus) = 1 := by
  classical
  rw [cutAmp, dif_pos (by simp), cutConfig_replicate_plus]
  exact Pi.single_eq_same _ _

theorem periodic_oneZero_eval {n : ℕ} (hn : 0 < n) (j : ℕ) (p : Bool) :
    cutAmp (periodicZeroMode n p).ofLp j (zero :: List.replicate (n-1) plus) =
      phase4 p (j % n) := by
  rw [cutAmp, dif_pos (by simp; omega), cutConfig_single_zero hn]
  exact oneZeroWave_at_site _ _

#print axioms periodic_allPlus_eval
#print axioms periodic_oneZero_eval
end
end PC3072OfficialBridge
end

-- OfficialPeriodicBasis.lean
section
open PC003072 Matrix
open scoped Matrix
namespace PC3072OfficialBridge
open PC3072CyclicGeometry PC3072WordReduction PC3072WordReduction.Letter
noncomputable section

def probeCharge (n : ℕ) (i : Probe n) : ℂ :=
  match i with
  | .inl k => 2 * (k.val : ℂ)
  | .inr a => if a.val = 0 then (n : ℂ) else (n : ℂ) - 1

theorem probe_length {n : ℕ} (he : Even n) (hn : 4 ≤ n) (i : Probe n) :
    (probeWord n i).2.length = n := by
  have hne : n = 2*(n/2) := by obtain ⟨a,ha⟩ := he; omega
  cases i with
  | inl k =>
    simp [probeWord]
    have hk := k.isLt
    omega
  | inr j =>
    by_cases h : j.val = 0 <;> simp [probeWord,h] <;> omega

theorem charge_allPlus (n : ℕ) : chainCharge (allPlus n) = (n : ℂ) := by
  simp [chainCharge,allPlus,spinZ]

theorem cutConfig_congr {n : ℕ} {P Q : ℕ × Word} (h : P = Q)
    (hl : P.2.length = n) (hr : Q.2.length = n) :
    cutConfig P.1 P.2 hl = cutConfig Q.1 Q.2 hr := by subst Q; rfl

theorem charge_probeConfig {n : ℕ} (he : Even n) (hn : 4 ≤ n) (i : Probe n) :
    chainCharge (cutConfig (probeWord n i).1 (probeWord n i).2 (probe_length he hn i)) = probeCharge n i := by
  cases i with
  | inl k =>
    let w := (probeWord n (.inl k)).2
    let hw := probe_length he hn (.inl k)
    have H : wordOfConfig (cutConfig 0 w hw) = w := by
      rw [wordOf_cutConfig]
      simp [physical]
    change chainCharge (cutConfig 0 w hw) = 2 * (k.val : ℂ)
    rw [word_charge,H]
    simp [w,probeWord,spinZ,letterSpin,Function.comp_def]
  | inr j =>
    by_cases h : j.val = 0
    · have hv : cutConfig (probeWord n (.inr j)).1 (probeWord n (.inr j)).2 (probe_length he hn (.inr j)) =
        allPlus n := by
          have hp : probeWord n (.inr j) = (0,List.replicate n plus) := by simp [probeWord,h]
          exact (cutConfig_congr hp _ (by simp)).trans (cutConfig_replicate_plus 0)
      rw [hv,charge_allPlus]
      simp [probeCharge,h]
    · have hv : cutConfig (probeWord n (.inr j)).1 (probeWord n (.inr j)).2 (probe_length he hn (.inr j)) =
        oneZeroConfig (cutSite (by omega : 0<n) (j.val-1)) := by
        have hp : probeWord n (.inr j) = (j.val-1,zero :: List.replicate (n-1) plus) := by
          simp [probeWord,h]
        exact (cutConfig_congr hp _ (by simp; omega)).trans (cutConfig_single_zero (by omega : 0<n) _)
      rw [hv,charge_oneZeroConfig]
      simp [probeCharge,h]

def plusMode (n : ℕ) : State n := WithLp.toLp 2 (Pi.single (allPlus n) 1)

theorem plusMode_totalZ (n : ℕ) :
    (totalZ n).toEuclideanLin (plusMode n) = (n:ℂ) • plusMode n := by
  apply weight_eigen_of_support
  intro s h
  have he : s = allPlus n := by
    by_contra hne
    exact h (by simp [Pi.single_apply,hne])
  rw [he]
  exact charge_allPlus n

theorem support_from_totalZ_eigen {n : ℕ} {v : State n} {q : ℂ}
    (h : (totalZ n).toEuclideanLin v = q • v) (s : Config n)
    (hneq : chainCharge s ≠ q) : v.ofLp s = 0 := by
  have he := congrArg (fun p : State n => p.ofLp s) h
  change (totalZ n *ᵥ v.ofLp) s = q * v.ofLp s at he
  rw [totalZ, Matrix.mulVec_diagonal] at he
  by_contra hv
  exact hneq (mul_right_cancel₀ hv he)

def probeMode (n : ℕ) (i : Probe n) : State n :=
  match i with
  | .inl k => towerMode n k
  | .inr a => if a.val = 0 then plusMode n else periodicZeroMode n (a.val = 2)

theorem probeMode_mem {n : ℕ} (he : Even n) (hn : 4 ≤ n) (i : Probe n) :
    (probeMode n i).ofLp ∈ periodicKernel n := by
  cases i with
  | inl k => exact (periodicKernel_as_common (by omega) _).mpr (towerMode_mem (by omega) he k)
  | inr a =>
    by_cases h : a.val = 0
    · simpa [probeMode,h,plusMode] using periodic_allPlus_mem (n:=n) (by omega)
    · have hm : n%4=0 := by
        have ha := a.isLt
        have hv : n%4 ≠ 2 := by
          intro e
          simp [extraCount,e] at ha
          omega
        obtain ⟨b,hb⟩ := he
        omega
      rw [probeMode,if_neg h]
      exact (periodicKernel_as_common (by omega) _).mpr (periodicZeroMode_mem hn hm _)

theorem probeMode_totalZ (n : ℕ) (i : Probe n) :
    (totalZ n).toEuclideanLin (probeMode n i) = probeCharge n i • probeMode n i := by
  cases i with
  | inl k => exact towerMode_totalZ n k
  | inr a =>
    by_cases h : a.val = 0
    · simpa [probeMode,probeCharge,h] using plusMode_totalZ n
    · simpa [probeMode,probeCharge,h] using periodicZeroMode_totalZ n (a.val = 2)

theorem probeMode_diag {n : ℕ} (he : Even n) (hn : 4 ≤ n) (i : Probe n) :
    cutAmp (probeMode n i).ofLp (probeWord n i).1 (probeWord n i).2 ≠ 0 := by
  cases i with
  | inl k => exact tower_representative_probe he k
  | inr a =>
    by_cases h : a.val = 0
    · simpa [probeMode,probeWord,plusMode,h] using (show
          cutAmp (Pi.single (allPlus n) 1) 0 (List.replicate n plus) ≠ 0 by rw [periodic_allPlus_eval]; exact one_ne_zero)
    · have ha := a.isLt
      have hb : a.val = 1 ∨ a.val = 2 := by
        have hh : extraCount n ≤ 3 := by unfold extraCount; split <;> decide
        omega
      rw [probeMode,if_neg h]
      simp only [probeWord,if_neg h]
      rw [periodic_oneZero_eval (by omega : 0<n),Nat.mod_eq_of_lt (by omega)]
      rcases hb with hb | hb <;> simp [phase4,hb]

def probeNatCharge (n : ℕ) (i : Probe n) : ℕ :=
  match i with
  | .inl k => 2*k.val
  | .inr a => if a.val=0 then n else n-1

theorem cast_probeNatCharge {n : ℕ} (hn : 4 ≤ n) (i : Probe n) :
    (probeNatCharge n i : ℂ) = probeCharge n i := by
  cases i with
  | inl k => simp [probeNatCharge,probeCharge]
  | inr a =>
    by_cases h : a.val = 0
    · simp [probeNatCharge,probeCharge,h]
    · simp [probeNatCharge,probeCharge,h, Nat.cast_sub (by omega : 1 ≤ n)]

theorem probeMode_offDiag {n : ℕ} (he : Even n) (hn : 4 ≤ n)
    (i j : Probe n) (hij : i ≠ j) :
    cutAmp (probeMode n i).ofLp (probeWord n j).1 (probeWord n j).2 = 0 := by
  by_cases h : probeCharge n i = probeCharge n j
  · have eqn : probeNatCharge n i = probeNatCharge n j := by
      exact_mod_cast (cast_probeNatCharge hn i).trans (h.trans (cast_probeNatCharge hn j).symm)
    have hne : n = 2*(n/2) := by obtain ⟨m,hm⟩ := he; omega
    rcases i with a | a <;> rcases j with b | b
    · simp only [probeNatCharge] at eqn
      exact (hij (congrArg Sum.inl (Fin.ext (by omega)))).elim
    · have ha := a.isLt
      by_cases hb : b.val=0 <;> simp [probeNatCharge,hb] at eqn <;> omega
    · have hb := b.isLt
      by_cases ha : a.val=0 <;> simp [probeNatCharge,ha] at eqn <;> omega
    · have hh : extraCount n ≤ 3 := by unfold extraCount; split <;> decide
      have ha := a.isLt
      have hb := b.isLt
      have hab : a.val ≠ b.val := fun e => hij (congrArg Sum.inr (Fin.ext e))
      have haz : a.val ≠ 0 := by
        intro e
        by_cases f : b.val=0
        · omega
        · simp [probeNatCharge,e,f] at eqn
          omega
      have hbz : b.val ≠ 0 := by
        intro e
        simp [probeNatCharge,haz,e] at eqn
        omega
      have ea : a.val = 1 ∨ a.val = 2 := by omega
      have eb : b.val = 1 ∨ b.val = 2 := by omega
      rw [probeMode,if_neg haz]
      simp only [probeWord,if_neg hbz]
      rw [periodic_oneZero_eval (by omega : 0<n),Nat.mod_eq_of_lt (by omega)]
      rcases ea with ea | ea <;> rcases eb with eb | eb
      · omega
      · simp [phase4,ea,eb]
      · simp [phase4,ea,eb]
      · omega
  · rw [cutAmp, dif_pos (probe_length he hn j)]
    apply support_from_totalZ_eigen (probeMode_totalZ n i)
    rw [charge_probeConfig he hn j]
    exact Ne.symm h

theorem official_periodic_modes_span {n : ℕ} (he : Even n) (hn : 4 ≤ n) :
    Submodule.span ℂ (Set.range (fun i : Probe n =>
      (⟨(probeMode n i).ofLp, probeMode_mem he hn i⟩ : periodicKernel n))) = ⊤ := by
  refine periodic_span_of_diagonal_probes hn he _ ?_ ?_
  · intro i
    change evalLabeledWord (probeWord n i) (probeMode n i).ofLp ≠ 0
    rw [evalLabeledWord_apply]
    exact probeMode_diag he hn i
  · intro i j hij
    change evalLabeledWord (probeWord n j) (probeMode n i).ofLp = 0
    rw [evalLabeledWord_apply]
    exact probeMode_offDiag he hn i j hij

#print axioms official_periodic_modes_span
end
end PC3072OfficialBridge
end

-- OfficialPeriodicConclusion.lean
section
open PC003072 Matrix
open scoped Matrix
namespace PC3072OfficialBridge
noncomputable section

theorem periodic_affine_from_mode_energies {n : ℕ} (he : Even n) (hn : 4 ≤ n)
    {H : Operator n} (a c : ℝ)
    (h : ∀ i : Probe n, H.toEuclideanLin (probeMode n i) =
      ((a : ℂ) + (c : ℂ) * probeCharge n i) • probeMode n i) :
    ∀ v ∈ officialCommonKernel .periodic n,
      H.toEuclideanLin v = (a : ℂ) • v + (c : ℂ) • (totalZ n).toEuclideanLin v := by
  let E : (Config n → ℂ) ≃ₗ[ℂ] State n :=
    (WithLp.linearEquiv 2 ℂ (Config n → ℂ)).symm
  let A : State n →ₗ[ℂ] State n :=
    H.toEuclideanLin - ((a:ℂ) • LinearMap.id + (c:ℂ) • (totalZ n).toEuclideanLin)
  let F : periodicKernel n →ₗ[ℂ] State n := A ∘ₗ E.toLinearMap ∘ₗ (periodicKernel n).subtype
  let B (i : Probe n) : periodicKernel n := ⟨(probeMode n i).ofLp,probeMode_mem he hn i⟩
  have hs : Submodule.span ℂ (Set.range B) ≤ LinearMap.ker F := by
    apply Submodule.span_le.mpr
    rintro u ⟨i,rfl⟩
    apply LinearMap.mem_ker.mpr
    change H.toEuclideanLin (probeMode n i) -
      ((a:ℂ) • probeMode n i + (c:ℂ) • (totalZ n).toEuclideanLin (probeMode n i)) = 0
    rw [h i, probeMode_totalZ, smul_smul, add_smul, sub_self]
  rw [official_periodic_modes_span he hn] at hs
  intro x hx
  have hx' := (periodicKernel_as_common (by omega) x).mpr hx
  have hf := LinearMap.mem_ker.mp (hs (show (⟨x.ofLp,hx'⟩ : periodicKernel n) ∈ ⊤ from trivial))
  change H.toEuclideanLin x -
    ((a:ℂ) • x + (c:ℂ) • (totalZ n).toEuclideanLin x) = 0 at hf
  exact sub_eq_zero.mp hf

theorem official_periodic_target_from_mode_energies {n r : ℕ}
    (he : Even n) (hn : 4 ≤ n) (hr : 0 < r) (hfit : r ≤ n)
    {H : Operator n} (hH : H.IsHermitian) (hl : IsLocal .periodic r H)
    (a c : ℝ) (h : ∀ i : Probe n, H.toEuclideanLin (probeMode n i) =
      ((a : ℂ) + (c : ℂ) * probeCharge n i) • probeMode n i) :
    ∃ (c : ℝ) (K : Operator n), K.IsHermitian ∧ IsLocal .periodic r K ∧
        K ∈ bondAlgebra .periodic n ∧ H = (c : ℂ) • totalZ n + K :=
  official_affine_implies_target (by omega) hr hfit hH hl a c
    (periodic_affine_from_mode_energies he hn a c h)

#print axioms official_periodic_target_from_mode_energies
end
end PC3072OfficialBridge
end

-- OfficialExtraModes.lean
section
open PC003072 Matrix
namespace PC3072OfficialBridge
open PC3072WordReduction PC3072IntegerMPS
open scoped Matrix
noncomputable section

local notation "PX" => Spin.plus
local notation "ZX" => Spin.zero

theorem extra_slice_ofFn {A : Type*} (f : ℕ → A) (a k : ℕ) :
    PC3072OfficialExtra.slice f a k = List.ofFn (fun i : Fin k => f (a+i.val)) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [PC3072OfficialExtra.slice, List.ofFn_succ, ih]
    congr 1
    apply congrArg List.ofFn
    funext i
    congr 1
    simp [Fin.val_succ]
    omega

theorem extra_word_matches {n : ℕ} (s : Config n) :
    PC3072OfficialExtra.word PX ZX s = wordOfConfig s := by
  unfold PC3072OfficialExtra.word wordOfConfig
  rw [extra_slice_ofFn]
  congr 1
  funext i
  simp only [zero_add, PC3072OfficialExtra.readSpin, dif_pos i.isLt, Function.comp_apply]
  cases s i <;> rfl

theorem extra_raw_matches {n : ℕ} (s : Config n) :
    (PC3072OfficialExtra.rawAmp PX ZX s : ℂ) = coherentTrace s := by
  rw [PC3072OfficialExtra.rawAmp, extra_word_matches]
  rfl

theorem extra_grade_to_charge {n : ℕ} (s : Config n) :
    chainCharge s = (n : ℂ) - (PC3072OfficialExtra.grade PX ZX s : ℂ) := by
  apply PC3072OfficialExtra.magnetic_grade PX ZX (by decide) rfl rfl
  intro x hx hz
  cases x <;> simp_all [spinZ]

theorem extra_tower_matches {n d k : ℕ} (h : n = d + 2*k) :
    PC3072OfficialExtra.towerState (n:=n) PX ZX d = towerMode n k := by
  apply WithLp.ofLp_injective 2
  funext s
  change (if PC3072OfficialExtra.grade PX ZX s = d then
    (PC3072OfficialExtra.rawAmp PX ZX s : ℂ) else 0) =
    if chainCharge s = 2*(k:ℂ) then coherentTrace s else 0
  have hn : (n : ℂ) = (d : ℂ) + 2*(k:ℂ) := by exact_mod_cast h
  have eq : chainCharge s = 2*(k:ℂ) ↔ PC3072OfficialExtra.grade PX ZX s = d := by
    rw [extra_grade_to_charge, hn]
    constructor
    · intro hh
      have hh' : (PC3072OfficialExtra.grade PX ZX s : ℂ) = (d:ℂ) := by linear_combination -hh
      exact_mod_cast hh'
    · intro hh
      rw [hh]; ring
  simp only [eq, extra_raw_matches]

theorem extra_full_matches (n : ℕ) :
    PC3072OfficialExtra.fullState (n:=n) PX = plusMode n := by
  apply WithLp.ofLp_injective 2
  funext s
  classical
  change (if s = PC3072OfficialExtra.allPlus PX then 1 else 0) = (Pi.single (allPlus n) (1:ℂ) : Config n → ℂ) s
  have he : PC3072OfficialExtra.allPlus (n:=n) PX = allPlus n := rfl
  rw [he]
  by_cases h : s = allPlus n <;> simp [h, Pi.single_apply]

theorem extra_one_zero_cfg {n : ℕ} (i : Fin n) :
    PC3072OfficialExtra.cfg PX ZX {i} = oneZeroConfig i := by
  funext j
  simp [PC3072OfficialExtra.cfg, oneZeroConfig]

theorem extra_wave_matches (n q : ℕ) (hq : q < 2) :
    PC3072OfficialExtra.waveState (n:=n) PX ZX q =
      (if q=0 then (-1 : ℂ) else 1) • periodicZeroMode n (decide (q=0)) := by
  apply WithLp.ofLp_injective 2
  funext s
  let amp (i : Fin n) := phase4 (decide (q=0)) i.val
  change PC3072OfficialExtra.wave PX ZX q s =
    (if q=0 then (-1 : ℂ) else 1) * oneZeroWave amp s
  by_cases he : ∃ i : Fin n, s = oneZeroConfig i
  · obtain ⟨i,rfl⟩ := he
    rw [← extra_one_zero_cfg i, PC3072OfficialExtra.wave_cfg PX ZX (by decide),
      extra_one_zero_cfg, oneZeroWave_at_site]
    have eq : q = 0 ∨ q = 1 := by omega
    have hr : i.val%4 = 0 ∨ i.val%4 = 1 ∨ i.val%4 = 2 ∨ i.val%4 = 3 := by omega
    have hp : (i.val+1)%4 = (i.val%4+1)%4 := by omega
    have h2 : (i.val+1)%2 = (i.val%4+1)%2 := by omega
    rcases eq with eq|eq <;> rcases hr with hh|hh|hh|hh <;>
      norm_num [eq,hh,hp,h2,PC3072Energy.cosine, PC3072OfficialExtra.pos, amp, phase4]
  · have hw : oneZeroWave amp s = 0 := by
      by_contra hn
      exact he (oneZeroWave_support _ _ hn)
    have hg : PC3072OfficialExtra.grade PX ZX s ≠ 1 := by
      intro h
      obtain ⟨i, hi⟩ := PC3072OfficialExtra.grade_one PX ZX (by decide) s h
      exact he ⟨i,hi.trans (extra_one_zero_cfg i)⟩
    simp [PC3072OfficialExtra.wave,hg,hw]

theorem extra_wave_mulVec_eigen {n : ℕ} {H : Operator n} {E : ℂ}
    (h : ∀ b : Bool, H.toEuclideanLin (periodicZeroMode n b) = E • periodicZeroMode n b)
    (q : ℕ) (hq : q < 2) :
    H.mulVec (PC3072OfficialExtra.waveState (n:=n) PX ZX q).ofLp =
      E • (PC3072OfficialExtra.waveState (n:=n) PX ZX q).ofLp := by
  have hh : H.toEuclideanLin (PC3072OfficialExtra.waveState (n:=n) PX ZX q) =
      E • PC3072OfficialExtra.waveState (n:=n) PX ZX q := by
    rw [extra_wave_matches n q hq, map_smul, h, smul_smul, smul_smul, mul_comm]
  exact congrArg (fun w : State n => w.ofLp) hh

set_option maxHeartbeats 1000000 in
theorem official_extra_energies_of_uniform {n r : ℕ}
    (he : Even n) (hn : 4 ≤ n) (hr : 1 ≤ r) (hrn : r ≤ n)
    (hL : 4*(2*r+1)*(r+4) ≤ n)
    {H : Operator n} (hLoc : IsLocal .periodic r H)
    (D : ℕ → ℝ)
    (hD : ∀ (k : ℕ) (v : State n), v ∈ officialCommonKernel .periodic n →
      (totalZ n).toEuclideanLin v = ((n:ℂ)-(k:ℂ)) • v →
      H.toEuclideanLin v = (D k : ℂ) • v) :
    (n % 4 = 0 → D 1 = (D 0+D 2)/2) ∧
    (n % 4 = 2 → D 0 = 2*D 2-D 4) := by
  have hF : ∀ v : State n, v = plusMode n →
      H.mulVec v.ofLp = (D 0 : ℂ) • v.ofLp := by
    intro v hv
    subst v
    have hx : plusMode n ∈ officialCommonKernel .periodic n :=
      (periodicKernel_as_common (by omega) _).mp (periodic_allPlus_mem (n:=n) (by omega))
    have hq : (totalZ n).toEuclideanLin (plusMode n) = ((n:ℂ)-((0:ℕ):ℂ)) • plusMode n :=
      by simpa using plusMode_totalZ n
    exact congrArg (fun w : State n => w.ofLp) (hD 0 _ hx hq)
  have hT (d k : ℕ) (hk : n = d+2*k) :
      H.mulVec (PC3072OfficialExtra.towerState (n:=n) PX ZX d).ofLp =
        (D d : ℂ) • (PC3072OfficialExtra.towerState (n:=n) PX ZX d).ofLp := by
    rw [extra_tower_matches hk]
    have hq : (totalZ n).toEuclideanLin (towerMode n k) = ((n:ℂ)-(d:ℂ)) • towerMode n k := by
      rw [towerMode_totalZ]
      have hk' : (n : ℂ) = (d : ℂ)+2*(k:ℂ) := by exact_mod_cast hk
      rw [hk']
      congr 1
      ring
    exact congrArg (fun w : State n => w.ofLp)
      (hD d _ (towerMode_mem (by omega) he k) hq)
  have hn2 : n = 2*(n/2) := by obtain ⟨j,hj⟩ := he; omega
  have htwo := hT 2 (n/2-1) (by omega)
  constructor
  · intro hm
    have hW (b : Bool) := hD 1 (periodicZeroMode n b) (periodicZeroMode_mem hn hm b)
      (by simpa using periodicZeroMode_totalZ n b)
    have h := PC3072OfficialExtra.official_extra_midpoint_state PX ZX (by decide) hr hrn
      hL hm H hLoc (D 0 : ℂ) (D 1 : ℂ) (D 2 : ℂ)
      (hF _ (extra_full_matches n)) (extra_wave_mulVec_eigen hW) htwo
    exact_mod_cast h
  · intro hm
    have hfour := hT 4 (n/2-2) (by omega)
    have h := PC3072OfficialExtra.official_extra_extrapolation_state PX ZX (by decide) hr hrn
      hL hm H hLoc (D 0 : ℂ) (D 2 : ℂ) (D 4 : ℂ) (hF _ (extra_full_matches n)) htwo hfour
    exact_mod_cast h

#print axioms official_extra_energies_of_uniform
end
end PC3072OfficialBridge
end

-- MatrixLocalBracket.lean
section
namespace PC3072LocalBracket
open scoped BigOperators
noncomputable section
variable {R : Type*} [Ring R] [Algebra ℂ R]

def bracket (A : R) : R →ₗ[ℂ] R :=
  LinearMap.mulRight ℂ A - LinearMap.mulLeft ℂ A

@[simp] theorem bracket_apply (A X : R) : bracket A X = X*A - A*X := rfl

def bracketLinear : R →ₗ[ℂ] (R →ₗ[ℂ] R) where
  toFun := bracket
  map_add' A B := by ext X; simp only [bracket_apply, LinearMap.add_apply, mul_add, add_mul]; abel
  map_smul' c A := by ext X; simp [bracket_apply, mul_smul_comm, smul_mul_assoc, smul_sub]

theorem bracket_commute (A B : R) (h : Commute A B) : Commute (bracket A) (bracket B) := by
  change bracket A * bracket B = bracket B * bracket A
  ext X
  simp only [Module.End.mul_apply, bracket_apply, sub_mul, mul_sub]
  simp only [mul_assoc]
  have hX : A * (B * X) = B * (A * X) := by
    rw [← mul_assoc A B X, h.eq, mul_assoc]
  simp only [hX, h.eq]
  abel

theorem bracket_cube_zero (A : R) (h : A*A = 0) : bracket A ^ 3 = 0 := by
  ext X
  rw [pow_succ, pow_succ, pow_one]
  simp only [Module.End.mul_apply, bracket_apply, sub_mul, mul_sub, LinearMap.zero_apply]
  simp only [← mul_assoc, h, zero_mul]
  simp only [mul_assoc, h, mul_zero, zero_mul]
  abel

theorem pow_apply_zero (D : R →ₗ[ℂ] R) {X : R} (h : D X = 0) :
    ∀ m : ℕ, 0 < m → (D^m) X = 0 := by
  intro m hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k+1 := ⟨m-1, by omega⟩
  simp [pow_succ, Module.End.mul_apply, h]

/-- A commutator with the whole on-site sum cannot distinguish sites that
commute with the original local operator, because all site derivations commute. -/
theorem bracket_local_zero {I : Type*} [DecidableEq I]
    (t s : Finset I) (hst : s ⊆ t) (q : I → R) (X : R) (r : ℕ)
    (hs : s.card ≤ r) (hc : ∀ i j, Commute (q i) (q j))
    (hz : ∀ i, q i*q i = 0)
    (hout : ∀ i ∈ t \ s, Commute (q i) X) :
    (bracket (∑ i ∈ t, q i) ^ (2*r+1)) X = 0 := by
  let Di := fun i => bracket (q i)
  let A : R →ₗ[ℂ] R := ∑ i ∈ s, Di i
  let B : R →ₗ[ℂ] R := ∑ i ∈ t \ s, Di i
  have he : bracket (∑ i ∈ t, q i) = A+B := by
    change bracketLinear (∑ i ∈ t, q i) = A+B
    rw [map_sum]
    change (∑ i ∈ t, Di i) = A+B
    rw [← Finset.sum_sdiff hst (f := Di), add_comm]
  have hAB : Commute A B := by
    apply Commute.sum_left
    intro i hi
    apply Commute.sum_right
    intro j hj
    exact bracket_commute _ _ (hc i j)
  have hb : B X = 0 := by
    simp only [B, LinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro i hi
    simp [Di, (hout i hi).eq]
  have ha : A^(2*r+1) = 0 := by
    have he := AKLTSingleLiftAux.cube_zero_finite_sum s Di
      (fun i _ j _ => bracket_commute _ _ (hc i j)) (fun i _ => bracket_cube_zero _ (hz i))
    show A^(2*r+1) = 0
    rw [show 2*r+1 = (2*s.card+1)+(2*r+1-(2*s.card+1)) by omega, pow_add]
    change (∑ i ∈ s, Di i)^(2*s.card+1) * _ = _
    rw [he, zero_mul]
  have hpow (m : ℕ) : ((A+B)^m) X = (A^m) X := by
    induction m with
    | zero => rfl
    | succ m hm =>
      rw [pow_succ', Module.End.mul_apply, hm, LinearMap.add_apply, ← Module.End.mul_apply,
        ← Module.End.mul_apply, ← pow_succ', (hAB.pow_left m).symm.eq,
        Module.End.mul_apply, hb, map_zero, add_zero]
  rw [he, hpow, ha, LinearMap.zero_apply]

end

#print axioms bracket_local_zero

end PC3072LocalBracket
end

-- OfficialLocalRaising.lean
section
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
end

-- GaugeRaising.lean
section
/- Replace coefficient counting by telescoping the two-dimensional
virtual commutator. No expansion into site subsets is needed. -/
namespace PC3072IntegerMPS
open PC3072WordReduction PC3072WordReduction.Letter
open scoped BigOperators

def virtualCharge : Mat := !![1, 0; 0, 0]

def letterCharge : Letter → ℤ
  | plus => 1
  | zero => 0
  | minus => -1

def gaugeSign (p : Bool) : ℤ := if p then 1 else -1

def raisedTensor (p : Bool) (a : Letter) : Mat :=
  if a = plus then (2*gaugeSign p) • coherent p minus else 0

def raisedProduct : Bool → Word → Mat
  | _, [] => 0
  | p, a::w => raisedTensor p a * wordProduct (!p) w +
                coherent p a * raisedProduct (!p) w

def wordChargeZ : Word → ℤ
  | [] => 0
  | a::w => letterCharge a + wordChargeZ w

theorem raisedTensor_gauge (p : Bool) (a : Letter) :
    raisedTensor p a =
      virtualCharge * coherent p a - coherent p a * virtualCharge - letterCharge a • coherent p a := by
  cases p <;> cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;> decide

theorem raisedProduct_gauge (p : Bool) (w : Word) :
    raisedProduct p w =
      virtualCharge * wordProduct p w - wordProduct p w * virtualCharge -
        wordChargeZ w • wordProduct p w := by
  induction w generalizing p with
  | nil => simp [raisedProduct, wordProduct, wordChargeZ]
  | cons a w ih =>
    simp only [raisedProduct, wordProduct, wordChargeZ, raisedTensor_gauge, ih,
      add_zsmul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
    noncomm_ring

theorem raisedProduct_trace (p : Bool) (w : Word) :
    Matrix.trace (raisedProduct p w) = -wordChargeZ w * Matrix.trace (wordProduct p w) := by
  rw [raisedProduct_gauge, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm virtualCharge,
    sub_self, zero_sub, Matrix.trace_smul]
  simp [zsmul_eq_mul]

def flipToMinus {n : ℕ} (f : Fin n → Letter) (i : Fin n) : Fin n → Letter :=
  fun j => if j = i then minus else f j

theorem gaugeSign_toggle (p : Bool) : gaugeSign (!p) = -gaugeSign p := by
  cases p <;> decide

theorem gaugeSign_phase (p : Bool) (i : ℕ) :
    gaugeSign (phaseAfter p i) = gaugeSign p * (-1)^i := by
  induction i generalizing p with
  | zero => simp [phaseAfter]
  | succ i ih =>
    rw [phaseAfter, ih, gaugeSign_toggle, pow_succ]
    ring

theorem raisedProduct_eq_sum {n : ℕ} (p : Bool) (f : Fin n → Letter) :
    raisedProduct p (List.ofFn f) = ∑ i : Fin n,
      if f i = plus then
        (2 * (gaugeSign p * (-1)^i.val)) • wordProduct p (List.ofFn (flipToMinus f i))
      else 0 := by
  induction n generalizing p with
  | zero => simp [raisedProduct]
  | succ n ih =>
    rw [List.ofFn_succ, raisedProduct, Fin.sum_univ_succ, ih (!p) (fun i => f i.succ),
      Finset.mul_sum]
    congr 1
    · by_cases h : f 0 = plus
      · have hh : (fun i : Fin n => flipToMinus f 0 i.succ) = (fun i : Fin n => f i.succ) := by
          funext i
          simp [flipToMinus]
        rw [if_pos h, List.ofFn_succ, hh]
        simp [raisedTensor, h, flipToMinus, wordProduct, smul_mul_assoc, mul_assoc]
      · simp [raisedTensor, h]
    · apply Finset.sum_congr rfl
      intro i _
      have ht : (fun j : Fin n => flipToMinus f i.succ j.succ) =
          flipToMinus (fun j : Fin n => f j.succ) i := by
        funext j
        simp [flipToMinus]
      rw [gaugeSign_toggle]
      by_cases h : f i.succ = plus
      · have h0 : flipToMinus f i.succ 0 = f 0 := by
          unfold flipToMinus
          exact if_neg (by intro he; have hval := congrArg Fin.val he; simp at hval)
        simp only [h, ite_true]
        rw [List.ofFn_succ, ht, wordProduct, h0, mul_smul_comm, Fin.val_succ, pow_succ]
        congr 1 <;> ring
      · simp [h]

theorem wordChargeZ_ofFn {n : ℕ} (f : Fin n → Letter) :
    wordChargeZ (List.ofFn f) = ∑ i : Fin n, letterCharge (f i) := by
  induction n with
  | zero => simp [wordChargeZ]
  | succ n ih => rw [List.ofFn_succ, wordChargeZ, Fin.sum_univ_succ, ih]

theorem trace_raising_sum {n : ℕ} (p : Bool) (f : Fin n → Letter) :
    (∑ i : Fin n, if f i = plus then
       (2 * (gaugeSign p * (-1)^i.val)) * Matrix.trace (wordProduct p (List.ofFn (flipToMinus f i)))
        else 0) =
      -(∑ i : Fin n, letterCharge (f i)) * Matrix.trace (wordProduct p (List.ofFn f)) := by
  rw [← wordChargeZ_ofFn, ← raisedProduct_trace, raisedProduct_eq_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with h
  · rw [Matrix.trace_smul]
    rfl
  · simp

#print axioms trace_raising_sum
end PC3072IntegerMPS
end

-- OfficialTowerRaising.lean
section
open PC003072 Matrix
namespace PC3072OfficialBridge
open PC3072IntegerMPS
noncomputable section

def lowerAt {n : ℕ} (s : Config n) (i : Fin n) : Config n :=
  Function.update s i .minus

theorem onsite_raise_mulVec {n : ℕ} (i : Fin n) (v : Config n → ℂ) (s : Config n) :
    (embedBlock i raiseSquared *ᵥ v) s = if s i = .plus then 2*v (lowerAt s i) else 0 := by
  classical
  rw [Matrix.mulVec, dotProduct]
  by_cases hs : s i = .plus
  · rw [if_pos hs, Finset.sum_eq_single (lowerAt s i)]
    · rw [onsite_raise_entry, if_pos]
      exact ⟨hs, by simp [lowerAt], fun j hj => by simp [lowerAt, Function.update_of_ne hj]⟩
    · intro t _ ht
      rw [onsite_raise_entry, if_neg, zero_mul]
      intro h
      apply ht
      funext j
      by_cases hj : j = i
      · subst j; simpa [lowerAt] using h.2.1
      · rw [lowerAt, Function.update_of_ne hj]
        exact (h.2.2 j hj).symm
    · simp
  · simp [onsite_raise_entry, hs]

theorem staggeredRaise_apply {n : ℕ} (v : Config n → ℂ) (s : Config n) :
    (staggeredRaise n *ᵥ v) s =
       ∑ i : Fin n, if s i = .plus then (2*(-1:ℂ)^i.val)*v (lowerAt s i) else 0 := by
  rw [staggeredRaise, Matrix.sum_mulVec, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [staggeredSite, Matrix.smul_mulVec, Pi.smul_apply, onsite_raise_mulVec]
  split_ifs <;> simp [smul_eq_mul] <;> ring

theorem wordOf_lowerAt {n : ℕ} (s : Config n) (i : Fin n) :
    wordOfConfig (lowerAt s i) = List.ofFn (flipToMinus (letterSpin.symm ∘ s) i) := by
  unfold wordOfConfig
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    simp [lowerAt, flipToMinus,letterSpin]
  · simp [lowerAt, flipToMinus,h, Function.update_of_ne h]

theorem letterCharge_cast (v : Spin) :
    (letterCharge (letterSpin.symm v) : ℂ) = spinZ v := by
  cases v <;> simp [letterSpin, letterCharge, spinZ]

theorem staggeredRaise_coherent {n : ℕ} (s : Config n) :
    (staggeredRaise n *ᵥ coherentTrace) s = -chainCharge s * coherentTrace s := by
  rw [staggeredRaise_apply]
  let f := letterSpin.symm ∘ s
  have h := congrArg (fun a : ℤ => (a : ℂ)) (trace_raising_sum true f)
  push_cast at h
  simp only [gaugeSign, if_true, Int.cast_one, one_mul] at h
  rw [show chainCharge s = (∑ i : Fin n, (letterCharge (f i) : ℂ)) by
    simp [chainCharge, f, letterCharge_cast]]
  change _ = -(∑ i : Fin n, (letterCharge (f i) : ℂ)) *
    (Matrix.trace (wordProduct true (List.ofFn f)) : ℤ)
  rw [← h]
  apply Finset.sum_congr rfl
  intro i _
  simp only [show (f i = PC3072WordReduction.Letter.plus) ↔ s i = .plus by cases hs : s i <;> simp [f, hs, letterSpin]]
  by_cases hs : s i = .plus
  · simp [hs, coherentTrace, wordOf_lowerAt, f]
  · simp [hs]

theorem charge_lowerAt {n : ℕ} (s : Config n) (i : Fin n) (hs : s i = .plus) :
    chainCharge (lowerAt s i) = chainCharge s - 2 := by
  classical
  unfold chainCharge
  let t : Finset (Fin n) := Finset.univ.erase i
  have he : (∑ j ∈ t, spinZ (lowerAt s i j)) = ∑ j ∈ t, spinZ (s j) := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [lowerAt, Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have h₁ := Finset.sum_erase_add
    (s := (Finset.univ : Finset (Fin n))) (f := fun j => spinZ (lowerAt s i j)) (Finset.mem_univ i)
  have h₂ := Finset.sum_erase_add
    (s := (Finset.univ : Finset (Fin n))) (f := fun j => spinZ (s j)) (Finset.mem_univ i)
  change (∑ j ∈ t, spinZ (lowerAt s i j)) + spinZ (lowerAt s i i) = _ at h₁
  rw [he, show lowerAt s i i = .minus by simp [lowerAt]] at h₁
  change (∑ j ∈ t, spinZ (s j)) + spinZ (s i) = _ at h₂
  rw [← h₁, ← h₂, hs]
  simp [spinZ]
  ring

theorem staggeredRaise_tower (n k : ℕ) :
    (staggeredRaise n).mulVecLin (towerMode n k).ofLp =
      (-2*((k+1 : ℕ):ℂ)) • (towerMode n (k+1)).ofLp := by
  ext s : 1
  change (staggeredRaise n *ᵥ weightPart (2*(k:ℂ)) coherentTrace) s =
    (-2*((k+1 : ℕ):ℂ)) * weightPart (2*((k+1 : ℕ):ℂ)) coherentTrace s
  have ht : (staggeredRaise n *ᵥ weightPart (2*(k:ℂ)) coherentTrace) s =
      if chainCharge s = 2*((k+1 : ℕ):ℂ) then (staggeredRaise n *ᵥ coherentTrace) s else 0 := by
    rw [staggeredRaise_apply, staggeredRaise_apply]
    by_cases hsc : chainCharge s = 2*((k+1 : ℕ):ℂ)
    · rw [if_pos hsc]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : s i = .plus
      · have he : chainCharge (lowerAt s i) = 2*(k:ℂ) := by
          rw [charge_lowerAt s i hi, hsc]
          push_cast
          ring
        simp [hi, weightPart, he]
      · simp [hi]
    · rw [if_neg hsc]
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : s i = .plus
      · have he : chainCharge (lowerAt s i) ≠ 2*(k:ℂ) := by
          rw [charge_lowerAt s i hi]
          intro hh
          apply hsc
          push_cast
          linear_combination hh
        simp [hi, weightPart, he]
      · simp [hi]
  rw [ht, weightPart]
  split_ifs with hs
  · rw [staggeredRaise_coherent, hs]
    ring
  · simp

#print axioms staggeredRaise_tower
end
end PC3072OfficialBridge
end

-- TruncatedTower.lean
section
namespace AKLTSingleLiftAux
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Locality and the recurrence require no extension of the physical tower
beyond its last nonzero state. -/
theorem iterBracket_on_truncated_tower
    (Q H : V →ₗ[ℂ] V) (w : ℕ → V) (e : ℕ → ℂ) (N : ℕ)
    (hq : ∀ n < N, Q (w n) = w (n+1))
    (he : ∀ n ≤ N, H (w n) = e n • w n)
    (k n : ℕ) (h : n+k ≤ N) :
    iterBracket Q H k (w n) = delta k e n • w (n+k) := by
  induction k generalizing n with
  | zero => simpa [iterBracket, delta] using he n (by omega)
  | succ k ih =>
    simp only [iterBracket, LinearMap.sub_apply, LinearMap.comp_apply, delta]
    rw [hq n (by omega), ih (n+1) (by omega), ih n (by omega), map_smul,
      hq (n+k) (by omega)]
    have h₁ : n+1+k = n+(k+1) := by omega
    have h₂ : n+k+1 = n+(k+1) := by omega
    rw [h₁, h₂, sub_smul]

theorem truncated_tower_affine
    (Q H : V →ₗ[ℂ] V) (w : ℕ → V) (e : ℕ → ℂ) (m N : ℕ)
    (hq : ∀ n < N, Q (w n) = w (n+1))
    (he : ∀ n ≤ N, H (w n) = e n • w n)
    (hm : 2 ≤ m) (hnil : iterBracket Q H m = 0)
    (hnz : ∀ k ≤ N, w k ≠ 0)
    (a b : ℂ) (hfirst : ∀ n < m, n ≤ N → e n = a+b*(n:ℂ)) :
    ∀ n ≤ N, e n = a+b*(n:ℂ) := by
  apply affine_extension m N hm e a b hfirst
  intro n hn
  have h := iterBracket_on_truncated_tower Q H w e N hq he m n hn
  rw [hnil, LinearMap.zero_apply] at h
  exact (smul_eq_zero.mp h.symm).resolve_right (hnz (n+m) hn)

#print axioms truncated_tower_affine
end AKLTSingleLiftAux
end

-- WeightedTower.lean
section
namespace AKLTSingleLiftAux
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A nonzero rescaling converts the coherent components to a standard ladder.
Only the raising coefficients below the top occupied weight are required. -/
theorem weighted_tower_affine
    (Q H : V →ₗ[ℂ] V) (w : ℕ → V) (e : ℕ → ℂ) (m N : ℕ)
    (hq : ∀ n < N, Q (w n) = (-2 * ((n+1 : ℕ):ℂ)) • w (n+1))
    (he : ∀ n ≤ N, H (w n) = e n • w n)
    (hm : 2 ≤ m) (hnil : iterBracket Q H m = 0)
    (hnz : ∀ k ≤ N, w k ≠ 0)
    (a b : ℂ) (hfirst : ∀ n < m, n ≤ N → e n = a+b*(n:ℂ)) :
    ∀ n ≤ N, e n = a+b*(n:ℂ) := by
  let c : ℕ → ℂ := fun n => (-2:ℂ)^n * (n.factorial : ℂ)
  have hc (n : ℕ) : c n ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast Nat.factorial_ne_zero n)
  have hcs (n : ℕ) : c n * (-2*((n+1 : ℕ):ℂ)) = c (n+1) := by
    simp only [c, pow_succ, Nat.factorial_succ, Nat.cast_mul]
    ring
  let y := fun n => c n • w n
  apply truncated_tower_affine Q H y e m N _ _ hm hnil _ a b hfirst
  · intro n hn
    simp only [y, map_smul, hq n hn, smul_smul, hcs]
  · intro n hn
    simp only [y, map_smul, he n hn, smul_smul]
    rw [mul_comm (c n)]
  · intro n hn
    exact smul_ne_zero (hc n) (hnz n hn)

#print axioms weighted_tower_affine
end AKLTSingleLiftAux
end

-- OfficialTowerAffine.lean
section
open PC003072 Matrix
namespace PC3072OfficialBridge
open AKLTSingleLiftAux
noncomputable section

/-- The exact official locality proof and exact virtual-charge recurrence
prolong any sufficient initial affine segment to all occupied even tower weights. -/
theorem official_tower_affine_to {n r : ℕ}
    (hr : 0 < r) (hrn : r ≤ n) {H : Operator n}
    (hH : H.IsHermitian) (hLoc : IsLocal .periodic r H)
    (hLift : H ∈ liftedAlgebra .periodic n)
    (E : ℕ → ℝ)
    (hE : ∀ k, H.toEuclideanLin (towerMode n k) = (E k : ℂ) • towerMode n k)
    (N : ℕ) (hNZ : ∀ k ≤ N, (towerMode n k).ofLp ≠ 0)
    (a b : ℝ)
    (hfirst : ∀ k < 2*r+1, k ≤ N → E k = a+b*(k:ℝ)) :
    ∀ k ≤ N, E k = a+b*(k:ℝ) := by
  let F : Operator n := chargeFilter H
  have hfLoc : IsLocal .periodic r F := chargeFilter_keeps_exact_range _ hrn hLoc
  let v : ℕ → Config n → ℂ := fun k => (towerMode n k).ofLp
  have hp : ∀ k ≤ N, F.mulVecLin (v k) = (E k : ℂ) • v k := by
    intro k hk
    have hmul : H *ᵥ v k = (E k : ℂ) • v k := congrArg WithLp.ofLp (hE k)
    apply chargeFilter_preserves_eigen (2*(k:ℂ)) (E k : ℂ) _ hmul
    intro s hs
    by_contra hq
    have hzero : v k s = 0 := if_neg hq
    exact hs hzero
  have hv : ∀ k ≤ N, v k ≠ 0 := hNZ
  have hh : ∀ k ≤ N, (E k : ℂ) = (a:ℂ)+(b:ℂ)*(k:ℂ) := by
    refine weighted_tower_affine (staggeredRaise n).mulVecLin F.mulVecLin v
      (fun k => (E k : ℂ)) (2*r+1) N ?_ hp (by omega) ?_ hv (a:ℂ) (b:ℂ) ?_
    · intro k _
      exact staggeredRaise_tower n k
    · exact official_local_iterBracket_zero hrn .periodic F hfLoc
    · intro k hk hkN
      exact_mod_cast hfirst k hk hkN
  intro k hk
  exact_mod_cast hh k hk

#print axioms official_tower_affine_to
end
end PC3072OfficialBridge
end

-- OfficialEnergyTail.lean
section
open PC003072 Matrix
open scoped Matrix
namespace PC3072OfficialBridge
noncomputable section

theorem periodic_top_coherent_ne {n : ℕ} (hn : 4 ≤ n) (hm : n%4=0) :
    coherentTrace (allPlus n) ≠ 0 := by
  classical
  let S : Finset (Fin n) := ∅
  have hs : PC3072OfficialExtra.cfg .plus .zero S = allPlus n := by
    funext i; simp [PC3072OfficialExtra.cfg,S,allPlus]
  have hscan : PC3072OfficialExtra.scan (PC3072OfficialExtra.bits .plus .zero
      (PC3072OfficialExtra.cfg .plus .zero S)) 0 n = [] := by
    apply PC3072OfficialExtra.scan_none
    intro i _ hi
    have he := PC3072OfficialExtra.bits_cfg .plus .zero (by decide) S i (by omega)
    have hh : PC3072OfficialExtra.bits .plus .zero (PC3072OfficialExtra.cfg .plus .zero S) i ≠ true := by
      intro hh
      have hm := he.mp hh
      simpa [S] using hm
    simpa using hh
  have hd : PC3072Energy.defectTrace [] (decide (n%4=2)) ≠ 0 := by
    rw [show decide (n%4=2) = false by simp [hm]]
    decide
  have h := PC3072OfficialExtra.raw_nonzero .plus .zero (by decide) S [] hscan (by omega) (by decide) hd
  rw [hs] at h
  rw [← extra_raw_matches]
  exact_mod_cast h

theorem periodic_tower_vec_ne {n : ℕ} (he : Even n) (hn : 4 ≤ n) (k : ℕ)
    (hk : k < n/2 ∨ k = n/2 ∧ n%4=0) :
    (towerMode n k).ofLp ≠ 0 := by
  rcases hk with hj | ⟨hk,hm⟩
  · intro h
    have hprobe := tower_representative_probe he (⟨k,hj⟩ : Fin (n/2))
    change cutAmp (towerMode n k).ofLp _ _ ≠ 0 at hprobe
    rw [h,cutAmp] at hprobe
    split at hprobe <;> simp_all
  · subst k
    intro hh
    have hq : chainCharge (allPlus n) = 2*((n/2:ℕ):ℂ) := by
      rw [charge_allPlus]
      exact_mod_cast (show n=2*(n/2) by obtain ⟨l,hl⟩:=he; omega)
    have h := congrFun hh (allPlus n)
    change weightPart (2*((n/2:ℕ):ℂ)) coherentTrace (allPlus n) = 0 at h
    rw [weightPart, if_pos hq] at h
    exact periodic_top_coherent_ne hn hm h

theorem choose_real_deficit_energies {n : ℕ} {H : Operator n} (hH : H.IsHermitian)
    (hLift : H ∈ liftedAlgebra .periodic n) :
    ∃ D : ℕ → ℝ, ∀ (k : ℕ) (v : State n), v ∈ officialCommonKernel .periodic n →
      (totalZ n).toEuclideanLin v = ((n:ℂ)-(k:ℂ)) • v →
      H.toEuclideanLin v = (D k : ℂ) • v := by
  classical
  choose D hD using fun k : ℕ => uniform_real_on_charge hH hLift ((n:ℂ)-(k:ℂ))
  exact ⟨D,hD⟩

theorem energy_charge_of_deficit {n : ℕ} {H : Operator n}
    {D : ℕ → ℝ}
    (hD : ∀ (k : ℕ) (v : State n), v ∈ officialCommonKernel .periodic n →
      (totalZ n).toEuclideanLin v = ((n:ℂ)-(k:ℂ)) • v →
      H.toEuclideanLin v = (D k : ℂ) • v)
    (m : ℕ) (hm : m ≤ n) {v : State n}
    (hv : v ∈ officialCommonKernel .periodic n)
    (hq : (totalZ n).toEuclideanLin v = (m:ℂ) • v) :
    H.toEuclideanLin v = (D (n-m) : ℂ) • v := by
  apply hD (n-m) v hv
  rw [hq,Nat.cast_sub hm]
  congr 1
  ring

theorem above_tower_charge_zero {n k : ℕ} (h : n < 2*k) : towerMode n k = 0 := by
  apply WithLp.ofLp_injective 2
  funext s
  change weightPart (2*(k:ℂ)) coherentTrace s = 0
  have hch := extra_grade_to_charge s
  rw [weightPart]
  split
  next hh =>
    have hsum : (n:ℂ) = ((PC3072OfficialExtra.grade .plus .zero s:ℕ):ℂ)+((2*k:ℕ):ℂ) := by
      push_cast
      linear_combination hh-hch
    have hh' : n = PC3072OfficialExtra.grade .plus .zero s + 2*k := by exact_mod_cast hsum
    omega
  next => rfl

#print axioms periodic_tower_vec_ne
#print axioms choose_real_deficit_energies
end
end PC3072OfficialBridge
end

-- OfficialNormalizedRow.lean
section
open PC003072 Matrix
open scoped Matrix
namespace PC3072OfficialBridge
open PC3072BlockTensor
noncomputable section

/-- Exact row of the registered local embedding, normalized at a configuration.
A replacement ranges over the ordered block and never alters its exterior. -/
theorem normalized_official_block_row {n k : ℕ}
    (j : Fin n) (hk : k ≤ n) (M : Operator k) (v : Config n → ℂ) (s : Config n) :
    ((embedBlock j M *ᵥ v) s) / v s =
      ∑ t : Config k, M (coord j hk s).1 t *
        (v ((coord j hk).symm (t,(coord j hk s).2)) / v s) := by
  let e := coord j hk
  have h := embedBlock_mulVec_fiber j hk M v (e s).2 (e s).1
  change (embedBlock j M *ᵥ v) (e.symm ((e s).1,(e s).2)) =
    ∑ t : Config k, M (e s).1 t * v (e.symm (t,(e s).2)) at h
  have ee : e.symm ((e s).1,(e s).2) = s := e.symm_apply_apply s
  rw [ee] at h
  rw [h, Finset.sum_div]
  simp only [mul_div_assoc]
  rfl

/-- For a local operator the normalized row sum equals its eigenvalue, at
every configuration with nonzero amplitude. -/
theorem normalized_eigen_row_official {n k : ℕ}
    (hk : k ≤ n) (terms : Fin n → Operator k) (v : Config n → ℂ) (s : Config n)
    (E : ℂ) (hs : v s ≠ 0)
    (he : (∑ j : Fin n, embedBlock j (terms j)) *ᵥ v = E • v) :
    (∑ j : Fin n, ∑ t : Config k, terms j (coord j hk s).1 t *
      (v ((coord j hk).symm (t,(coord j hk s).2)) / v s)) = E := by
  simp_rw [← normalized_official_block_row]
  rw [← Finset.sum_div, ← Finset.sum_apply, ← Matrix.sum_mulVec, he]
  simp [hs]

#print axioms normalized_eigen_row_official
end
end PC3072OfficialBridge
end

-- OfficialCutWindow.lean
section
open PC003072 Matrix
namespace PC3072OfficialBridge
open PC3072BlockTensor PC3072CyclicGeometry PC3072WordReduction
noncomputable section

@[simp] theorem wordOfConfig_length {k : ℕ} (t : Config k) :
    (wordOfConfig t).length = k := by simp [wordOfConfig]

theorem window_inside_at_cut {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (j : ℕ) (s : Config k) (suffix : Word)
    (hs : (wordOfConfig s ++ suffix).length = n) :
    (coord (cutSite hn j) hk (cutConfig j (wordOfConfig s ++ suffix) hs)).1 = s := by
  funext i
  change cutConfig j (wordOfConfig s ++ suffix) hs (blockSite (cutSite hn j) i) = s i
  have hpos : blockSite (cutSite hn j) i = position j (⟨i.val,by omega⟩ : Fin n) :=
    Fin.ext (Nat.mod_add_mod _ _ _)
  rw [hpos]
  unfold cutConfig
  rw [readSite_front j (wordOfConfig s) suffix hs
    ⟨i.val, by simpa only [wordOfConfig_length] using i.isLt⟩]
  simp [wordOfConfig, List.get_eq_getElem]

theorem window_outside_at_cut {n k : ℕ} (hn : 0 < n)
    (j : ℕ) (s t : Config k) (suffix : Word)
    (hs : (wordOfConfig s ++ suffix).length = n) (ht : (wordOfConfig t ++ suffix).length = n)
    (i : Outside (k:=k) (cutSite hn j)) :
    cutConfig j (wordOfConfig s ++ suffix) hs i.val =
      cutConfig j (wordOfConfig t ++ suffix) ht i.val := by
  unfold cutConfig
  apply congrArg letterSpin
  apply readSite_same_exterior
  intro a ha he
  have ha' : a.val < k := by simpa only [wordOfConfig_length] using ha
  have hpos : blockSite (cutSite hn j) (⟨a.val,ha'⟩ : Fin k) = position j a :=
    Fin.ext (Nat.mod_add_mod _ _ _)
  exact i.property ⟨⟨a.val,ha'⟩, hpos.trans he.symm⟩

theorem replace_at_cut {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (j : ℕ) (s t : Config k) (suffix : Word)
    (hs : (wordOfConfig s ++ suffix).length = n) (ht : (wordOfConfig t ++ suffix).length = n) :
    (coord (cutSite hn j) hk).symm (t,
      (coord (cutSite hn j) hk (cutConfig j (wordOfConfig s ++ suffix) hs)).2) =
      cutConfig j (wordOfConfig t ++ suffix) ht := by
  apply (coord (cutSite hn j) hk).injective
  rw [Equiv.apply_symm_apply]
  symm
  apply Prod.ext
  · exact window_inside_at_cut hn hk j t suffix ht
  · funext i
    exact (window_outside_at_cut hn j s t suffix hs ht i).symm

/-- Normalized physical row at a word whose local window is at the start
of the moving cut. Large-k and seam cases use the same coordinate identity. -/
theorem normalized_word_row_at_cut {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) (j : ℕ)
    (M : Operator k) (v : Config n → ℂ)
    (s : Config k) (suffix : Word) (hs : (wordOfConfig s ++ suffix).length = n) :
    ((embedBlock (cutSite hn j) M *ᵥ v) (cutConfig j (wordOfConfig s ++ suffix) hs)) /
      cutAmp v j (wordOfConfig s ++ suffix) =
    ∑ t : Config k, M s t *
      (cutAmp v j (wordOfConfig t ++ suffix) / cutAmp v j (wordOfConfig s ++ suffix)) := by
  conv_lhs => rw [cutAmp, dif_pos hs]
  rw [normalized_official_block_row _ hk]
  apply Finset.sum_congr rfl
  intro t _
  have ht : (wordOfConfig t ++ suffix).length = n := by simpa using hs
  rw [window_inside_at_cut hn hk, replace_at_cut hn hk j s t suffix hs ht,
    cutAmp, dif_pos ht, cutAmp, dif_pos hs]

#print axioms normalized_word_row_at_cut
end
end PC3072OfficialBridge
end

-- OfficialWindowWords.lean
section
open PC003072
namespace PC3072OfficialBridge
open PC3072CyclicGeometry PC3072WordReduction
noncomputable section

def configOfWord {k : ℕ} (u : Word) (h : u.length = k) : Config k :=
  fun j => letterSpin (u.get ⟨j.val, h.symm ▸ j.isLt⟩)

theorem wordOf_configOfWord {k : ℕ} (u : Word) (h : u.length = k) :
    wordOfConfig (configOfWord u h) = u := by
  apply List.ext_get
  · simp [h]
  · intro i hi hu
    simp [wordOfConfig, configOfWord, List.get_eq_getElem]

theorem configOf_wordOfConfig {k : ℕ} (s : Config k) :
    configOfWord (wordOfConfig s) (wordOfConfig_length s) = s := by
  funext i
  simp [wordOfConfig, configOfWord, List.get_eq_getElem]

theorem cutConfig_append_rotation {n : ℕ} (j : ℕ) (u v : Word)
    (hu : (u++v).length = n) (hv : (v++u).length = n) :
    cutConfig j (u++v) hu = cutConfig (j+u.length) (v++u) hv := by
  funext i
  exact congrArg letterSpin (readSite_append_cut j u v hu hv i)

theorem cutAmp_coherent_true {n : ℕ} (he : Even n) (hn : 0 < n)
    (j : ℕ) (hj : j < n) (hparity : Even j) (w : Word) (hw : w.length = n) :
    cutAmp (coherentTrace (n:=n)) j w =
      ((Matrix.trace (PC3072IntegerMPS.wordProduct true w) : ℤ) : ℂ) := by
  have hphase (p : Bool) (m : ℕ) :
      PC3072IntegerMPS.phaseAfter p (2*m) = p := by
    induction m generalizing p with
    | zero => rfl
    | succ m ih =>
      rw [show 2*(m+1) = (2*m+1)+1 by omega]
      simpa only [PC3072IntegerMPS.phaseAfter, Bool.not_not] using ih p
  obtain ⟨d,hd⟩ := hparity
  have hp : PC3072IntegerMPS.phaseAfter true j = true := by
    rw [show j = 2*d by omega, hphase]
  let k : Fin n := ⟨j,hj⟩
  rw [cutAmp, dif_pos hw]
  change coherentTrace (cutConfig k.val w hw) = _
  rw [coherent_at_cut he k w hw]
  change _ = _
  rw [show k.val = j by rfl, hp]

end
end PC3072OfficialBridge
end

-- OfficialCyclicEnergyRow.lean
section
open PC003072 Matrix
namespace PC3072OfficialBridge
open PC3072Energy PC3072WordReduction PC3072IntegerMPS
open scoped Matrix
noncomputable section

theorem cutConfig_words_eq {n : ℕ} (j : ℕ) {u v : Word}
    (hu : u.length = n) (hv : v.length = n) (h : u=v) :
    cutConfig j u hu = cutConfig j v hv := by
  subst v
  rfl

/-- Every official summand at a cut equals the explicit normalized coherent
row after replacing its ordered physical window in place. The coordinate
cut may be any even site, while the local window itself may cross zero. -/
theorem official_coherent_row_split {n r : ℕ}
    (he : Even n) (hn : 0 < n) (hr : r ≤ n) (j : ℕ) (hj : j<n) (hp : Even j)
    (pre mid suf : Word) (hl : mid.length = r)
    (h : (pre ++ (mid ++ suf)).length = n) (M : Operator r) :
    ((embedBlock (cutSite hn (j+pre.length)) M *ᵥ coherentTrace)
      (cutConfig j (pre ++ (mid ++ suf)) h)) /
      coherentTrace (cutConfig j (pre ++ (mid ++ suf)) h) =
    ∑ t : Config r, M (configOfWord mid hl) t *
      (((Matrix.trace (wordProduct true (pre ++ (wordOfConfig t ++ suf))) : ℤ) : ℂ) /
        ((Matrix.trace (wordProduct true (pre ++ (mid ++ suf))) : ℤ) : ℂ)) := by
  let s := configOfWord mid hl
  have hmid : wordOfConfig s = mid := wordOf_configOfWord mid hl
  have hrot : (wordOfConfig s ++ (suf ++ pre)).length = n := by
    rw [hmid]
    simpa [List.length_append, Nat.add_comm, Nat.add_left_comm] using h
  have hcfg : cutConfig j (pre ++ (mid ++ suf)) h =
    cutConfig (j+pre.length) (wordOfConfig s ++ (suf ++ pre)) hrot := by
    have hrot' : ((mid ++ suf) ++ pre).length = n := by
      simpa [List.length_append, Nat.add_comm, Nat.add_left_comm] using h
    have hh := cutConfig_append_rotation j pre (mid++suf) h hrot'
    rw [hh]
    exact cutConfig_words_eq (j+pre.length) hrot' hrot (by simp [hmid,List.append_assoc])
  have hA (t : Config r) :
      cutAmp (coherentTrace (n:=n)) (j+pre.length) (wordOfConfig t ++ (suf++pre)) =
        ((Matrix.trace (wordProduct true (pre ++ (wordOfConfig t++suf))) : ℤ) : ℂ) := by
    rw [← List.append_assoc, ← cutAmp_rotate (coherentTrace (n:=n)) j pre (wordOfConfig t++suf)]
    apply cutAmp_coherent_true he hn j hj hp
    simp only [List.length_append, wordOfConfig_length] at h ⊢
    omega
  have hh := normalized_word_row_at_cut hn hr (j+pre.length) M (coherentTrace (n:=n)) s (suf++pre) hrot
  have hd : cutAmp (coherentTrace (n:=n)) (j+pre.length) (wordOfConfig s ++ (suf++pre)) =
      coherentTrace (cutConfig j (pre ++ (mid ++ suf)) h) := by
    rw [cutAmp, dif_pos hrot, ← hcfg]
  calc
    _ = ((embedBlock (cutSite hn (j+pre.length)) M *ᵥ coherentTrace)
      (cutConfig (j+pre.length) (wordOfConfig s ++ (suf++pre)) hrot)) /
      cutAmp coherentTrace (j+pre.length) (wordOfConfig s ++ (suf++pre)) := by rw [hd, ← hcfg]
    _ = _ := by rw [hh]; simp_rw [hA]; simp only [hmid,s]

theorem wordOfConfig_injective (r : ℕ) :
    Function.Injective (wordOfConfig (n:=r)) := by
  intro s t e
  have ee := congrArg (fun w : {w : Word // w.length = r} => configOfWord w.val w.property)
    (Subtype.ext e :
      (⟨wordOfConfig s, wordOfConfig_length s⟩ : {w : Word // w.length = r}) =
        ⟨wordOfConfig t, wordOfConfig_length t⟩)
  simpa only [configOf_wordOfConfig] using ee

def wordColumns (r : ℕ) : Finset Word :=
  Finset.univ.map ⟨wordOfConfig, wordOfConfig_injective r⟩

def wordEntry {r : ℕ} (M : Operator r) (a b : Word) : ℂ :=
  if ha : a.length=r then if hb : b.length=r then
    M (configOfWord a ha) (configOfWord b hb) else 0 else 0

theorem wordColumns_width {r : ℕ} {v : Word} (hv : v ∈ wordColumns r) : v.length = r := by
  obtain ⟨s,_,rfl⟩ := Finset.mem_map.mp hv
  exact wordOfConfig_length s

theorem official_coherent_fullRow {n r : ℕ}
    (he : Even n) (hn : 0 < n) (hr : r ≤ n) (j offset : ℕ)
    (hj : j < n) (hp : Even j) (u w : Word)
    (hl : (u++w).length = n) (hf : offset+r ≤ n) (M : Operator r) :
    ((embedBlock (cutSite hn (j+offset)) M *ᵥ coherentTrace) (cutConfig j (u++w) hl)) /
      coherentTrace (cutConfig j (u++w) hl) =
    fullRow u w offset r (wordColumns r) (wordEntry M) := by
  let x := u++w
  let p := x.take offset
  let m := (x.drop offset).take r
  let s := x.drop (offset+r)
  have hpL : p.length = offset := by
    simp [p, List.length_take, Nat.min_eq_left (by change offset ≤ x.length; rw [show x.length = n from hl]; omega)]
  have hmL : m.length = r := by
    have ht : r ≤ (x.drop offset).length := by rw [List.length_drop, show x.length = n from hl]; omega
    change ((x.drop offset).take r).length = r
    rw [List.length_take, Nat.min_eq_left ht]
  have hpms : p ++ (m++s) = x := by
    dsimp [p,m,s]
    rw [show x.drop (offset+r) = (x.drop offset).drop r by rw [List.drop_drop]]
    rw [List.take_append_drop, List.take_append_drop]
  have hL : (p++(m++s)).length = n := by rwa [hpms]
  have hcfg : cutConfig j (p++(m++s)) hL = cutConfig j (u++w) hl := by
    exact cutConfig_words_eq j hL hl hpms
  have hrow := official_coherent_row_split he hn hr j hj hp p m s hmL hL M
  rw [hcfg,hpL] at hrow
  rw [hrow, fullRow]
  simp only [wordColumns,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro t _
  simp only [Function.Embedding.coeFn_mk]
  have hM : wordEntry M (((u++w).drop offset).take r) (wordOfConfig t) =
      M (configOfWord m hmL) t := by
    change wordEntry M m (wordOfConfig t) = _
    simp [wordEntry,hmL,configOf_wordOfConfig]
  rw [hM,hpms]
  simp [p,s,x,replace,List.append_assoc]

end
end PC3072OfficialBridge
end

-- EnergyLayoutNeighbors.lean
section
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
end

-- OfficialInitialEnergy.lean
section
open PC003072 Matrix
namespace PC3072OfficialBridge
open PC3072Energy PC3072WordReduction PC3072IntegerMPS PC3072CyclicGeometry
open scoped Matrix
noncomputable section

theorem wordWeight_cast (w : Word) :
    ((wordWeight w : ℤ) : ℂ) = (w.map (spinZ ∘ letterSpin)).sum := by
  induction w with
  | nil => simp [wordWeight]
  | cons a w ih =>
    rw [← List.singleton_append, wordWeight_append, Int.cast_add, ih]
    simp only [List.singleton_append,List.map_cons,List.sum_cons,Function.comp_apply]
    congr 1
    cases a <;> simp [wordWeight,letterSpin,spinZ] <;> norm_num

theorem span_append_blocks (a b : List Block) : span (a++b) = span a + span b := by
  simp [span,List.map_append,List.sum_append]

/-- Pinching each summand conserves its global weight, so its rows at
a fixed charge are exactly the rows of the fixed weight vector. -/
theorem chargeFilter_commutes_chainCharge {n : ℕ} (H : Operator n) :
    Commute (totalZ n) (chargeFilter H) := by
  apply (charge_zero_off_weight_iff _).mpr
  intro s t hst
  simp [chargeFilter,hst]

set_option maxHeartbeats 1500000 in
theorem official_initial_tower_affine {n r : ℕ}
    (he : Even n) (hn : 3 ≤ n) (hr : 0 < r) (hrn : r ≤ n)
    (hsize : 4*(2*r+1)*(r+4) ≤ n)
    {H : Operator n} (hLoc : IsLocal .periodic r H)
    (E : ℕ → ℝ)
    (hE : ∀ k, H.toEuclideanLin (towerMode n k) = (E k : ℂ) • towerMode n k) :
    ∀ k ≤ 2*r+1, E k = E 0+(E 1-E 0)*(k:ℝ) := by
  classical
  let M := 2*r+1
  have hne : n%2=0 := by obtain ⟨m,hm⟩ := he; omega
  obtain ⟨slack,hslack⟩ := layout_size n r hne hsize
  let bs := layout r M slack
  have hnum : 3 ≤ bs.length := by simp [bs,layout_count,M]; omega
  have hbs : span bs = n := by
    rw [show bs = layout r M slack by rfl, layout_span]
    rw [if_neg (show M ≠ 0 by dsimp [M]; omega),hslack]
    dsimp [M]
    ring
  have hv : ∀ b ∈ bs, b.valid := fun b hb => (layout_valid r M slack b hb).1
  have hlen (S : Finset ℕ) : (blocksWord bs S).length = n := (blocks_length bs S hv).trans hbs
  let word (S : Finset ℕ) := blocksWord bs S
  let config (S : Finset ℕ) := cutConfig 0 (word S) (hlen S)
  let A := chargeFilter H
  obtain ⟨T,_,hsum⟩ := chargeFilter_keeps_exact_range .periodic hrn hLoc
  change A = _ at hsum
  let R (j : Fin n) (S : Finset ℕ) :=
    ((embedBlock j (T j) *ᵥ coherentTrace) (config S)) / coherentTrace (config S)
  have hgeom (j : Fin n) : OneBit (R j) := by
    obtain ⟨pre,post,a,b,rest,off,hpre,hrot,hj,hoff,hrest⟩ :=
      locate_cyclic_pair bs j.val (hbs.symm ▸ j.isLt) hnum
    have hvalid' : ∀ c ∈ post++pre, c.valid ∧ r ≤ c.len := by
      intro c hc
      apply layout_valid r M slack c
      change c ∈ bs
      rw [hpre]
      simpa only [List.mem_append,or_comm] using hc
    have ha := hvalid' a (by rw [hrot]; simp)
    have hb := hvalid' b (by rw [hrot]; simp)
    have hvrest : ∀ c ∈ rest, c.valid := by
      intro c hc
      exact (hvalid' c (by rw [hrot]; simp [hc])).1
    have hab := layout_cyclic_passive pre post rest a b hpre hrot
    have hpre_lt : span pre < n := by have := j.isLt; omega
    have hpre_even : Even (span pre) := by obtain ⟨k,hk⟩ := span_even pre; exact ⟨k,by omega⟩
    have hstart : cutSite (by omega : 0<n) (span pre+off) = j := by
      apply Fin.ext
      rw [cutSite,← hj]
      exact Nat.mod_eq_of_lt j.isLt
    let U (S : Finset ℕ) := a.word S ++ b.word S
    let W (S : Finset ℕ) := blocksWord rest S
    have hmeet (S : Finset ℕ) : U S++W S = blocksWord post S ++ blocksWord pre S := by
      rw [← blocksWord_append, hrot]
      simp [U,W,List.append_assoc]
    have hwlen (S : Finset ℕ) : (U S ++ W S).length = n := by
      have hh := hlen S
      rw [hpre,blocksWord_append] at hh
      rw [hmeet,List.length_append,add_comm,← List.length_append,hh]
    have hcut (S : Finset ℕ) : config S = cutConfig (span pre) (U S++W S) (hwlen S) := by
      have hu : (blocksWord pre S ++ blocksWord post S).length = n := by
        rw [← blocksWord_append, ← hpre]; exact hlen S
      have hw : (blocksWord post S ++ blocksWord pre S).length = n := by
        rw [← hmeet]; exact hwlen S
      have hplen : (blocksWord pre S).length = span pre :=
        blocks_length pre S (fun c hc => hv c (by rw [hpre]; simp [hc]))
      have hcfg : config S = cutConfig 0 (blocksWord pre S ++ blocksWord post S) hu := by
        apply cutConfig_words_eq 0 (hlen S) hu
        change blocksWord bs S = _
        rw [hpre, blocksWord_append]
      rw [hcfg]
      have hrot' := cutConfig_append_rotation 0 (blocksWord pre S) (blocksWord post S) hu hw
      rw [hplen, zero_add] at hrot'
      rw [hrot']
      exact cutConfig_words_eq (span pre) hw (hwlen S) (hmeet S).symm
    have hfit (S : Finset ℕ) : off+r ≤ n := by
      have ht := window_in_pair a b off r r hoff le_rfl hb.2
      have hm : (U S).length = a.len+b.len := by
        simp [U, block_word_length a ha.1, block_word_length b hb.1]
      have htotal := hwlen S
      rw [List.length_append,hm] at htotal
      omega
    have hR (S : Finset ℕ) : R j S =
        fullRow (U S) (W S) off r (wordColumns r) (wordEntry (T j)) := by
      unfold R
      rw [hcut]
      simpa only [hstart] using
        (official_coherent_fullRow he (by omega) hrn (span pre) off hpre_lt hpre_even
          (U S) (W S) (hwlen S) (hfit S) (T j))
    unfold OneBit
    simp_rw [hR]
    exact local_one_bit a b rest ha.1 hb.1 hvrest hrest hab
      off r r hoff le_rfl hb.2 (wordColumns r) (wordEntry (T j))
      (fun _ h => wordColumns_width h)
  have hRows (S : Finset ℕ) (hS : S ⊆ Finset.range M) :
      (∑ t : Fin n,R t S) = (E S.card : ℂ) := by
    have hword : wordOfConfig (config S) = word S := by
      rw [show config S = cutConfig 0 (word S) (hlen S) by rfl,wordOf_cutConfig]
      simp [physical]
    have hcharge : chainCharge (config S) = 2*(S.card:ℂ) := by
      rw [word_charge,hword,← wordWeight_cast]
      have hw : wordWeight (word S) = 2*(S.card:ℤ) := layout_weight r M slack S hS
      rw [hw]
      norm_num
    have hamp : coherentTrace (config S) ≠ 0 := by
      unfold coherentTrace
      rw [hword]
      exact_mod_cast blocks_trace_ne bs S hv (by intro h; simp [h] at hnum)
    have hEig : A *ᵥ (towerMode n S.card).ofLp = (E S.card : ℂ) • (towerMode n S.card).ofLp := by
      apply chargeFilter_preserves_eigen (2*(S.card:ℂ)) (E S.card : ℂ)
      · intro s hs
        by_contra hh
        exact hs (if_neg hh)
      · exact congrArg WithLp.ofLp (hE S.card)
    have hg := weightPart_mulVec_of_commute A (chargeFilter_commutes_chainCharge H)
      coherentTrace (2*(S.card:ℂ))
    have hval := congrFun (hg.symm.trans hEig) (config S)
    have hval' : (A *ᵥ coherentTrace) (config S) = (E S.card : ℂ) * coherentTrace (config S) := by
      simpa [towerMode,weightPart,hcharge,Pi.smul_apply,smul_eq_mul] using hval
    simp only [R]
    rw [← Finset.sum_div, ← Finset.sum_apply, ← Matrix.sum_mulVec, ← hsum, hval',
      mul_div_assoc, div_self hamp, mul_one]
  intro k hk
  have hx := initial_affine (Finset.univ : Finset (Fin n)) R (fun k => (E k:ℂ)) M
    (by dsimp [M]; omega) (fun j _ => hgeom j) hRows k hk
  exact_mod_cast hx

#print axioms official_initial_tower_affine
end
end PC3072OfficialBridge
end

-- OfficialEnergyFinish.lean
section
open PC003072 Matrix
namespace PC3072OfficialBridge
noncomputable section

theorem probe_weight_allowed {n : ℕ} (he : Even n) (hn : 4≤n) (i : Probe n) :
    probeNatCharge n i ≤ n ∧
      (probeNatCharge n i % 2 = 0 ∨ (n%4=0 ∧ probeNatCharge n i = n-1)) := by
  have hev : n%2=0 := by obtain ⟨l,hl⟩ := he; omega
  cases i with
  | inl k =>
    have := k.isLt
    simp [probeNatCharge]
    omega
  | inr j =>
    by_cases hj : j.val=0
    · simp [probeNatCharge,hj,hev]
    · have hh : n%4 ≠ 2 := by
        intro e
        have ht := j.isLt
        simp [extraCount,e] at ht
        omega
      simp [probeNatCharge,hj]
      omega

set_option maxHeartbeats 1200000 in
theorem official_periodic_target {n r : ℕ} (he : Even n) (hn : 4≤n) (hr : 0<r) (hrn : r≤n)
    (hsize : 4*(2*r+1)*(r+4)≤n)
    {H : Operator n} (hH : H.IsHermitian) (hLoc : IsLocal .periodic r H)
    (hLift : H ∈ liftedAlgebra .periodic n) :
    ∃ (c : ℝ) (K : Operator n), K.IsHermitian ∧ IsLocal .periodic r K ∧
        K ∈ bondAlgebra .periodic n ∧ H = (c : ℂ) • totalZ n + K := by
  obtain ⟨D,hD⟩ := choose_real_deficit_energies hH hLift
  let E (k : ℕ) := D (n-2*k)
  have hE (k : ℕ) : H.toEuclideanLin (towerMode n k) = (E k : ℂ) • towerMode n k := by
    by_cases hk : 2*k ≤ n
    · have hq : (totalZ n).toEuclideanLin (towerMode n k) = (((2*k : ℕ):ℂ)) • towerMode n k := by
        rw [towerMode_totalZ]
        push_cast
        rfl
      exact energy_charge_of_deficit hD (2*k) hk (towerMode_mem (by omega) he k) hq
    · rw [above_tower_charge_zero (by omega), map_zero, smul_zero]
  have hI := official_initial_tower_affine he (by omega) hr hrn hsize hLoc E hE
  let N := if n%4=0 then n/2 else n/2-1
  have hev : n%2=0 := by obtain ⟨l,hl⟩ := he; omega
  have hnz (k : ℕ) (hk : k≤N) : (towerMode n k).ofLp ≠ 0 := by
    apply periodic_tower_vec_ne he hn k
    unfold N at hk
    split at hk <;> omega
  have htail := official_tower_affine_to hr hrn hH hLoc hLift E hE N hnz
    (E 0) (E 1-E 0) (fun k hk _ => hI k (by omega))
  obtain ⟨hm, hX⟩ := official_extra_energies_of_uniform he hn hr hrn hsize hLoc D hD
  let G (m : ℕ) : ℂ := D (n-m)
  have htm (k : ℕ) (hk : 2*k≤n) (hk' : n%4=0 ∨ 2*k<n) :
      G (2*k) = (E 0 : ℂ) + ((E 1-E 0 : ℝ):ℂ)*(k:ℂ) := by
    have hp : k ≤ N := by
      unfold N
      split <;> omega
    change (E k : ℂ) = (E 0 : ℂ) + ((E 1-E 0 : ℝ):ℂ)*(k:ℂ)
    exact_mod_cast htail k hp
  have hgm (h4 : n%4=0) : G (n-1)=(G n+G (n-2))/2 := by
    dsimp [G]
    rw [show n-(n-1)=1 by omega,Nat.sub_self,show n-(n-2)=2 by omega]
    exact_mod_cast hm h4
  have hgX (h4 : n%4=2) : G n=2*G (n-2)-G (n-4) := by
    dsimp [G]
    rw [Nat.sub_self,show n-(n-2)=2 by omega,show n-(n-4)=4 by omega]
    exact_mod_cast hX h4
  refine official_periodic_target_from_mode_energies he hn hr hrn hH hLoc (E 0) ((E 1-E 0)/2) ?_
  intro i
  let m := probeNatCharge n i
  obtain ⟨hp,hq⟩ := probe_weight_allowed he hn i
  have henergy : G m=(E 0:ℂ)+(((E 1-E 0 : ℝ):ℂ)/2)*(m:ℂ) :=
    PC3072Energy.periodic_energy_affine G n m (E 0) ((E 1-E 0 : ℝ):ℂ)
      hev hn hp hq htm hgm hgX
  have hpc : (m:ℂ) = probeCharge n i := cast_probeNatCharge hn i
  have hmem : probeMode n i ∈ officialCommonKernel .periodic n :=
    (periodicKernel_as_common (by omega) _).mp (probeMode_mem he hn i)
  have hw : (totalZ n).toEuclideanLin (probeMode n i) = (m:ℂ) • probeMode n i := by
    rw [hpc]; exact probeMode_totalZ n i
  calc
    _ = G m • probeMode n i := energy_charge_of_deficit hD m hp hmem hw
    _ = _ := by rw [henergy,hpc]; push_cast; rfl

#print axioms official_periodic_target
end
end PC3072OfficialBridge
end

-- OfficialOpenConclusion.lean
section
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
end

-- OfficialMain.lean
section
open PC003072
open PC3072OfficialBridge

set_option maxHeartbeats 1000000 in
theorem aklt_single_lift (bc : Boundary) (r : ℕ) (hr : 0 < r) :
    ∃ N : ℕ, max 3 r ≤ N ∧
      ∀ n : ℕ, N ≤ n → (bc = .periodic → Even n) →
        ∀ H : Operator n, H.IsHermitian → IsLocal bc r H → H ∈ liftedAlgebra bc n →
          ∃ (c : ℝ) (K : Operator n), K.IsHermitian ∧ IsLocal bc r K ∧
            K ∈ bondAlgebra bc n ∧ H = (c : ℂ) • totalZ n + K := by
  refine ⟨max (max 4 r) (4*(2*r+1)*(r+4)), by omega, ?_⟩
  intro n hn he H hH hLoc hL
  cases bc with
  | openEnds => exact official_open_target (by omega) hr (by omega) hH hLoc hL
  | periodic => exact official_periodic_target (he rfl) (by omega) hr (by omega) (by omega) hH hLoc hL

#print axioms aklt_single_lift
end
