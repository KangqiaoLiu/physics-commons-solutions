import PC2675ParityCore
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith

open PC2675ParityCore

namespace PC2675Pressure

/-- Quotient labels are used only to enumerate the finitely many complete pitch cells which
intersect the inset. Negative site coordinates use Euclidean, not truncated, division. -/
def axisCell (B : ℤ) (p : Site) : Site := (p.1/B, p.2/B)

def cutCell (A B : ℤ) (p : Site) : Site :=
  (((cut p).1 + A)/(2*A+2), ((cut p).2 + B)/(2*B+2))

theorem same_quotient_displacement {x y k : ℤ} (hk : 0 < k) (h : x/k = y/k) :
    |x-y| ≤ k-1 := by
  have hxl := Int.emod_nonneg x (ne_of_gt hk)
  have hxu := Int.emod_lt_of_pos x hk
  have hyl := Int.emod_nonneg y (ne_of_gt hk)
  have hyu := Int.emod_lt_of_pos y hk
  have hx := Int.emod_add_mul_ediv x k
  have hy := Int.emod_add_mul_ediv y k
  rw [h] at hx
  exact abs_le.mpr ⟨by omega, by omega⟩

theorem same_axis_cell (B : ℤ) (hB : 0 < B) {p q : Site} (hq : axisCell B p = axisCell B q) :
    |q.1-p.1| ≤ B-1 ∧ |q.2-p.2| ≤ B-1 :=
  ⟨same_quotient_displacement hB (congrArg Prod.fst hq).symm,
    same_quotient_displacement hB (congrArg Prod.snd hq).symm⟩

/-- A whole axis pitch cell containing a point in the inset rhombus is inside the rhombus. -/
theorem axisCell_meets_inner_cut (a b L B : ℤ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hB : 0 < B) (p q : Site) (hc : axisCell B p = axisCell B q)
    (hp : |(cut p).1| ≤ a*(L-2*B) ∧ |(cut p).2| ≤ b*(L-2*B)) :
    |(cut q).1| ≤ a*L ∧ |(cut q).2| ≤ b*L := by
  obtain ⟨hdx,hdy⟩ := same_axis_cell B hB hc
  have hx := abs_le.mp hdx
  have hy := abs_le.mp hdy
  have hpx := abs_le.mp hp.1
  have hpy := abs_le.mp hp.2
  have haB : B ≤ a*B := by simpa only [one_mul] using mul_le_mul_of_nonneg_right ha hB.le
  have hbB : B ≤ b*B := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hb hB.le
  simp only [cut] at hpx hpy ⊢
  constructor
  · apply abs_le.mpr
    constructor <;> nlinarith only [hx.1, hx.2, hy.1, hy.2, hpx.1, hpx.2, haB]
  · apply abs_le.mpr
    constructor <;> nlinarith only [hx.1, hx.2, hy.1, hy.2, hpy.1, hpy.2, hbB]

/-- Sites in a single tilted pitch cell are never farther than A+B+1 in a physical coordinate. -/
theorem same_cut_cell_physical_displacement (A B : ℤ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {p q : Site} (hc : cutCell A B p = cutCell A B q) :
    |q.1-p.1| ≤ A+B+1 ∧ |q.2-p.2| ≤ A+B+1 := by
  have hu : |((cut q).1+A)-((cut p).1+A)| ≤ (2*A+2)-1 :=
    same_quotient_displacement (by omega) (congrArg Prod.fst hc).symm
  have hv : |((cut q).2+B)-((cut p).2+B)| ≤ (2*B+2)-1 :=
    same_quotient_displacement (by omega) (congrArg Prod.snd hc).symm
  have hu' := abs_le.mp hu
  have hv' := abs_le.mp hv
  simp only [cut] at hu' hv'
  exact ⟨abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩

/-- A whole tilted pitch cell containing a point in the square inset lies in the axis square. -/
theorem cutCell_meets_inner_square (A B M : ℤ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (p q : Site) (hc : cutCell A B p = cutCell A B q)
    (hx : A+B+1 ≤ p.1 ∧ p.1 < M-(A+B+1))
    (hy : A+B+1 ≤ p.2 ∧ p.2 < M-(A+B+1)) :
    (0 ≤ q.1 ∧ q.1 < M) ∧ (0 ≤ q.2 ∧ q.2 < M) := by
  obtain ⟨hdx,hdy⟩ := same_cut_cell_physical_displacement A B hA hB hc
  have hx' := abs_le.mp hdx
  have hy' := abs_le.mp hdy
  constructor <;> constructor <;> omega

#print axioms same_quotient_displacement
#print axioms axisCell_meets_inner_cut
#print axioms cutCell_meets_inner_square

end PC2675Pressure
