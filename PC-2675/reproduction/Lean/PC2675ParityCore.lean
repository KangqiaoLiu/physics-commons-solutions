import Lean.Elab.Tactic.Omega

/-! Solver-authored minimal-import lattice parity facts for PC-2675.
The official Hamiltonian and probability theorem are not asserted here. -/

namespace PC2675ParityCore

abbrev Site := Int × Int

def cut (p : Site) : Site := (p.1+p.2,p.1-p.2)
def uncut (q : Site) : Site := ((q.1+q.2)/2,(q.1-q.2)/2)

theorem cut_parity (p : Site) : (cut p).1 % 2 = (cut p).2 % 2 := by
  simp only [cut]
  omega

theorem uncut_cut (p : Site) : uncut (cut p) = p := by
  cases p
  apply Prod.ext <;> simp only [cut, uncut] <;> omega

theorem cut_uncut (q : Site) (hq : q.1 % 2 = q.2 % 2) : cut (uncut q) = q := by
  apply Prod.ext <;> simp only [cut, uncut] <;> omega

theorem cut_bounds_imply_box (p : Site) (A B : Int)
    (hu : -A ≤ (cut p).1 ∧ (cut p).1 ≤ A) (hv : -B ≤ (cut p).2 ∧ (cut p).2 ≤ B) :
    (-A-B ≤ p.1 ∧ p.1 ≤ A+B) ∧ (-A-B ≤ p.2 ∧ p.2 ≤ A+B) := by
  simp only [cut] at hu hv
  omega

def gridSite (i j L : Int) : Site := (i+j-L,i-j)

theorem gridSite_cut (i j L : Int) :
    cut (gridSite i j L) = (2*i-L,2*j-L) := by
  apply Prod.ext <;> simp only [cut, gridSite] <;> omega

theorem gridSite_bounded (i j L : Int)
    (hi : 0 ≤ i ∧ i ≤ L) (hj : 0 ≤ j ∧ j ≤ L) :
    (-L ≤ (cut (gridSite i j L)).1 ∧ (cut (gridSite i j L)).1 ≤ L) ∧
    (-L ≤ (cut (gridSite i j L)).2 ∧ (cut (gridSite i j L)).2 ≤ L) := by
  rw [gridSite_cut]
  omega

theorem gridSite_injective (i j i' j' L : Int)
    (h : gridSite i j L = gridSite i' j' L) : i=i' ∧ j=j' := by
  have h' := congrArg cut h
  simp only [gridSite_cut,Prod.mk.injEq] at h'
  omega

theorem even_translation_parity (u v k l : Int) (h : u % 2 = v % 2) :
    (u+2*k) % 2 = (v+2*l) % 2 := by omega

theorem pitch_cover (A u : Int) (hA : 0 ≤ A) :
    ∃ k : Int, -A ≤ u-(2*A+2)*k ∧ u-(2*A+2)*k ≤ A+1 := by
  let P : Int := 2*A+2
  have hp : 0 < P := by dsimp [P]; omega
  let k := (u+A)/P
  have hm0 : 0 ≤ (u+A)%P := Int.emod_nonneg _ (Int.ne_of_gt hp)
  have hm1 : (u+A)%P < P := Int.emod_lt_of_pos _ hp
  have h := Int.emod_add_mul_ediv (u+A) P
  refine ⟨k, ?_, ?_⟩
  · change -A ≤ u-P*k
    change (u+A)%P+P*k = u+A at h
    omega
  · change u-P*k ≤ A+1
    change (u+A)%P+P*k = u+A at h
    omega

#print axioms cut_parity
#print axioms uncut_cut
#print axioms cut_uncut
#print axioms cut_bounds_imply_box
#print axioms gridSite_injective
#print axioms gridSite_bounded
#print axioms even_translation_parity
#print axioms pitch_cover

end PC2675ParityCore
