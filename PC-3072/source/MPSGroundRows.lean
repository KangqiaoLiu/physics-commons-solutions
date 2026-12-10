import OfficialGroundConverse
import IntegerMPS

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
