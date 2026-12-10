import OfficialGroundFibers
import OfficialCoordinates
import LocalRowCertificate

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
