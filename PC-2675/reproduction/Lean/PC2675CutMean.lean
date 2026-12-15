import PC2675CutTiles

open Filter Set
open scoped Topology
open PC2675ParityCore PC2675Pressure

namespace PC002675
noncomputable section

private theorem domain_nonempty_finset (a b L : ℕ) : (domain a b L).Nonempty :=
  ⟨(0,0),(mem_frozen_cut a b L (0,0)).mpr (by simp [cut]; constructor <;> positivity)⟩

theorem forward_axis_rhombus_pressure (a b L B : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hB : 0 < B) (hLB : 2*B ≤ L) (E : ℂ) (δ : ℝ) (hδ : 0 < δ) :
    ((domain a b (L-2*B)).card : ℝ)/((domain a b L).card : ℝ) *
      (sitePressure (axisSquare (B-1)) E δ / (B:ℝ)^2) ≤
    sitePressure (domain a b L) E δ / ((domain a b L).card : ℝ) := by
  apply pressure_axis_tiles_lower _ _ E δ hδ hB (domain_nonempty_finset a b L)
  intro p hp q hq
  apply (mem_frozen_cut a b L q).mpr
  have hI := (mem_frozen_cut a b (L-2*B) p).mp hp
  have hCast : (((L-2*B : ℕ)):ℤ) = (L:ℤ)-2*(B:ℤ) := by
    rw [Nat.cast_sub hLB]
    push_cast
    rfl
  simp only [Nat.cast_mul, hCast] at hI
  simpa only [Nat.cast_mul] using
    axisCell_meets_inner_cut (a:ℤ) (b:ℤ) (L:ℤ) (B:ℤ) (by exact_mod_cast ha)
      (by exact_mod_cast hb) (by exact_mod_cast hB) p q hq hI

def cutCellCapacity (A B : ℕ) : ℕ := (A+1)*(2*B+2)

theorem reverse_rhombus_axis_pressure (A B M : ℕ) (hM : 2*(A+B+1) ≤ M)
    (E : ℂ) (δ : ℝ) (hδ : 0 < δ) :
    (((M-2*(A+B+1):ℕ):ℝ)^2)/(M:ℝ)^2 *
      (sitePressure (domain A B 1) E δ / (cutCellCapacity A B : ℝ)) ≤
    sitePressure (axisSquare M) E δ / (M:ℝ)^2 := by
  let D := A+B+1
  let inner := (axisSquare (M-2*D)).map (siteShift ((D:ℤ),(D:ℤ)))
  have hS : (axisSquare M).Nonempty := by
    refine ⟨(0,0), mem_axisSquare.mpr ?_⟩
    have hM' : 0 < (M:ℤ) := by exact_mod_cast (show 0 < M by omega)
    exact ⟨⟨le_rfl,hM'⟩,⟨le_rfl,hM'⟩⟩
  have hplace (p : PC002675.Site) (hp : p ∈ inner) (q : PC002675.Site)
      (h : cutCell (A:ℤ) (B:ℤ) p = cutCell (A:ℤ) (B:ℤ) q) : q ∈ axisSquare M := by
    obtain ⟨r,hr,rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨⟨hlx,hux⟩,⟨hly,huy⟩⟩ := mem_axisSquare.mp hr
    have hcast : (((M-2*D : ℕ)):ℤ) = (M:ℤ)-2*(D:ℤ) := by
      rw [Nat.cast_sub hM]
      push_cast
      rfl
    rw [hcast] at hux huy
    have hD : (D:ℤ) = (A:ℤ)+(B:ℤ)+1 := by simp [D]
    apply mem_axisSquare.mpr
    refine cutCell_meets_inner_square (A:ℤ) (B:ℤ) (M:ℤ) (by positivity) (by positivity)
      (siteShift ((D:ℤ),(D:ℤ)) r) q h ?_ ?_
    · change (A:ℤ)+(B:ℤ)+1 ≤ r.1+(D:ℤ) ∧ r.1+(D:ℤ) < (M:ℤ)-((A:ℤ)+(B:ℤ)+1)
      exact ⟨by omega,by omega⟩
    · change (A:ℤ)+(B:ℤ)+1 ≤ r.2+(D:ℤ) ∧ r.2+(D:ℤ) < (M:ℤ)-((A:ℤ)+(B:ℤ)+1)
      exact ⟨by omega,by omega⟩
  have h := pressure_cut_tiles_lower (axisSquare M) inner A B E δ hδ hS hplace
  simpa only [inner, D, Finset.card_map, axisSquare_card, Nat.cast_pow, cutCellCapacity] using h

private theorem frozen_cut_size_over_scale (a b : ℕ) :
    Tendsto (fun L : ℕ => ((domain a b L).card : ℝ)/(L:ℝ)^2)
      atTop (𝓝 ((a:ℝ)*(2*(b:ℝ)))) := by
  let lo : ℕ → ℝ := fun L => (a:ℝ)*(2*(b:ℝ)+1/(L:ℝ))
  let hi : ℕ → ℝ := fun L => ((a:ℝ)+1/(L:ℝ))*(2*(b:ℝ)+1/(L:ℝ))
  have hinv : Tendsto (fun L : ℕ => (1:ℝ)/L) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have ha' : Tendsto (fun L : ℕ => (a:ℝ)+1/(L:ℝ)) atTop (𝓝 (a:ℝ)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (a:ℝ))).add hinv
  have hb' : Tendsto (fun L : ℕ => 2*(b:ℝ)+1/(L:ℝ)) atTop (𝓝 (2*(b:ℝ))) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := 2*(b:ℝ))).add hinv
  have hlo : Tendsto lo atTop (𝓝 ((a:ℝ)*(2*(b:ℝ)))) := tendsto_const_nhds.mul hb'
  have hhi : Tendsto hi atTop (𝓝 ((a:ℝ)*(2*(b:ℝ)))) := ha'.mul hb'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with L hL
    have hL' : (0:ℝ)<L := by exact_mod_cast hL
    apply (le_div_iff₀ (sq_pos_of_pos hL')).2
    have h : (((a*L)*(2*(b*L)+1):ℕ):ℝ) ≤ ((domain a b L).card : ℝ) := by
      exact_mod_cast frozen_cut_card_lower a b L
    convert h using 1
    simp only [lo, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    field_simp [hL'.ne'] <;> ring
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with L hL
    have hL' : (0:ℝ)<L := by exact_mod_cast hL
    apply (div_le_iff₀ (sq_pos_of_pos hL')).2
    have h : ((domain a b L).card : ℝ) ≤ (((a*L+1)*(2*(b*L)+1):ℕ):ℝ) := by
      exact_mod_cast frozen_cut_card_upper a b L
    convert h using 1
    simp only [hi, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    field_simp [hL'.ne'] <;> ring

theorem tendsto_cutInsetWeight (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun L : ℕ => ((domain a b (L-c)).card : ℝ)/((domain a b L).card : ℝ))
      atTop (𝓝 1) := by
  let C : ℝ := (a:ℝ)*(2*(b:ℝ))
  have ha' : (0:ℝ)<a := by exact_mod_cast ha
  have hb' : (0:ℝ)<b := by exact_mod_cast hb
  have hC : C ≠ 0 := by dsimp [C]; positivity
  have h : Tendsto (fun L : ℕ => ((domain a b L).card : ℝ)/(L:ℝ)^2) atTop (𝓝 C) :=
    frozen_cut_size_over_scale a b
  have h₁ := h.comp (tendsto_sub_atTop_nat c)
  have hc : Tendsto (fun L : ℕ => 1-(c:ℝ)/(L:ℝ)) atTop (𝓝 (1-(0:ℝ))) :=
    tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (c:ℝ))
  have hw : Tendsto (fun L : ℕ => (((L-c:ℕ):ℝ)^2)/(L:ℝ)^2) atTop (𝓝 1) := by
    have hw' : Tendsto (fun L : ℕ => (1-(c:ℝ)/(L:ℝ))^2) atTop (𝓝 1) :=
      by simpa only [sub_zero, one_pow] using hc.pow 2
    apply hw'.congr'
    filter_upwards [eventually_gt_atTop c] with L hL
    have hL' : (L:ℝ) ≠ 0 := by exact_mod_cast (show 0<L by omega).ne'
    rw [← div_pow,Nat.cast_sub hL.le,sub_div,div_self hL']
  have hd := (h₁.mul hw).div h hC
  simp only [mul_one,div_self hC] at hd
  apply hd.congr'
  filter_upwards [eventually_gt_atTop c] with L hL
  have hn : (L:ℝ) ≠ 0 := by exact_mod_cast (show 0<L by omega).ne'
  have hs : ((L-c:ℕ):ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hL).ne' 
  have hN : ((domain a b L).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr (domain_nonempty_finset a b L)).ne'
  change (((domain a b (L-c)).card:ℝ)/(((L-c:ℕ):ℝ)^2) *
      ((((L-c:ℕ):ℝ)^2)/(L:ℝ)^2)) / (((domain a b L).card:ℝ)/(L:ℝ)^2) =
      ((domain a b (L-c)).card:ℝ)/((domain a b L).card:ℝ)
  field_simp [hn,hs,hN]

def cutCapacityWeight (a b L : ℕ) : ℝ :=
  (cutCellCapacity (a*L) (b*L) : ℝ)/((domain a b L).card : ℝ)

theorem tendsto_cutCapacityWeight (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (cutCapacityWeight a b) atTop (𝓝 1) := by
  let C : ℝ := (a:ℝ)*(2*(b:ℝ))
  have ha' : (0:ℝ)<a := by exact_mod_cast ha
  have hb' : (0:ℝ)<b := by exact_mod_cast hb
  have hC : C ≠ 0 := by dsimp [C]; positivity
  have hA : Tendsto (fun L : ℕ => (a:ℝ)+1/(L:ℝ)) atTop (𝓝 (a:ℝ)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (a:ℝ))).add
      (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
  have hB : Tendsto (fun L : ℕ => 2*(b:ℝ)+2/(L:ℝ)) atTop (𝓝 (2*(b:ℝ))) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := 2*(b:ℝ))).add
      (tendsto_const_div_atTop_nhds_zero_nat (2:ℝ))
  have hCap : Tendsto (fun L : ℕ => (cutCellCapacity (a*L) (b*L):ℝ)/(L:ℝ)^2) atTop (𝓝 C) := by
    apply (hA.mul hB).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with L hL
    have hL' : (L:ℝ) ≠ 0 := by positivity
    unfold cutCellCapacity
    push_cast
    field_simp [hL'] <;> ring
  have hCard : Tendsto (fun L : ℕ => ((domain a b L).card : ℝ)/(L:ℝ)^2) atTop (𝓝 C) :=
    frozen_cut_size_over_scale a b
  have hd := hCap.div hCard hC
  simp only [div_self hC] at hd
  apply hd.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with L hL
  have hL' : (L:ℝ) ≠ 0 := by positivity
  have hN : ((domain a b L).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr (domain_nonempty_finset a b L)).ne'
  change ((cutCellCapacity (a*L) (b*L):ℝ)/(L:ℝ)^2) / (((domain a b L).card:ℝ)/(L:ℝ)^2) =
    (cutCellCapacity (a*L) (b*L):ℝ)/((domain a b L).card:ℝ)
  field_simp [hL',hN]

def cutValue (a b : ℕ) (E : ℂ) (δ : ℝ) (L : ℕ) : ℝ :=
  sitePressure (domain a b L) E δ / ((domain a b L).card : ℝ)

theorem cutPressure_tendsto (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (E : ℂ) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (cutValue a b E δ) atTop (𝓝 (sSup (Set.range (squareTiles E δ)))) := by
  let c := sSup (Set.range (squareTiles E δ))
  have hUpper (L) : cutValue a b E δ L ≤ cutCapacityWeight a b L * c := by
    let A := a*L
    let B := b*L
    let D := A+B+1
    let q := sitePressure (domain A B 1) E δ / (cutCellCapacity A B:ℝ)
    have hF : ∀ᶠ M : ℕ in atTop, squareInsetWeight D M*q ≤ squareValue E δ M := by
      filter_upwards [eventually_ge_atTop (2*D)] with M hM
      have h := reverse_rhombus_axis_pressure A B (M+1) (by omega) E δ hδ
      simpa only [squareInsetWeight, D, q, squareValue] using h
    have hT : Tendsto (fun M => squareInsetWeight D M*q) atTop (𝓝 q) :=
      by simpa only [one_mul] using (tendsto_squareInsetWeight D).mul (tendsto_const_nhds (x := q))
    have hq : q ≤ c := le_of_tendsto_of_tendsto hT (squarePressure_tendsto E δ hδ) hF
    have hD : domain A B 1 = domain a b L := by
      ext p
      simp only [mem_frozen_cut,mul_one,A,B]
    have hQ : 0 < (cutCellCapacity A B : ℝ) := by unfold cutCellCapacity; positivity
    have hN : 0 < ((domain a b L).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (domain_nonempty_finset a b L)
    have hprod := (div_le_iff₀ hQ).mp (show sitePressure (domain A B 1) E δ /
        (cutCellCapacity A B : ℝ) ≤ c from hq)
    rw [hD] at hprod
    unfold cutValue cutCapacityWeight
    apply (div_le_iff₀ hN).2
    convert hprod using 1
    change (cutCellCapacity A B:ℝ) / ((domain a b L).card : ℝ) * c *
      ((domain a b L).card:ℝ) = c*(cutCellCapacity A B:ℝ)
    field_simp <;> ring
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro x hx
    obtain ⟨_, ⟨n,rfl⟩, hn⟩ := exists_lt_of_lt_csSup (Set.range_nonempty (squareTiles E δ)) hx
    let B := n+2
    have hT : Tendsto (fun L : ℕ => ((domain a b (L-2*B)).card : ℝ)/((domain a b L).card : ℝ)
        * squareTiles E δ n) atTop (𝓝 (squareTiles E δ n)) := by
      have hconst : Tendsto (fun _ : ℕ => squareTiles E δ n) atTop (𝓝 (squareTiles E δ n)) :=
        tendsto_const_nhds
      simpa only [one_mul] using (tendsto_cutInsetWeight a b (2*B) ha hb).mul hconst
    filter_upwards [(tendsto_order.mp hT).1 x hn, eventually_ge_atTop (2*B)] with L hL hB
    refine hL.trans_le ?_
    have h := forward_axis_rhombus_pressure a b L B ha hb (by positivity) hB E δ hδ
    have he : B-1 = n+1 := by dsimp [B]
    simpa only [he,B,squareTiles,cutValue] using h
  · intro y hy
    have hT : Tendsto (fun L => cutCapacityWeight a b L*c) atTop (𝓝 c) :=
      by simpa only [one_mul] using (tendsto_cutCapacityWeight a b ha hb).mul (tendsto_const_nhds (x := c))
    filter_upwards [(tendsto_order.mp hT).2 y hy] with L hL
    exact (hUpper L).trans_lt hL

/-- Exact deterministic pressure convergence for the official rhombi, with the same
constant as the axis-square calculation and no change of disorder limit. -/
theorem frozen_expected_logDet_tendsto (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (E : ℂ) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun L : ℕ =>
      (∫ ω, Real.log ‖(finiteHamiltonian a b L δ ω - E • 1).det‖ ∂disorderLaw) /
      ((domain a b L).card : ℝ)) atTop
      (𝓝 (sSup (Set.range (squareTiles E δ)) + (Real.log δ-1))) := by
  apply (cutPressure_tendsto a b ha hb E δ hδ |>.add tendsto_const_nhds).congr
  intro L
  have hN : ((domain a b L).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr (domain_nonempty_finset a b L)).ne'
  simp only [cutValue, sitePressure, siteExpected, siteLog, sitePencil_eq_frozen]
  field_simp <;> ring

#print axioms forward_axis_rhombus_pressure
#print axioms reverse_rhombus_axis_pressure
#print axioms tendsto_cutInsetWeight
#print axioms tendsto_cutCapacityWeight
#print axioms cutPressure_tendsto
#print axioms frozen_expected_logDet_tendsto

end
end PC002675
