import PC2675AxisTiles
import PC2675SiteUpper
import Mathlib.Analysis.SpecificLimits.Basic

open Filter MeasureTheory Set
open scoped Topology
open PC2675Pressure

namespace PC002675
noncomputable section

theorem square_axis_tiles_lower (M B : ℕ) (hB : 0 < B) (hMB : 2*B ≤ M)
    (E : ℂ) (δ : ℝ) (hδ : 0 < δ) :
    ((M-2*B : ℕ) : ℝ)^2/(M:ℝ)^2 *
        (sitePressure (axisSquare (B-1)) E δ / (B:ℝ)^2) ≤
      sitePressure (axisSquare M) E δ / (M:ℝ)^2 := by
  let inner := (axisSquare (M-2*B)).map (siteShift ((B:ℤ),(B:ℤ)))
  have hS : (axisSquare M).Nonempty := by
    refine ⟨(0,0), mem_axisSquare.mpr ?_⟩
    have hM : 0 < (M:ℤ) := by exact_mod_cast (show 0 < M by omega)
    exact ⟨⟨le_rfl,hM⟩,⟨le_rfl,hM⟩⟩
  have hplace (p : Site) (hp : p ∈ inner) (q : Site)
      (h : axisCell (B:ℤ) p = axisCell (B:ℤ) q) : q ∈ axisSquare M := by
    obtain ⟨r,hr,rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨⟨hlx,hux⟩,⟨hly,huy⟩⟩ := mem_axisSquare.mp hr
    have hcast : (((M-2*B : ℕ)):ℤ) = (M:ℤ)-2*(B:ℤ) := by
      rw [Nat.cast_sub hMB]
      push_cast
      rfl
    rw [hcast] at hux huy
    have hi : (0:ℤ)<B := by exact_mod_cast hB
    obtain ⟨hx,hy⟩ := same_axis_cell (B:ℤ) hi h
    change |q.1-(r.1+(B:ℤ))|≤(B:ℤ)-1 at hx
    change |q.2-(r.2+(B:ℤ))|≤(B:ℤ)-1 at hy
    obtain ⟨h₁,h₂⟩ := abs_le.mp hx
    obtain ⟨h₃,h₄⟩ := abs_le.mp hy
    exact mem_axisSquare.mpr ⟨⟨by omega, by omega⟩,⟨by omega, by omega⟩⟩
  have h := pressure_axis_tiles_lower (axisSquare M) inner E δ hδ hB hS hplace
  simpa only [inner, Finset.card_map, axisSquare_card, Nat.cast_pow] using h

def squareValue (E : ℂ) (δ : ℝ) (n : ℕ) : ℝ :=
  sitePressure (axisSquare (n+1)) E δ / (((n+1 : ℕ):ℝ)^2)
def squareTiles (E : ℂ) (δ : ℝ) (n : ℕ) : ℝ :=
  sitePressure (axisSquare (n+1)) E δ / (((n+2 : ℕ):ℝ)^2)
def squareCapacityWeight (n : ℕ) : ℝ := (((n+2 : ℕ):ℝ)^2) / (((n+1 : ℕ):ℝ)^2)
def squareInsetWeight (B L : ℕ) : ℝ := (((L+1-2*B : ℕ):ℝ)^2) / (((L+1 : ℕ):ℝ)^2)

private theorem tendsto_shifted_nat_const_div (C : ℝ) :
    Tendsto (fun L : ℕ => C / ((L+1:ℕ):ℝ)) atTop (𝓝 0) :=
  (tendsto_const_div_atTop_nhds_zero_nat C).comp (tendsto_add_atTop_nat 1)

theorem tendsto_squareCapacityWeight : Tendsto squareCapacityWeight atTop (𝓝 1) := by
  have h : Tendsto (fun L : ℕ => 1 + 1 / ((L+1:ℕ):ℝ)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_shifted_nat_const_div 1)
  have h' : Tendsto (fun L : ℕ => (1 + 1 / ((L+1:ℕ):ℝ))^2) atTop (𝓝 1) := by
    simpa only [add_zero, one_pow] using h.pow 2
  apply h'.congr
  intro L
  unfold squareCapacityWeight
  rw [← div_pow]
  have hL : ((L+1:ℕ):ℝ) ≠ 0 := by positivity
  have hr : ((L+2:ℕ):ℝ) = ((L+1:ℕ):ℝ) + 1 := by push_cast; ring
  rw [hr, add_div, div_self hL]

theorem tendsto_squareInsetWeight (B : ℕ) :
    Tendsto (squareInsetWeight B) atTop (𝓝 1) := by
  have h : Tendsto (fun L : ℕ => 1 - ((2*B : ℕ):ℝ)/((L+1:ℕ):ℝ)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_shifted_nat_const_div (2*B:ℕ))
  have h' : Tendsto (fun L : ℕ => (1 - ((2*B : ℕ):ℝ)/((L+1:ℕ):ℝ))^2) atTop (𝓝 1) := by
    simpa only [sub_zero, one_pow] using h.pow 2
  apply h'.congr'
  filter_upwards [eventually_ge_atTop (2*B)] with L hL
  unfold squareInsetWeight
  rw [← div_pow, Nat.cast_sub (by omega : 2*B ≤ L+1), sub_div,
    div_self (by positivity : ((L+1:ℕ):ℝ) ≠ 0)]

theorem squareTiles_bddAbove (E : ℂ) (δ : ℝ) (hδ : 0 < δ) :
    BddAbove (Set.range (squareTiles E δ)) := by
  let C := Real.log (5+δ+‖E‖)-(Real.log δ-1)
  have hC : 0 ≤ C := by
    have h := sitePressure_upper (axisSquare 1) E δ hδ
    have hn := (exactSeparatedPressure E δ hδ).nonneg (axisSquare 1)
    have h' : sitePressure (axisSquare 1) E δ ≤ C := by
      simpa only [axisSquare_card, one_pow, Nat.cast_one, one_mul, C] using h
    exact hn.trans h'
  refine ⟨C, ?_⟩
  intro q hq
  obtain ⟨n,rfl⟩ := hq
  unfold squareTiles
  have h := sitePressure_upper (axisSquare (n+1)) E δ hδ
  rw [axisSquare_card, Nat.cast_pow] at h
  refine (div_le_iff₀ (by positivity)).2 (h.trans ?_)
  change (((n+1:ℕ):ℝ)^2)*C ≤ C*(((n+2:ℕ):ℝ)^2)
  rw [mul_comm C]
  apply mul_le_mul_of_nonneg_right _ hC
  gcongr
  norm_num

private theorem squareValue_div_capacity (E : ℂ) (δ : ℝ) (L : ℕ) :
    squareValue E δ L/squareCapacityWeight L = squareTiles E δ L := by
  unfold squareValue squareCapacityWeight squareTiles
  field_simp

theorem squarePressure_tendsto (E : ℂ) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (squareValue E δ) atTop (𝓝 (sSup (Set.range (squareTiles E δ)))) := by
  let weight := fun n L => squareInsetWeight (n+2) L
  have hpos (L) : 0 < squareCapacityWeight L := by unfold squareCapacityWeight; positivity
  have hUpper : ∀ᶠ L in atTop,
      squareValue E δ L ≤ squareCapacityWeight L*sSup (Set.range (squareTiles E δ)) := by
    apply Eventually.of_forall
    intro L
    have hle := le_csSup (squareTiles_bddAbove E δ hδ) (Set.mem_range_self L)
    have hdiv : squareValue E δ L / squareCapacityWeight L ≤ sSup (Set.range (squareTiles E δ)) := by
      rw [squareValue_div_capacity]
      exact hle
    exact ((div_le_iff₀ (hpos L)).mp hdiv).trans_eq (mul_comm _ _)
  have hLower (n) : ∀ᶠ L in atTop, weight n L*squareTiles E δ n ≤ squareValue E δ L := by
    filter_upwards [eventually_ge_atTop (2*(n+2))] with L hL
    have hp := square_axis_tiles_lower (L+1) (n+2) (by omega) (by omega) E δ hδ
    have he : n+2-1 = n+1 := by omega
    simpa only [he, weight, squareInsetWeight, squareTiles, squareValue] using hp
  have hReverse (L) : ∀ᶠ M in atTop,
      weight L M*(squareValue E δ L / squareCapacityWeight L) ≤ squareValue E δ M := by
    rw [squareValue_div_capacity]
    exact hLower L
  exact (equal_pressure_of_two_buffered_packs (squareValue E δ) (squareValue E δ) (squareTiles E δ)
    squareCapacityWeight squareCapacityWeight weight weight weight
    tendsto_squareCapacityWeight tendsto_squareCapacityWeight hpos
    (fun n => tendsto_squareInsetWeight (n+2)) (fun n => tendsto_squareInsetWeight (n+2))
    (fun n => tendsto_squareInsetWeight (n+2)) hUpper hLower hLower hReverse).1

/-- The deterministic expected log-potential on axis squares at each fixed positive δ. -/
theorem axis_expected_logDet_tendsto (E : ℂ) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun L : ℕ => siteExpected (axisSquare (L+1)) E δ / (((L+1:ℕ):ℝ)^2)) atTop
      (𝓝 (sSup (Set.range (squareTiles E δ)) + (Real.log δ-1))) := by
  apply (squarePressure_tendsto E δ hδ |>.add tendsto_const_nhds).congr
  intro L
  simp only [sitePressure, squareValue, axisSquare_card, Nat.cast_pow]
  field_simp <;> ring

#print axioms square_axis_tiles_lower
#print axioms squarePressure_tendsto
#print axioms axis_expected_logDet_tendsto

end
end PC002675
