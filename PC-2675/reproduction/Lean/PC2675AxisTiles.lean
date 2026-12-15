import PC2675SiteDelete
import PC2675SiteTranslate
import PC2675PitchGeometry
import Mathlib.Data.Int.Interval

open Filter MeasureTheory Matrix Set
open PC2675Pressure

namespace PC002675
noncomputable section

def axisSquare (n : ℕ) : Finset Site :=
  (Finset.Ico (0:ℤ) (n:ℤ)).product (Finset.Ico (0:ℤ) (n:ℤ))

theorem mem_axisSquare {p : Site} {n : ℕ} :
    p ∈ axisSquare n ↔ (0 ≤ p.1 ∧ p.1 < (n:ℤ)) ∧ (0 ≤ p.2 ∧ p.2 < (n:ℤ)) := by
  simp [axisSquare]

@[simp] theorem axisSquare_card (n : ℕ) : (axisSquare n).card = n^2 := by
  simp [axisSquare, Int.card_Ico, pow_two]

theorem axisSquare_mono : Monotone axisSquare := by
  intro n m h p hp
  obtain ⟨⟨hx,hX⟩,⟨hy,hY⟩⟩ := mem_axisSquare.mp hp
  have hc : (n:ℤ) ≤ (m:ℤ) := by exact_mod_cast h
  exact mem_axisSquare.mpr ⟨⟨hx,hX.trans_le hc⟩,⟨hy,hY.trans_le hc⟩⟩

def axisPitchOrigin (B : ℕ) (k : Site) : Site := ((B:ℤ)*k.1,(B:ℤ)*k.2)
def axisPitchCell (B : ℕ) (k : Site) : Finset Site :=
  (axisSquare B).map (siteShift (axisPitchOrigin B k))
def axisPitchCore (B : ℕ) (k : Site) : Finset Site :=
  (axisSquare (B-1)).map (siteShift (axisPitchOrigin B k))

private theorem eq_div_of_residual {x k P : ℤ} (hP : 0 < P)
    (hl : 0 ≤ x-P*k) (hu : x-P*k < P) : x/P=k := by
  have hn := Int.emod_nonneg x (ne_of_gt hP)
  have hm := Int.emod_lt_of_pos x hP
  have he := Int.emod_add_mul_ediv x P
  rcases lt_trichotomy (x/P) k with ht|ht|ht
  · have hq : P*(x/P+1) ≤ P*k := mul_le_mul_of_nonneg_left (by omega) hP.le
    rw [mul_add,mul_one] at hq
    omega
  · exact ht
  · have hq : P*(k+1) ≤ P*(x/P) := mul_le_mul_of_nonneg_left (by omega) hP.le
    rw [mul_add,mul_one] at hq
    omega

private theorem residual_of_eq_div {x k P : ℤ} (hP : 0 < P) (h : x/P=k) :
    0 ≤ x-P*k ∧ x-P*k<P := by
  have hn := Int.emod_nonneg x (ne_of_gt hP)
  have hm := Int.emod_lt_of_pos x hP
  have he := Int.emod_add_mul_ediv x P
  rw [h] at he
  omega

theorem mem_axisPitchCell {p k : Site} {B : ℕ} (hB : 0 < B) :
    p ∈ axisPitchCell B k ↔ axisCell (B:ℤ) p = k := by
  have hB' : 0 < (B:ℤ) := by exact_mod_cast hB
  constructor
  · intro hp
    obtain ⟨r,hr,rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨⟨hl,hu⟩,⟨hl',hu'⟩⟩ := mem_axisSquare.mp hr
    apply Prod.ext
    · change (r.1+(B:ℤ)*k.1)/(B:ℤ)=k.1
      exact eq_div_of_residual hB' (by omega) (by omega)
    · change (r.2+(B:ℤ)*k.2)/(B:ℤ)=k.2
      exact eq_div_of_residual hB' (by omega) (by omega)
  · intro hp
    have h₁ : p.1/(B:ℤ)=k.1 := congrArg Prod.fst hp
    have h₂ : p.2/(B:ℤ)=k.2 := congrArg Prod.snd hp
    refine Finset.mem_map.mpr ⟨(p.1-(B:ℤ)*k.1,p.2-(B:ℤ)*k.2),?_ ,?_⟩
    · exact mem_axisSquare.mpr ⟨residual_of_eq_div hB' h₁, residual_of_eq_div hB' h₂⟩
    · apply Prod.ext <;> change _ - _ + _ = _ <;> simp only [axisPitchOrigin] <;> omega

theorem axisPitchCore_subset_cell (B : ℕ) (k : Site) :
    axisPitchCore B k ⊆ axisPitchCell B k := by
  intro p hp
  obtain ⟨r,hr,rfl⟩ := Finset.mem_map.mp hp
  exact Finset.mem_map.mpr ⟨r, axisSquare_mono (Nat.sub_le _ _) hr, rfl⟩

private theorem axisPitchCore_bounds {B : ℕ} (hB : 0 < B) {k p : Site}
    (hp : p ∈ axisPitchCore B k) :
    (0 ≤ p.1-(B:ℤ)*k.1 ∧ p.1-(B:ℤ)*k.1<(B:ℤ)-1) ∧
    (0 ≤ p.2-(B:ℤ)*k.2 ∧ p.2-(B:ℤ)*k.2<(B:ℤ)-1) := by
  obtain ⟨r,hr,rfl⟩ := Finset.mem_map.mp hp
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := mem_axisSquare.mp hr
  change (0 ≤ r.1+_ - _ ∧ r.1+_ - _ < _) ∧ (0 ≤ r.2+_ - _ ∧ r.2+_ - _ < _)
  have hCast : ((B-1:ℕ):ℤ) = (B:ℤ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ B)]
    norm_num
  rw [hCast] at h₂ h₄
  simp only [axisPitchOrigin]
  exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩

private theorem gap_of_ordered_axis_cores {B k l x y : ℤ} (hB : 0 < B) (hk : k < l)
    (h : x-B*k < B-1) (h' : 0 ≤ y-B*l) : 2 ≤ y-x := by
  have hg : B*(k+1) ≤ B*l := mul_le_mul_of_nonneg_left (by omega) hB.le
  rw [mul_add,mul_one] at hg
  omega

private theorem gap_of_axis_cores {B k l x y : ℤ} (hB : 0 < B) (hk : k ≠ l)
    (hx : 0 ≤ x-B*k ∧ x-B*k < B-1) (hy : 0 ≤ y-B*l ∧ y-B*l < B-1) : 2 ≤ |x-y| := by
  rcases lt_or_gt_of_ne hk with h|h
  · have hab : y-x ≤ |x-y| := by
      simpa only [neg_sub] using neg_le_abs (x-y)
    exact (gap_of_ordered_axis_cores hB h hx.2 hy.1).trans hab
  · exact (gap_of_ordered_axis_cores hB h hy.2 hx.1).trans (le_abs_self (x-y))

theorem hopping_zero_of_physical_gap (p q : Site)
    (h : 2 ≤ |p.1-q.1| ∨ 2 ≤ |p.2-q.2|) : hopping p q = 0 := by
  rcases h with h|h
  · have hh : |p.1-q.1| ≠ 1 := by omega
    have he : p.1 ≠ q.1 := by intro he; simp [he] at h
    simp [hopping,hh,he]
  · have hh : |p.2-q.2| ≠ 1 := by omega
    have he : p.2 ≠ q.2 := by intro he; simp [he] at h
    simp [hopping,hh,he]

theorem axisPitchCores_separated {B : ℕ} (hB : 0 < B) {i j : Site} (hne : i ≠ j) :
    IsSeparated hopping (axisPitchCore B i) (axisPitchCore B j) := by
  have hgap (p q : Site) (hp : p ∈ axisPitchCore B i) (hq : q ∈ axisPitchCore B j) :
      2 ≤ |p.1-q.1| ∨ 2 ≤ |p.2-q.2| := by
    obtain ⟨hx,hy⟩ := axisPitchCore_bounds hB hp
    obtain ⟨hx',hy'⟩ := axisPitchCore_bounds hB hq
    have hB' : (0:ℤ)<B := by exact_mod_cast hB
    by_cases he : i.1=j.1
    · exact Or.inr (gap_of_axis_cores hB' (fun h => hne (Prod.ext he h)) hy hy')
    · exact Or.inl (gap_of_axis_cores hB' he hx hx')
  refine ⟨Finset.disjoint_left.mpr ?_, ?_⟩
  · intro p hp hq
    simpa using hgap p p hp hq
  · intro p hp q hq
    have h := hgap p q hp hq
    exact ⟨hopping_zero_of_physical_gap p q h,
      hopping_zero_of_physical_gap q p (by simpa only [abs_sub_comm] using h)⟩

/-- Exact finite comparison using all pitch cells which intersect the specified inset.
The geometry is supplied by the already checked cell-inset lemmas. -/
theorem pressure_axis_tiles_lower (S inner : Finset Site) (E : ℂ) (δ : ℝ) (hδ : 0 < δ)
    {B : ℕ} (hB : 0 < B) (hS : S.Nonempty)
    (hplace : ∀ p ∈ inner, ∀ q, axisCell (B:ℤ) p = axisCell (B:ℤ) q → q ∈ S) :
    (inner.card : ℝ)/(S.card : ℝ) * (sitePressure (axisSquare (B-1)) E δ / (B:ℝ)^2) ≤
      sitePressure S E δ / (S.card : ℝ) := by
  let J : Finset Site := inner.image (axisCell (B:ℤ))
  let G := exactSeparatedPressure E δ hδ
  have hcover : inner ⊆ J.biUnion (axisPitchCell B) := by
    intro p hp
    refine Finset.mem_biUnion.mpr ⟨axisCell (B:ℤ) p,Finset.mem_image_of_mem _ hp,?_⟩
    exact (mem_axisPitchCell hB).mpr rfl
  have hcore : J.biUnion (axisPitchCore B) ⊆ S := by
    intro q hq
    obtain ⟨k,hk,hq⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨p,hp,hpk⟩ := Finset.mem_image.mp hk
    exact hplace p hp q (hpk.trans ((mem_axisPitchCell hB).mp (axisPitchCore_subset_cell B k hq)).symm)
  have h := pressure_ge_inner_fraction G S inner J (axisPitchCell B) (axisPitchCore B)
    (B^2) (by positivity) hS (G.value (axisSquare (B-1))) (G.nonneg _)
    hcover (fun _ _ => by simp [axisPitchCell]) hcore
    (fun _ _ _ _ h => axisPitchCores_separated hB h)
    (fun k _ => sitePressure_shift _ E δ _)
  simpa only [G, exactSeparatedPressure, Nat.cast_pow] using h

#print axioms axisSquare_card
#print axioms mem_axisPitchCell
#print axioms axisPitchCores_separated
#print axioms pressure_axis_tiles_lower

end
end PC002675
