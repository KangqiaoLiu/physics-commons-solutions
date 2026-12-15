import PC2675CutCardinality
import PC2675AxisMean

open Set Filter
open PC2675Pressure PC2675ParityCore

namespace PC002675
noncomputable section

def paddedCutCell (A B : ℕ) : Finset PC002675.Site :=
  (domain (A+1) (B+1) 1).filter fun p =>
    -(A:ℤ) ≤ (cut p).1 ∧ (cut p).1 ≤ (A:ℤ)+1 ∧
    -(B:ℤ) ≤ (cut p).2 ∧ (cut p).2 ≤ (B:ℤ)+1

theorem mem_paddedCutCell {A B : ℕ} {p : PC002675.Site} :
    p ∈ paddedCutCell A B ↔
      (-(A:ℤ) ≤ (cut p).1 ∧ (cut p).1 ≤ (A:ℤ)+1) ∧
      (-(B:ℤ) ≤ (cut p).2 ∧ (cut p).2 ≤ (B:ℤ)+1) := by
  simp only [paddedCutCell, Finset.mem_filter, mem_frozen_cut, mul_one, Nat.cast_add, Nat.cast_one, abs_le]
  omega

private theorem cut_siteShift (t p : PC002675.Site) :
    cut (siteShift t p) = ((cut p).1+(cut t).1,(cut p).2+(cut t).2) := by
  have h : siteShift t p = (p.1+t.1,p.2+t.2) := rfl
  rw [h]
  apply Prod.ext <;> simp only [cut] <;> ring

def cutPitchOrigin (A B : ℕ) (k : PC002675.Site) : PC002675.Site :=
  (((A:ℤ)+1)*k.1+((B:ℤ)+1)*k.2, ((A:ℤ)+1)*k.1-((B:ℤ)+1)*k.2)

private theorem cut_cutPitchOrigin (A B : ℕ) (k : PC002675.Site) :
    cut (cutPitchOrigin A B k) = ((2*(A:ℤ)+2)*k.1,(2*(B:ℤ)+2)*k.2) := by
  apply Prod.ext <;> simp only [cut,cutPitchOrigin] <;> ring

def cutPitchCell (A B : ℕ) (k : PC002675.Site) : Finset PC002675.Site :=
  (paddedCutCell A B).map (siteShift (cutPitchOrigin A B k))
def cutPitchCore (A B : ℕ) (k : PC002675.Site) : Finset PC002675.Site :=
  (domain A B 1).map (siteShift (cutPitchOrigin A B k))

private theorem ediv_eq_iff_core_residual {x k P : ℤ} (hP : 0 < P) :
    x/P=k ↔ 0 ≤ x-P*k ∧ x-P*k<P := by
  have hn := Int.emod_nonneg x (ne_of_gt hP)
  have hm := Int.emod_lt_of_pos x hP
  have he := Int.emod_add_mul_ediv x P
  constructor
  · intro h
    rw [h] at he
    omega
  · intro h
    rcases lt_trichotomy (x/P) k with ht|ht|ht
    · have hq : P*(x/P+1) ≤ P*k := mul_le_mul_of_nonneg_left (by omega) hP.le
      rw [mul_add,mul_one] at hq
      omega
    · exact ht
    · have hq : P*(k+1) ≤ P*(x/P) := mul_le_mul_of_nonneg_left (by omega) hP.le
      rw [mul_add,mul_one] at hq
      omega

theorem mem_cutPitchCell {A B : ℕ} {p k : PC002675.Site} :
    p ∈ cutPitchCell A B k ↔ cutCell (A:ℤ) (B:ℤ) p = k := by
  have hP : 0 < 2*(A:ℤ)+2 := by positivity
  have hQ : 0 < 2*(B:ℤ)+2 := by positivity
  constructor
  · intro hp
    obtain ⟨r,hr,rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := mem_paddedCutCell.mp hr
    unfold cutCell
    rw [cut_siteShift, cut_cutPitchOrigin]
    apply Prod.ext
    · exact (ediv_eq_iff_core_residual hP).2 ⟨by omega,by omega⟩
    · exact (ediv_eq_iff_core_residual hQ).2 ⟨by omega,by omega⟩
  · intro hp
    let t := cutPitchOrigin A B k
    let r : PC002675.Site := (p.1-t.1,p.2-t.2)
    have hshift : siteShift t r = p := by
      apply Prod.ext <;> change _ - _ + _ = _ <;> omega
    have hu : ((cut p).1+(A:ℤ))/(2*(A:ℤ)+2) = k.1 := congrArg Prod.fst hp
    have hv : ((cut p).2+(B:ℤ))/(2*(B:ℤ)+2) = k.2 := congrArg Prod.snd hp
    have hu' := (ediv_eq_iff_core_residual hP).1 hu
    have hv' := (ediv_eq_iff_core_residual hQ).1 hv
    have hcu : cut r = ((cut p).1-(cut t).1,(cut p).2-(cut t).2) := by
      apply Prod.ext <;> simp only [r,cut] <;> ring
    rw [show cut t = _ from cut_cutPitchOrigin A B k] at hcu
    refine Finset.mem_map.mpr ⟨r,mem_paddedCutCell.mpr ?_,hshift⟩
    rw [hcu]
    exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩

theorem cutPitchCore_subset_cell (A B : ℕ) (k : PC002675.Site) :
    cutPitchCore A B k ⊆ cutPitchCell A B k := by
  intro p hp
  obtain ⟨r,hr,rfl⟩ := Finset.mem_map.mp hp
  have hh := (mem_frozen_cut A B 1 r).mp hr
  simp only [mul_one] at hh
  have hu := abs_le.mp hh.1
  have hv := abs_le.mp hh.2
  exact Finset.mem_map.mpr ⟨r, mem_paddedCutCell.mpr ⟨⟨hu.1,by omega⟩,⟨hv.1,by omega⟩⟩,rfl⟩

private theorem cutPitchCore_bounds {A B : ℕ} {k p : PC002675.Site}
    (hp : p ∈ cutPitchCore A B k) :
    |(cut p).1-(2*(A:ℤ)+2)*k.1| ≤ (A:ℤ) ∧
    |(cut p).2-(2*(B:ℤ)+2)*k.2| ≤ (B:ℤ) := by
  obtain ⟨r,hr,rfl⟩ := Finset.mem_map.mp hp
  rw [cut_siteShift, cut_cutPitchOrigin]
  simp only [add_sub_cancel_right]
  simpa only [mul_one] using (mem_frozen_cut A B 1 r).mp hr

private theorem ordered_cut_gap {A k l x y : ℤ} (hA : 0 ≤ A) (hkl : k < l)
    (hx : x-(2*A+2)*k ≤ A) (hy : -A ≤ y-(2*A+2)*l) : 2 ≤ y-x := by
  have hg : (2*A+2)*(k+1) ≤ (2*A+2)*l :=
    mul_le_mul_of_nonneg_left (by omega) (by omega)
  rw [mul_add,mul_one] at hg
  omega

private theorem cut_gap {A k l x y : ℤ} (hA : 0 ≤ A) (hkl : k ≠ l)
    (hx : |x-(2*A+2)*k| ≤ A) (hy : |y-(2*A+2)*l| ≤ A) : 2 ≤ |x-y| := by
  rcases lt_or_gt_of_ne hkl with h|h
  · have hu : y-x ≤ |x-y| := by simpa only [neg_sub] using neg_le_abs (x-y)
    exact (ordered_cut_gap hA h (abs_le.mp hx).2 (abs_le.mp hy).1).trans hu
  · exact (ordered_cut_gap hA h (abs_le.mp hy).2 (abs_le.mp hx).1).trans (le_abs_self _)

theorem hopping_zero_of_cut_gap (p q : PC002675.Site)
    (h : 2 ≤ |(cut p).1-(cut q).1| ∨ 2 ≤ |(cut p).2-(cut q).2|) : hopping p q = 0 := by
  have h₁ : ¬ (|p.1-q.1|=1 ∧ p.2=q.2) := by
    rintro ⟨hh,hy⟩
    have hsum : (cut p).1-(cut q).1=p.1-q.1 := by simp [cut,hy] <;> ring
    have hdiff : (cut p).2-(cut q).2=p.1-q.1 := by simp [cut,hy] <;> ring
    simp only [hsum,hdiff,hh] at h
    omega
  have h₂ : ¬ (p.1=q.1 ∧ |p.2-q.2|=1) := by
    rintro ⟨hx,hh⟩
    have hsum : (cut p).1-(cut q).1=p.2-q.2 := by simp [cut,hx] <;> ring
    have hdiff : (cut p).2-(cut q).2= -(p.2-q.2) := by simp [cut,hx] <;> ring
    simp only [hsum,hdiff,abs_neg,hh] at h
    omega
  simp [hopping,h₁,h₂]

theorem cutPitchCores_separated (A B : ℕ) {i j : PC002675.Site} (hne : i ≠ j) :
    IsSeparated hopping (cutPitchCore A B i) (cutPitchCore A B j) := by
  have hgap (p q : PC002675.Site) (hp : p ∈ cutPitchCore A B i) (hq : q ∈ cutPitchCore A B j) :
      2 ≤ |(cut p).1-(cut q).1| ∨ 2 ≤ |(cut p).2-(cut q).2| := by
    obtain ⟨hx,hy⟩ := cutPitchCore_bounds hp
    obtain ⟨hx',hy'⟩ := cutPitchCore_bounds hq
    by_cases he : i.1=j.1
    · exact Or.inr (cut_gap (by positivity) (fun h => hne (Prod.ext he h)) hy hy')
    · exact Or.inl (cut_gap (by positivity) he hx hx')
  refine ⟨Finset.disjoint_left.mpr ?_, ?_⟩
  · intro p hp hq
    simpa using hgap p p hp hq
  · intro p hp q hq
    have h := hgap p q hp hq
    exact ⟨hopping_zero_of_cut_gap p q h,
      hopping_zero_of_cut_gap q p (by simpa only [abs_sub_comm] using h)⟩

theorem paddedCutCell_card_le (A B : ℕ) : (paddedCutCell A B).card ≤ (A+1)*(2*B+2) := by
  have h := cut_strip_card_upper (paddedCutCell A B) A B 1
    (fun _ hp => (mem_paddedCutCell.mp hp).1) (fun _ hp => (mem_paddedCutCell.mp hp).2)
  exact h

/-- Reverse finite comparison: one full tilted tile carries the pressure of one
bare rhombus core. Its capacity upper bound already has the correct leading coefficient. -/
theorem pressure_cut_tiles_lower (S inner : Finset PC002675.Site) (A B : ℕ)
    (E : ℂ) (δ : ℝ) (hδ : 0 < δ) (hS : S.Nonempty)
    (hplace : ∀ p ∈ inner, ∀ q, cutCell (A:ℤ) (B:ℤ) p = cutCell (A:ℤ) (B:ℤ) q → q ∈ S) :
    (inner.card : ℝ)/(S.card : ℝ) *
        (sitePressure (domain A B 1) E δ / (((A+1)*(2*B+2):ℕ):ℝ)) ≤
      sitePressure S E δ / (S.card : ℝ) := by
  let J : Finset PC002675.Site := inner.image (cutCell (A:ℤ) (B:ℤ))
  let G := exactSeparatedPressure E δ hδ
  have hcover : inner ⊆ J.biUnion (cutPitchCell A B) := by
    intro p hp
    exact Finset.mem_biUnion.mpr
      ⟨cutCell (A:ℤ) (B:ℤ) p, Finset.mem_image_of_mem _ hp, mem_cutPitchCell.mpr rfl⟩
  have hcore : J.biUnion (cutPitchCore A B) ⊆ S := by
    intro q hq
    obtain ⟨k,hk,hq⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨p,hp,hpk⟩ := Finset.mem_image.mp hk
    exact hplace p hp q (hpk.trans (mem_cutPitchCell.mp (cutPitchCore_subset_cell A B k hq)).symm)
  have h := pressure_ge_inner_fraction G S inner J (cutPitchCell A B) (cutPitchCore A B)
    ((A+1)*(2*B+2)) (by positivity) hS (G.value (domain A B 1)) (G.nonneg _)
    hcover (fun _ _ => by simpa only [cutPitchCell, Finset.card_map] using paddedCutCell_card_le A B) hcore
    (fun _ _ _ _ h => cutPitchCores_separated A B h)
    (fun _ _ => sitePressure_shift _ E δ _)
  exact h

#print axioms mem_cutPitchCell
#print axioms cutPitchCores_separated
#print axioms paddedCutCell_card_le
#print axioms pressure_cut_tiles_lower

end
end PC002675
