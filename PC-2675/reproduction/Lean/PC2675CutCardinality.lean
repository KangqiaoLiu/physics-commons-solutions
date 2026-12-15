import Challenge
import PC2675ParityCore

open PC2675ParityCore

namespace PC002675
noncomputable section

theorem mem_frozen_cut (a b L : ℕ) (p : PC002675.Site) :
    p ∈ domain a b L ↔ |(cut p).1| ≤ (a*L : ℕ) ∧ |(cut p).2| ≤ (b*L : ℕ) := by
  unfold domain
  simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_Icc]
  constructor
  · exact And.right
  · intro h
    have box := cut_bounds_imply_box p (↑(a*L) : ℤ) (↑(b*L) : ℤ)
      (abs_le.mp h.1) (abs_le.mp h.2)
    have rad : (↑((a+b)*L) : ℤ) = (↑(a*L) : ℤ) + (↑(b*L) : ℤ) := by push_cast; ring
    exact ⟨by rw [rad]; simpa only [neg_add_rev, sub_eq_add_neg, add_comm] using box, h⟩

/-- Quotient by two in one cut direction is injective when coupled with the other cut
coordinate: the latter determines the lost parity bit. -/
theorem cut_strip_card_upper (S : Finset PC002675.Site) (A B d : ℕ)
    (hu : ∀ p ∈ S, -(A:ℤ) ≤ (cut p).1 ∧ (cut p).1 ≤ (A:ℤ)+1)
    (hv : ∀ p ∈ S, -(B:ℤ) ≤ (cut p).2 ∧ (cut p).2 ≤ (B:ℤ)+d) :
    S.card ≤ (A+1)*(2*B+d+1) := by
  let f : (↥S) → Fin (A+1) × Fin (2*B+d+1) := fun p =>
    (⟨(((cut p.val).1+(A:ℤ))/2).toNat, by
        obtain ⟨hl,hH⟩ := hu _ p.property
        omega⟩,
      ⟨((cut p.val).2+(B:ℤ)).toNat, by
        obtain ⟨hl,hH⟩ := hv _ p.property
        omega⟩)
  have hf : Function.Injective f := by
    intro p q he
    have h₁ := congrArg (fun z : Fin (A+1) × Fin (2*B+d+1) => z.1.val) he
    have h₂ := congrArg (fun z : Fin (A+1) × Fin (2*B+d+1) => z.2.val) he
    dsimp [f] at h₁ h₂
    obtain ⟨hpL,hpU⟩ := hu _ p.property
    obtain ⟨hqL,hqU⟩ := hu _ q.property
    obtain ⟨hpL',hpU'⟩ := hv _ p.property
    obtain ⟨hqL',hqU'⟩ := hv _ q.property
    have hy : (cut p.val).2 = (cut q.val).2 := by omega
    have hparp := cut_parity p.val
    have hparq := cut_parity q.val
    have hx : (cut p.val).1 = (cut q.val).1 := by omega
    exact Subtype.ext (by
      have hh := congrArg uncut (Prod.ext hx hy : cut p.val = cut q.val)
      simpa only [uncut_cut] using hh)
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] using
    Fintype.card_le_of_injective f hf

/-- Sharp leading cardinal bound. This avoids formalizing any exact alternating remainder. -/
theorem frozen_cut_card_upper (a b L : ℕ) :
    (domain a b L).card ≤ (a*L+1)*(2*(b*L)+1) := by
  have h := cut_strip_card_upper (domain a b L) (a*L) (b*L) 0
    (fun p hp => by
      have hh := abs_le.mp ((mem_frozen_cut a b L p).mp hp).1
      exact ⟨hh.1,by omega⟩)
    (fun p hp => by simpa using abs_le.mp ((mem_frozen_cut a b L p).mp hp).2)
  simpa only [add_zero] using h

/-- For every allowed second cut coordinate, select one parity-correct first coordinate
from each of A consecutive complete pairs. Their physical inverse images are distinct. -/
theorem frozen_cut_card_lower (a b L : ℕ) :
    (a*L)*(2*(b*L)+1) ≤ (domain a b L).card := by
  let A := a*L
  let B := b*L
  let v (j : Fin (2*B+1)) : ℤ := (j.val:ℤ)-(B:ℤ)
  let u (z : Fin A × Fin (2*B+1)) : ℤ := -(A:ℤ) + 2*(z.1.val:ℤ) + (v z.2+(A:ℤ))%2
  have hpar (z : Fin A × Fin (2*B+1)) : u z % 2 = v z.2 % 2 := by
    dsimp [u]
    omega
  let f : Fin A × Fin (2*B+1) → VolumeSite a b L := fun z =>
    ⟨uncut (u z,v z.2), by
      rw [mem_frozen_cut, cut_uncut _ (hpar z)]
      change |u z| ≤ (A:ℤ) ∧ |v z.2| ≤ (B:ℤ)
      have hA := z.1.isLt
      have hB := z.2.isLt
      dsimp only [u,v]
      exact ⟨abs_le.mpr ⟨by omega,by omega⟩,abs_le.mpr ⟨by omega,by omega⟩⟩⟩
  have hf : Function.Injective f := by
    intro p q he
    have hc := congrArg (fun s : VolumeSite a b L => cut s.val) he
    change cut (uncut (u p,v p.2)) = cut (uncut (u q,v q.2)) at hc
    rw [cut_uncut _ (hpar p), cut_uncut _ (hpar q)] at hc
    have h₁ : u p=u q := congrArg Prod.fst hc
    have h₂ : v p.2=v q.2 := congrArg Prod.snd hc
    apply Prod.ext
    · apply Fin.ext
      dsimp only [u] at h₁
      rw [h₂] at h₁
      omega
    · apply Fin.ext
      dsimp only [v] at h₂
      omega
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, A, B] using
    Fintype.card_le_of_injective f hf

#print axioms mem_frozen_cut
#print axioms cut_strip_card_upper
#print axioms frozen_cut_card_upper
#print axioms frozen_cut_card_lower

end
end PC002675
