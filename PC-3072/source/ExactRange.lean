import Challenge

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
