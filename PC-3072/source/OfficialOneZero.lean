import OfficialPeriodicStates
import OfficialChargeFilter

open PC003072 Matrix
open scoped Matrix
namespace PC3072OfficialBridge
open PC3072BlockTensor PC3072IntegerMPS

noncomputable section

def oneZeroConfig {n : ℕ} (i : Fin n) : Config n :=
  fun s => if s = i then .zero else .plus

def oneZeroWave {n : ℕ} (c : Fin n → ℂ) : Config n → ℂ :=
  ∑ i : Fin n, c i • (Pi.single (oneZeroConfig i) 1 : Config n → ℂ)

theorem split_single_fiber {n k : ℕ} (j : Fin n) (hk : k ≤ n)
    (o : Outside (k:=k) j → Spin) (s : Config n) :
    fiber j hk (Pi.single s 1) o =
      if o = (coord j hk s).2 then (Pi.single (coord j hk s).1 1 : Config k → ℂ) else 0 := by
  classical
  funext t
  let e := coord j hk
  have he : e.symm (t,o) = s ↔ t = (e s).1 ∧ o = (e s).2 :=
    e.symm_apply_eq.trans Prod.ext_iff
  change (Pi.single s (1 : ℂ) : Config n → ℂ) (e.symm (t,o)) = _
  rw [Pi.single_apply]
  change (if e.symm (t,o) = s then (1 : ℂ) else 0) =
    (if o = (e s).2 then (Pi.single (e s).1 1 : Config k → ℂ) else 0) t
  simp only [he]
  by_cases h : o = (e s).2
  · simp only [he,h,and_true,if_true,Pi.single_apply]
  · simp only [he,h,and_false,if_false,Pi.zero_apply]

theorem oneZeroConfig_coord_inside {n : ℕ} (j : Fin n) (hn : 3 ≤ n) (i : Fin 3) :
    coord j hn (oneZeroConfig (blockSite j i)) = (oneZeroConfig i, fun _ => Spin.plus) := by
  apply Prod.ext
  · funext a
    change (if blockSite j a = blockSite j i then Spin.zero else Spin.plus) =
      (if a = i then Spin.zero else Spin.plus)
    simp only [(blockSite_injective j hn).eq_iff]
  · funext a
    change (if a.val = blockSite j i then Spin.zero else Spin.plus) = Spin.plus
    exact if_neg (fun h => a.property ⟨i,h.symm⟩)

theorem oneZeroConfig_coord_outside {n : ℕ} (j : Fin n) (hn : 3 ≤ n)
    (i : Outside (k:=3) j) : (coord j hn (oneZeroConfig i.val)).1 = allPlus 3 := by
  funext a
  exact if_neg fun h => i.property ⟨a,h⟩

theorem triple_zero_cert0 : physicalColumn high (1 : Fin 3) =
    EuclideanSpace.single (oneZeroConfig (1 : Fin 3)) (1 : ℂ) := by
  classical
  apply WithLp.ofLp_injective 2
  funext s
  have e (a b c : Spin) :
      (physicalColumn high (1 : Fin 3)).ofLp (![a,b,c] : Config 3) =
        (EuclideanSpace.single (oneZeroConfig (1 : Fin 3)) (1 : ℂ)).ofLp ![a,b,c] := by
    rw [PiLp.ofLp_single, Pi.single_apply]
    change ((high (certIndex ![a,b,c]) 1 : ℤ) : ℂ) = _
    have h (a b c : Spin) : high (certIndex ![a,b,c]) 1 =
        if ![a,b,c] = oneZeroConfig (1 : Fin 3) then (1 : ℤ) else 0 := by
      cases a <;> cases b <;> cases c <;> decide
    rw [h]
    split <;> simp
  have hs : (![s 0,s 1,s 2] : Config 3) = s := by
    funext k; fin_cases k <;> rfl
  simpa only [hs] using e (s 0) (s 1) (s 2)

theorem triple_zero_cert1 : physicalColumn high (2 : Fin 3) =
    EuclideanSpace.single (oneZeroConfig (2 : Fin 3)) (1 : ℂ) -
      EuclideanSpace.single (oneZeroConfig (0 : Fin 3)) (1 : ℂ) := by
  classical
  apply WithLp.ofLp_injective 2
  funext s
  have e (a b c : Spin) :
      (physicalColumn high (2 : Fin 3)).ofLp (![a,b,c] : Config 3) =
        ((EuclideanSpace.single (oneZeroConfig (2 : Fin 3)) (1 : ℂ)) -
         EuclideanSpace.single (oneZeroConfig (0 : Fin 3)) (1 : ℂ)).ofLp ![a,b,c] := by
    change ((high (certIndex ![a,b,c]) 2 : ℤ) : ℂ) =
      (EuclideanSpace.single (oneZeroConfig (2 : Fin 3)) (1 : ℂ)).ofLp ![a,b,c] -
        (EuclideanSpace.single (oneZeroConfig (0 : Fin 3)) (1 : ℂ)).ofLp ![a,b,c]
    simp only [PiLp.ofLp_single, Pi.single_apply]
    have h (a b c : Spin) : high (certIndex ![a,b,c]) 2 =
        (if ![a,b,c] = oneZeroConfig (2 : Fin 3) then (1 : ℤ) else 0) -
        (if ![a,b,c] = oneZeroConfig (0 : Fin 3) then (1 : ℤ) else 0) := by
      cases a <;> cases b <;> cases c <;> decide
    rw [h, Int.cast_sub]
    split <;> split <;> simp_all
  have hs : (![s 0,s 1,s 2] : Config 3) = s := by
    funext k; fin_cases k <;> rfl
  simpa only [hs] using e (s 0) (s 1) (s 2)


theorem fiber_wave_sum {n : ℕ} (hn : 3 ≤ n) (j : Fin n) (o : Outside (k:=3) j → Spin)
    (c : Fin n → ℂ) :
    fiber j hn (oneZeroWave c) o =
      ∑ i : Fin n, c i • fiber j hn (Pi.single (oneZeroConfig i) 1) o := by
  funext s
  simp only [fiber,oneZeroWave,Finset.sum_apply,Pi.smul_apply]

theorem oneZeroWave_fiber_mem {n : ℕ} (hn : 3 ≤ n) (j : Fin n)
    (o : Outside (k:=3) j → Spin) (c : Fin n → ℂ)
    (hc : c (blockSite j (0 : Fin 3)) = -c (blockSite j (2 : Fin 3))) :
    WithLp.toLp 2 (fiber j hn (oneZeroWave c) o) ∈ tripleScarSpace := by
  classical
  rw [fiber_wave_sum]
  let F : Fin n → (Config 3 → ℂ) := fun i => c i • fiber j hn (Pi.single (oneZeroConfig i) 1) o
  change WithLp.toLp 2 (∑ i : Fin n, F i) ∈ tripleScarSpace
  rw [← (sitesEquiv j hn).sum_comp F, Fintype.sum_sum_type]
  change WithLp.toLp 2 ((∑ i : Fin 3, F (blockSite j i)) + ∑ i : Outside (k:=3) j, F i.val) ∈ tripleScarSpace
  have inBlock (i : Fin 3) : F (blockSite j i) =
      if o = (fun _ => Spin.plus) then c (blockSite j i) • (Pi.single (oneZeroConfig i) 1 : Config 3 → ℂ)
      else 0 := by
    unfold F
    rw [split_single_fiber, oneZeroConfig_coord_inside]
    split <;> simp_all
  have left : WithLp.toLp 2 (∑ i : Fin 3, F (blockSite j i)) ∈ tripleScarSpace := by
    simp_rw [inBlock]
    by_cases h : o = (fun _ => Spin.plus)
    · simp only [if_pos h, Fin.sum_univ_three, add_assoc]
      have e₀ := high_weight_column_mem (0 : Fin 3)
      have e₁ := high_weight_column_mem (1 : Fin 3)
      have e₂ := high_weight_column_mem (2 : Fin 3)
      rw [triple_zero_cert0] at e₁
      rw [triple_zero_cert1] at e₂
      have hh :
          WithLp.toLp 2
            (c (blockSite j (0 : Fin 3)) • Pi.single (oneZeroConfig (0 : Fin 3)) 1 +
              (c (blockSite j (1 : Fin 3)) • Pi.single (oneZeroConfig (1 : Fin 3)) 1 +
              c (blockSite j (2 : Fin 3)) • Pi.single (oneZeroConfig (2 : Fin 3)) 1)) =
            c (blockSite j (1 : Fin 3)) • EuclideanSpace.single (oneZeroConfig (1 : Fin 3)) 1 +
            c (blockSite j (2 : Fin 3)) •
            (EuclideanSpace.single (oneZeroConfig (2 : Fin 3)) 1 -
              EuclideanSpace.single (oneZeroConfig (0 : Fin 3)) 1) := by
        apply WithLp.ofLp_injective 2
        simp only [PiLp.ofLp_single, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub,
          WithLp.ofLp_toLp, hc, neg_smul, smul_sub]
        abel
      convert tripleScarSpace.add_mem (tripleScarSpace.smul_mem (c (blockSite j (1 : Fin 3))) e₁)
        (tripleScarSpace.smul_mem (c (blockSite j (2 : Fin 3))) e₂) using 1
    · simp [h]
  have right : WithLp.toLp 2 (∑ i : Outside (k:=3) j, F i.val) ∈ tripleScarSpace := by
    rw [WithLp.toLp_sum]
    apply Submodule.sum_mem
    intro i _
    unfold F
    rw [split_single_fiber, oneZeroConfig_coord_outside]
    by_cases h : o = (coord j hn (oneZeroConfig i.val)).2
    · rw [if_pos h]
      change c i.val • EuclideanSpace.single (allPlus 3) 1 ∈ tripleScarSpace
      rw [← triple_plus_cert]
      exact tripleScarSpace.smul_mem _ (high_weight_column_mem 0)
    · simp [h]
  exact tripleScarSpace.add_mem left right

theorem periodic_oneZero_mem {n : ℕ} (hn : 3 ≤ n) (c : Fin n → ℂ)
    (hc : ∀ j : Fin n, c (blockSite j (0 : Fin 3)) = -c (blockSite j (2 : Fin 3))) :
    oneZeroWave c ∈ periodicKernel n :=
  (mem_periodicKernel_iff _).mpr fun j =>
    official_bulk_of_all_fibers hn j _ (fun o => oneZeroWave_fiber_mem hn j o c (hc j))

#print axioms periodic_oneZero_mem

#print axioms triple_zero_cert0
#print axioms triple_zero_cert1
end
end PC3072OfficialBridge
