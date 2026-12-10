import OfficialCyclicEnergyRow
import EnergyLayoutNeighbors
import OfficialTowerModes

open PC003072 Matrix
namespace PC3072OfficialBridge
open PC3072Energy PC3072WordReduction PC3072IntegerMPS PC3072CyclicGeometry
open scoped Matrix
noncomputable section

theorem wordWeight_cast (w : Word) :
    ((wordWeight w : ℤ) : ℂ) = (w.map (spinZ ∘ letterSpin)).sum := by
  induction w with
  | nil => simp [wordWeight]
  | cons a w ih =>
    rw [← List.singleton_append, wordWeight_append, Int.cast_add, ih]
    simp only [List.singleton_append,List.map_cons,List.sum_cons,Function.comp_apply]
    congr 1
    cases a <;> simp [wordWeight,letterSpin,spinZ] <;> norm_num

theorem span_append_blocks (a b : List Block) : span (a++b) = span a + span b := by
  simp [span,List.map_append,List.sum_append]

/-- Pinching each summand conserves its global weight, so its rows at
a fixed charge are exactly the rows of the fixed weight vector. -/
theorem chargeFilter_commutes_chainCharge {n : ℕ} (H : Operator n) :
    Commute (totalZ n) (chargeFilter H) := by
  apply (charge_zero_off_weight_iff _).mpr
  intro s t hst
  simp [chargeFilter,hst]

set_option maxHeartbeats 1500000 in
theorem official_initial_tower_affine {n r : ℕ}
    (he : Even n) (hn : 3 ≤ n) (hr : 0 < r) (hrn : r ≤ n)
    (hsize : 4*(2*r+1)*(r+4) ≤ n)
    {H : Operator n} (hLoc : IsLocal .periodic r H)
    (E : ℕ → ℝ)
    (hE : ∀ k, H.toEuclideanLin (towerMode n k) = (E k : ℂ) • towerMode n k) :
    ∀ k ≤ 2*r+1, E k = E 0+(E 1-E 0)*(k:ℝ) := by
  classical
  let M := 2*r+1
  have hne : n%2=0 := by obtain ⟨m,hm⟩ := he; omega
  obtain ⟨slack,hslack⟩ := layout_size n r hne hsize
  let bs := layout r M slack
  have hnum : 3 ≤ bs.length := by simp [bs,layout_count,M]; omega
  have hbs : span bs = n := by
    rw [show bs = layout r M slack by rfl, layout_span]
    rw [if_neg (show M ≠ 0 by dsimp [M]; omega),hslack]
    dsimp [M]
    ring
  have hv : ∀ b ∈ bs, b.valid := fun b hb => (layout_valid r M slack b hb).1
  have hlen (S : Finset ℕ) : (blocksWord bs S).length = n := (blocks_length bs S hv).trans hbs
  let word (S : Finset ℕ) := blocksWord bs S
  let config (S : Finset ℕ) := cutConfig 0 (word S) (hlen S)
  let A := chargeFilter H
  obtain ⟨T,_,hsum⟩ := chargeFilter_keeps_exact_range .periodic hrn hLoc
  change A = _ at hsum
  let R (j : Fin n) (S : Finset ℕ) :=
    ((embedBlock j (T j) *ᵥ coherentTrace) (config S)) / coherentTrace (config S)
  have hgeom (j : Fin n) : OneBit (R j) := by
    obtain ⟨pre,post,a,b,rest,off,hpre,hrot,hj,hoff,hrest⟩ :=
      locate_cyclic_pair bs j.val (hbs.symm ▸ j.isLt) hnum
    have hvalid' : ∀ c ∈ post++pre, c.valid ∧ r ≤ c.len := by
      intro c hc
      apply layout_valid r M slack c
      change c ∈ bs
      rw [hpre]
      simpa only [List.mem_append,or_comm] using hc
    have ha := hvalid' a (by rw [hrot]; simp)
    have hb := hvalid' b (by rw [hrot]; simp)
    have hvrest : ∀ c ∈ rest, c.valid := by
      intro c hc
      exact (hvalid' c (by rw [hrot]; simp [hc])).1
    have hab := layout_cyclic_passive pre post rest a b hpre hrot
    have hpre_lt : span pre < n := by have := j.isLt; omega
    have hpre_even : Even (span pre) := by obtain ⟨k,hk⟩ := span_even pre; exact ⟨k,by omega⟩
    have hstart : cutSite (by omega : 0<n) (span pre+off) = j := by
      apply Fin.ext
      rw [cutSite,← hj]
      exact Nat.mod_eq_of_lt j.isLt
    let U (S : Finset ℕ) := a.word S ++ b.word S
    let W (S : Finset ℕ) := blocksWord rest S
    have hmeet (S : Finset ℕ) : U S++W S = blocksWord post S ++ blocksWord pre S := by
      rw [← blocksWord_append, hrot]
      simp [U,W,List.append_assoc]
    have hwlen (S : Finset ℕ) : (U S ++ W S).length = n := by
      have hh := hlen S
      rw [hpre,blocksWord_append] at hh
      rw [hmeet,List.length_append,add_comm,← List.length_append,hh]
    have hcut (S : Finset ℕ) : config S = cutConfig (span pre) (U S++W S) (hwlen S) := by
      have hu : (blocksWord pre S ++ blocksWord post S).length = n := by
        rw [← blocksWord_append, ← hpre]; exact hlen S
      have hw : (blocksWord post S ++ blocksWord pre S).length = n := by
        rw [← hmeet]; exact hwlen S
      have hplen : (blocksWord pre S).length = span pre :=
        blocks_length pre S (fun c hc => hv c (by rw [hpre]; simp [hc]))
      have hcfg : config S = cutConfig 0 (blocksWord pre S ++ blocksWord post S) hu := by
        apply cutConfig_words_eq 0 (hlen S) hu
        change blocksWord bs S = _
        rw [hpre, blocksWord_append]
      rw [hcfg]
      have hrot' := cutConfig_append_rotation 0 (blocksWord pre S) (blocksWord post S) hu hw
      rw [hplen, zero_add] at hrot'
      rw [hrot']
      exact cutConfig_words_eq (span pre) hw (hwlen S) (hmeet S).symm
    have hfit (S : Finset ℕ) : off+r ≤ n := by
      have ht := window_in_pair a b off r r hoff le_rfl hb.2
      have hm : (U S).length = a.len+b.len := by
        simp [U, block_word_length a ha.1, block_word_length b hb.1]
      have htotal := hwlen S
      rw [List.length_append,hm] at htotal
      omega
    have hR (S : Finset ℕ) : R j S =
        fullRow (U S) (W S) off r (wordColumns r) (wordEntry (T j)) := by
      unfold R
      rw [hcut]
      simpa only [hstart] using
        (official_coherent_fullRow he (by omega) hrn (span pre) off hpre_lt hpre_even
          (U S) (W S) (hwlen S) (hfit S) (T j))
    unfold OneBit
    simp_rw [hR]
    exact local_one_bit a b rest ha.1 hb.1 hvrest hrest hab
      off r r hoff le_rfl hb.2 (wordColumns r) (wordEntry (T j))
      (fun _ h => wordColumns_width h)
  have hRows (S : Finset ℕ) (hS : S ⊆ Finset.range M) :
      (∑ t : Fin n,R t S) = (E S.card : ℂ) := by
    have hword : wordOfConfig (config S) = word S := by
      rw [show config S = cutConfig 0 (word S) (hlen S) by rfl,wordOf_cutConfig]
      simp [physical]
    have hcharge : chainCharge (config S) = 2*(S.card:ℂ) := by
      rw [word_charge,hword,← wordWeight_cast]
      have hw : wordWeight (word S) = 2*(S.card:ℤ) := layout_weight r M slack S hS
      rw [hw]
      norm_num
    have hamp : coherentTrace (config S) ≠ 0 := by
      unfold coherentTrace
      rw [hword]
      exact_mod_cast blocks_trace_ne bs S hv (by intro h; simp [h] at hnum)
    have hEig : A *ᵥ (towerMode n S.card).ofLp = (E S.card : ℂ) • (towerMode n S.card).ofLp := by
      apply chargeFilter_preserves_eigen (2*(S.card:ℂ)) (E S.card : ℂ)
      · intro s hs
        by_contra hh
        exact hs (if_neg hh)
      · exact congrArg WithLp.ofLp (hE S.card)
    have hg := weightPart_mulVec_of_commute A (chargeFilter_commutes_chainCharge H)
      coherentTrace (2*(S.card:ℂ))
    have hval := congrFun (hg.symm.trans hEig) (config S)
    have hval' : (A *ᵥ coherentTrace) (config S) = (E S.card : ℂ) * coherentTrace (config S) := by
      simpa [towerMode,weightPart,hcharge,Pi.smul_apply,smul_eq_mul] using hval
    simp only [R]
    rw [← Finset.sum_div, ← Finset.sum_apply, ← Matrix.sum_mulVec, ← hsum, hval',
      mul_div_assoc, div_self hamp, mul_one]
  intro k hk
  have hx := initial_affine (Finset.univ : Finset (Fin n)) R (fun k => (E k:ℂ)) M
    (by dsimp [M]; omega) (fun j _ => hgeom j) hRows k hk
  exact_mod_cast hx

#print axioms official_initial_tower_affine
end
end PC3072OfficialBridge
