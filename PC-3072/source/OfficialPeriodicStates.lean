import OfficialCoherentTrace
import OfficialPeriodicBound

open PC003072 Matrix
open scoped Matrix
namespace PC3072OfficialBridge
open PC3072BlockTensor PC3072IntegerMPS

noncomputable section

theorem mem_periodicKernel_iff {n : ℕ} (v : Config n → ℂ) :
    v ∈ periodicKernel n ↔ ∀ j : Fin n, embedBlock j bulkProjector *ᵥ v = 0 := by
  refine ⟨periodicKernel_mem, ?_⟩
  intro h
  exact (Submodule.mem_iInf (fun j : Fin n => LinearMap.ker (embedBlock j bulkProjector).mulVecLin)).mpr
    (fun j => LinearMap.mem_ker.mpr (h j))

theorem periodic_coherent_mem {n : ℕ} (hn : 3 ≤ n) (he : Even n) :
    (coherentTrace : Config n → ℂ) ∈ periodicKernel n :=
  (mem_periodicKernel_iff _).mpr (periodic_coherent_annihilation hn he)

def allPlus (n : ℕ) : Config n := fun _ => .plus

theorem triple_plus_cert : physicalColumn high (0 : Fin 3) =
    EuclideanSpace.single (allPlus 3) (1 : ℂ) := by
  classical
  apply WithLp.ofLp_injective 2
  funext s
  have e (a b c : Spin) :
      (physicalColumn high (0 : Fin 3)).ofLp (![a,b,c] : Config 3) =
        (EuclideanSpace.single (allPlus 3) (1 : ℂ)).ofLp ![a,b,c] := by
    rw [PiLp.ofLp_single, Pi.single_apply]
    change ((high (certIndex ![a,b,c]) 0 : ℤ) : ℂ) = _
    have h (a b c : Spin) : high (certIndex ![a,b,c]) 0 =
        if ![a,b,c] = allPlus 3 then (1 : ℤ) else 0 := by
      cases a <;> cases b <;> cases c <;> decide
    rw [h]
    split <;> simp
  have hs : (![s 0,s 1,s 2] : Config 3) = s := by
    funext k; fin_cases k <;> rfl
  simpa only [hs] using e (s 0) (s 1) (s 2)

theorem plus_fiber_mem {n : ℕ} (hn : 3 ≤ n) (j : Fin n) (o : Outside (k := 3) j → Spin) :
    WithLp.toLp 2 (fiber j hn (Pi.single (allPlus n) 1) o) ∈ tripleScarSpace := by
  classical
  let e := coord (k:=3) j hn
  let t := allPlus 3
  let p := e (allPlus n)
  have ep : p.1 = t := rfl
  have h (s : Config 3) : fiber j hn (Pi.single (allPlus n) 1) o s =
      if (s,o) = p then 1 else 0 := by
    change (Pi.single (allPlus n) (1 : ℂ) : Config n → ℂ) (e.symm (s,o)) = _
    rw [Pi.single_apply]
    have h' : e.symm (s,o) = allPlus n ↔ (s,o) = p := e.symm_apply_eq
    simp only [h']
  by_cases ho : o = p.2
  · have hh : WithLp.toLp 2 (fiber j hn (Pi.single (allPlus n) 1) o) =
        EuclideanSpace.single t 1 := by
      apply WithLp.ofLp_injective 2
      funext s
      change fiber j hn (Pi.single (allPlus n) 1) o s = (EuclideanSpace.single t (1 : ℂ)).ofLp s
      rw [h, PiLp.ofLp_single, Pi.single_apply]
      simp [Prod.ext_iff, ho, ep, eq_comm]
    rw [hh, show t = allPlus 3 from rfl, ← triple_plus_cert]
    exact high_weight_column_mem 0
  · have hh : WithLp.toLp 2 (fiber j hn (Pi.single (allPlus n) 1) o) = (0 : State 3) := by
      apply WithLp.ofLp_injective 2
      funext s
      change fiber j hn (Pi.single (allPlus n) 1) o s = 0
      simp [h, Prod.ext_iff, ho]
    rw [hh]
    exact tripleScarSpace.zero_mem

theorem periodic_allPlus_mem {n : ℕ} (hn : 3 ≤ n) :
    Pi.single (allPlus n) 1 ∈ periodicKernel n :=
  (mem_periodicKernel_iff _).mpr fun j => official_bulk_of_all_fibers hn j _ (plus_fiber_mem hn j)

#print axioms periodic_allPlus_mem
#print axioms periodic_coherent_mem
end
end PC3072OfficialBridge
