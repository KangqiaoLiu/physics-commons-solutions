import OfficialOpenLeft
import OfficialChargeFilter
import Mathlib.Analysis.InnerProductSpace.Spectrum
import OfficialLiftWeights

open PC003072 Matrix
open scoped Matrix InnerProductSpace
namespace PC3072OfficialBridge
open PC3072WordReduction PC3072WordReduction.Letter PC3072CyclicGeometry

noncomputable section

theorem word_charge {n : ℕ} (s : Config n) :
    chainCharge s = ((wordOfConfig s).map (spinZ ∘ letterSpin)).sum := by
  simp [chainCharge, wordOfConfig, List.map_ofFn, List.sum_ofFn, Function.comp_def]

theorem open_charge_support {n : ℕ} (hn : 3 ≤ n) {v : State n}
    (hv : v ∈ officialCommonKernel .openEnds n) (s : Config n) (hs : v.ofLp s ≠ 0) :
    chainCharge s = (n : ℂ) ∨ chainCharge s = (n : ℂ) - 1 := by
  obtain ⟨w,hw,hsw⟩ := wordAtCut 0 s
  have h : cutAmp v.ofLp 0 w ≠ 0 := by simpa only [cutAmp,dif_pos hw,hsw] using hs
  have he : wordOfConfig s = w := by
    rw [← hsw, wordOf_cutConfig]
    simp [physical]
  rcases official_open_word_support hn v hv w hw h with ha | ⟨i,j,hij,ha⟩
  · left
    rw [word_charge, he,ha]
    simp [spinZ,letterSpin,Function.comp_def]
  · right
    rw [word_charge,he,ha]
    have hc : ((i+j+1 : ℕ) : ℂ) = n := by exact_mod_cast hij
    simp [spinZ,letterSpin,Function.comp_def] at *
    linear_combination hc

theorem realEigenvalue_of_hermitian {n : ℕ} {H : Operator n} (hH : H.IsHermitian)
    {x : State n} (hx : x ≠ 0) {z : ℂ} (hz : H.toEuclideanLin x = z • x) :
    (z.re : ℂ) = z := by
  have hs : H.toEuclideanLin.IsSymmetric := by
    apply (LinearMap.isSymmetric_iff_isSelfAdjoint _).mpr
    apply LinearMap.isSelfAdjoint_iff'.mpr
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hH.eq]
  have he : Module.End.HasEigenvalue H.toEuclideanLin z :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hz,hx⟩
  exact RCLike.conj_eq_iff_re.mp (hs.conj_eigenvalue_eq_self he)

theorem uniform_real_on_charge {bc : Boundary} {n : ℕ} {H : Operator n}
    (hH : H.IsHermitian) (hL : H ∈ liftedAlgebra bc n) (q : ℂ) :
    ∃ E : ℝ, ∀ v ∈ officialCommonKernel bc n,
      (totalZ n).toEuclideanLin v = q • v → H.toEuclideanLin v = (E : ℂ) • v := by
  classical
  by_cases h : ∃ v ∈ officialCommonKernel bc n,
      (totalZ n).toEuclideanLin v = q • v ∧ v ≠ 0
  · obtain ⟨u,hu,huq,hun⟩ := h
    obtain ⟨E,heu,_⟩ := official_lift_shares_charge hL hu hu huq huq
    refine ⟨E.re, fun v hv hvq => ?_⟩
    obtain ⟨F,hfu,hfv⟩ := official_lift_shares_charge hL hu hv huq hvq
    have hFE : F = E := by
      apply eq_of_sub_eq_zero
      rcases smul_eq_zero.mp (show (F-E) • u = 0 by rw [sub_smul, ← hfu, ← heu,sub_self]) with h | h
      · exact h
      · exact (hun h).elim
    rwa [realEigenvalue_of_hermitian hH hun heu, ← hFE]
  · refine ⟨0, fun v hv hq => ?_⟩
    have hz : v = 0 := by
      by_contra hn
      exact h ⟨v,hv,hq,hn⟩
    simp [hz]

#print axioms open_charge_support
#print axioms uniform_real_on_charge
end
end PC3072OfficialBridge
