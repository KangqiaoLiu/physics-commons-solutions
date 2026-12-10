import OfficialPeriodicBasis

open PC003072 Matrix
open scoped Matrix
namespace PC3072OfficialBridge
noncomputable section

theorem periodic_affine_from_mode_energies {n : ℕ} (he : Even n) (hn : 4 ≤ n)
    {H : Operator n} (a c : ℝ)
    (h : ∀ i : Probe n, H.toEuclideanLin (probeMode n i) =
      ((a : ℂ) + (c : ℂ) * probeCharge n i) • probeMode n i) :
    ∀ v ∈ officialCommonKernel .periodic n,
      H.toEuclideanLin v = (a : ℂ) • v + (c : ℂ) • (totalZ n).toEuclideanLin v := by
  let E : (Config n → ℂ) ≃ₗ[ℂ] State n :=
    (WithLp.linearEquiv 2 ℂ (Config n → ℂ)).symm
  let A : State n →ₗ[ℂ] State n :=
    H.toEuclideanLin - ((a:ℂ) • LinearMap.id + (c:ℂ) • (totalZ n).toEuclideanLin)
  let F : periodicKernel n →ₗ[ℂ] State n := A ∘ₗ E.toLinearMap ∘ₗ (periodicKernel n).subtype
  let B (i : Probe n) : periodicKernel n := ⟨(probeMode n i).ofLp,probeMode_mem he hn i⟩
  have hs : Submodule.span ℂ (Set.range B) ≤ LinearMap.ker F := by
    apply Submodule.span_le.mpr
    rintro u ⟨i,rfl⟩
    apply LinearMap.mem_ker.mpr
    change H.toEuclideanLin (probeMode n i) -
      ((a:ℂ) • probeMode n i + (c:ℂ) • (totalZ n).toEuclideanLin (probeMode n i)) = 0
    rw [h i, probeMode_totalZ, smul_smul, add_smul, sub_self]
  rw [official_periodic_modes_span he hn] at hs
  intro x hx
  have hx' := (periodicKernel_as_common (by omega) x).mpr hx
  have hf := LinearMap.mem_ker.mp (hs (show (⟨x.ofLp,hx'⟩ : periodicKernel n) ∈ ⊤ from trivial))
  change H.toEuclideanLin x -
    ((a:ℂ) • x + (c:ℂ) • (totalZ n).toEuclideanLin x) = 0 at hf
  exact sub_eq_zero.mp hf

theorem official_periodic_target_from_mode_energies {n r : ℕ}
    (he : Even n) (hn : 4 ≤ n) (hr : 0 < r) (hfit : r ≤ n)
    {H : Operator n} (hH : H.IsHermitian) (hl : IsLocal .periodic r H)
    (a c : ℝ) (h : ∀ i : Probe n, H.toEuclideanLin (probeMode n i) =
      ((a : ℂ) + (c : ℂ) * probeCharge n i) • probeMode n i) :
    ∃ (c : ℝ) (K : Operator n), K.IsHermitian ∧ IsLocal .periodic r K ∧
        K ∈ bondAlgebra .periodic n ∧ H = (c : ℂ) • totalZ n + K :=
  official_affine_implies_target (by omega) hr hfit hH hl a c
    (periodic_affine_from_mode_energies he hn a c h)

#print axioms official_periodic_target_from_mode_energies
end
end PC3072OfficialBridge
