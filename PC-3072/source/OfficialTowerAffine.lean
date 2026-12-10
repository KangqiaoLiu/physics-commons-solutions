import OfficialTowerRaising
import WeightedTower

open PC003072 Matrix
namespace PC3072OfficialBridge
open AKLTSingleLiftAux
noncomputable section

/-- The exact official locality proof and exact virtual-charge recurrence
prolong any sufficient initial affine segment to all occupied even tower weights. -/
theorem official_tower_affine_to {n r : ℕ}
    (hr : 0 < r) (hrn : r ≤ n) {H : Operator n}
    (hH : H.IsHermitian) (hLoc : IsLocal .periodic r H)
    (hLift : H ∈ liftedAlgebra .periodic n)
    (E : ℕ → ℝ)
    (hE : ∀ k, H.toEuclideanLin (towerMode n k) = (E k : ℂ) • towerMode n k)
    (N : ℕ) (hNZ : ∀ k ≤ N, (towerMode n k).ofLp ≠ 0)
    (a b : ℝ)
    (hfirst : ∀ k < 2*r+1, k ≤ N → E k = a+b*(k:ℝ)) :
    ∀ k ≤ N, E k = a+b*(k:ℝ) := by
  let F : Operator n := chargeFilter H
  have hfLoc : IsLocal .periodic r F := chargeFilter_keeps_exact_range _ hrn hLoc
  let v : ℕ → Config n → ℂ := fun k => (towerMode n k).ofLp
  have hp : ∀ k ≤ N, F.mulVecLin (v k) = (E k : ℂ) • v k := by
    intro k hk
    have hmul : H *ᵥ v k = (E k : ℂ) • v k := congrArg WithLp.ofLp (hE k)
    apply chargeFilter_preserves_eigen (2*(k:ℂ)) (E k : ℂ) _ hmul
    intro s hs
    by_contra hq
    have hzero : v k s = 0 := if_neg hq
    exact hs hzero
  have hv : ∀ k ≤ N, v k ≠ 0 := hNZ
  have hh : ∀ k ≤ N, (E k : ℂ) = (a:ℂ)+(b:ℂ)*(k:ℂ) := by
    refine weighted_tower_affine (staggeredRaise n).mulVecLin F.mulVecLin v
      (fun k => (E k : ℂ)) (2*r+1) N ?_ hp (by omega) ?_ hv (a:ℂ) (b:ℂ) ?_
    · intro k _
      exact staggeredRaise_tower n k
    · exact official_local_iterBracket_zero hrn .periodic F hfLoc
    · intro k hk hkN
      exact_mod_cast hfirst k hk hkN
  intro k hk
  exact_mod_cast hh k hk

#print axioms official_tower_affine_to
end
end PC3072OfficialBridge
