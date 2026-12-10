import OfficialEnergyFinish
import OfficialOpenConclusion

open PC003072
open PC3072OfficialBridge

set_option maxHeartbeats 1000000 in
theorem pc3072_verified_answer (bc : Boundary) (r : ℕ) (hr : 0 < r) :
    ∃ N : ℕ, max 3 r ≤ N ∧
      ∀ n : ℕ, N ≤ n → (bc = .periodic → Even n) →
        ∀ H : Operator n, H.IsHermitian → IsLocal bc r H → H ∈ liftedAlgebra bc n →
          ∃ (c : ℝ) (K : Operator n), K.IsHermitian ∧ IsLocal bc r K ∧
            K ∈ bondAlgebra bc n ∧ H = (c : ℂ) • totalZ n + K := by
  refine ⟨max (max 4 r) (4*(2*r+1)*(r+4)), by omega, ?_⟩
  intro n hn he H hH hLoc hL
  cases bc with
  | openEnds => exact official_open_target (by omega) hr (by omega) hH hLoc hL
  | periodic => exact official_periodic_target (he rfl) (by omega) hr (by omega) (by omega) hH hLoc hL

#print axioms pc3072_verified_answer
