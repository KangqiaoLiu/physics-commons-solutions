import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Moments.Variance

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace PC2675Fluctuation

/-- No independence across n is used. This is essential for nested finite volumes
sampled from a single infinite onsite field. -/
theorem centered_ae_tendsto_of_quadratic_variance {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (H : ℕ → Ω → ℝ) (C : ℝ)
    (hL : ∀ n, MemLp (H n) 2 μ)
    (hV : ∀ n, variance (H n) μ ≤ C/((n:ℝ)+1)^2) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => H n ω - ∫ x, H n x ∂μ) atTop (𝓝 0) := by
  let e : ℕ → ℝ := fun k => 1/((k:ℝ)+1)
  let B : ℕ → ℕ → Set Ω := fun k n => {ω | e k ≤ |H n ω - ∫ x, H n x ∂μ|}
  have he (k : ℕ) : 0 < e k := by dsimp [e]; positivity
  have hBound (k n) : μ (B k n) ≤ ENNReal.ofReal (C/((n:ℝ)+1)^2/(e k)^2) :=
    (meas_ge_le_variance_div_sq (hL n) (he k)).trans
      (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hV n) (sq_nonneg _)))
  have hSum (k : ℕ) : Summable (fun n : ℕ => C/((n:ℝ)+1)^2/(e k)^2) := by
    have h := ((Real.summable_nat_pow_inv (p := 2)).2 (by decide)).comp_injective Nat.succ_injective
    have h' := h.mul_left (C / (e k)^2)
    convert h' using 1
    funext n
    simp only [Function.comp_apply, Nat.cast_succ]
    simp only [div_eq_mul_inv]
    ring
  have hBad (k : ℕ) : (∑' n, μ (B k n)) ≠ ∞ :=
    ((ENNReal.tsum_le_tsum (hBound k)).trans_lt (hSum k).tsum_ofReal_lt_top).ne
  have hGood : ∀ᵐ ω ∂μ, ∀ k, ∀ᶠ n in atTop, ω ∉ B k n :=
    ae_all_iff.2 (fun k => ae_eventually_notMem (hBad k))
  filter_upwards [hGood] with ω hω
  refine Metric.tendsto_nhds.2 (fun ε hε => ?_)
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [hω k] with n hn
  change ¬ e k ≤ |H n ω - ∫ x, H n x ∂μ| at hn
  simpa only [Real.dist_eq, sub_zero] using (lt_of_not_ge hn).trans (show e k < ε from hk)

#print axioms centered_ae_tendsto_of_quadratic_variance

end PC2675Fluctuation

