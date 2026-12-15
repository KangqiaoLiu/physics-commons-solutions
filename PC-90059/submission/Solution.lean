import Definitions
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UnitInterval

/- ScaleModel -/
section
namespace Metronome.Certified
open scoped BigOperators
noncomputable section

def resonantParams (n : ℕ) (A μ c d K τ b : ℝ) : Parameters :=
  ⟨1,μ⁻¹-(n:ℝ),1,1,c,d/μ,K/μ,A*c*τ,A*b⟩

def scaleState {n : ℕ} (A μ : ℝ) (Y : State n) : State n :=
  ((A*μ*Y.1.1,A*μ*Y.1.2),(fun i => A*Y.2.1 i,fun i => A*Y.2.2 i))

def driveSign (q : Mode) : ℝ :=
  match q with
  | .pushPositive => 1
  | .pushNegative => -1
  | _ => 0

def scaledResid {n : ℕ} (A c τ : ℝ) (Y : State n) (q : Modes n) (i : Fin n) : ℝ :=
  c*τ*driveSign (q i) - c*Y.2.2 i - Real.sin (A*Y.2.1 i)/A

def scaledDenom {n : ℕ} (A μ : ℝ) (Y : State n) : ℝ :=
  1-μ*∑ i, Real.cos (A*Y.2.1 i)^2

def scaledBeam {n : ℕ} (A μ c d K τ : ℝ) (Y : State n) (q : Modes n) : ℝ :=
  (-d*Y.1.2-K*Y.1.1 -
    (∑ i, Real.cos (A*Y.2.1 i) * scaledResid A c τ Y q i) +
    A*∑ i, (Y.2.2 i)^2 * Real.sin (A*Y.2.1 i)) / scaledDenom A μ Y

def scaledField {n : ℕ} (A μ c d K τ : ℝ) (Y : State n) (q : Modes n) : State n :=
  ((Y.1.2,scaledBeam A μ c d K τ Y q),(Y.2.2,fun i =>
    scaledResid A c τ Y q i - μ*scaledBeam A μ c d K τ Y q * Real.cos (A*Y.2.1 i)))

opaque resonantParamsPhysical {n : ℕ} {A μ c d K τ b : ℝ}
    (hA : 0 < A) (hμ : 0 < μ) (hm : μ*(n:ℝ) < 1)
    (hc : 0 < c) (hd : 0 < d) (hK : 0 < K) (hτ : 0 < τ) (hb : 0 < b)
    (hγ : A*b < Real.pi) :
    (resonantParams n A μ c d K τ b).Physical := by
  have hm' : 0 < μ⁻¹-(n:ℝ) := by
    apply sub_pos.mpr
    rw [inv_eq_one_div,lt_div_iff₀ hμ, mul_comm]
    exact hm
  exact ⟨zero_lt_one,hm',zero_lt_one,zero_lt_one,hc,div_pos hd hμ,
    div_pos hK hμ,mul_pos (mul_pos hA hc) hτ,mul_pos hA hb,hγ⟩

opaque denominatorUnderScale {n : ℕ} (A μ c d K τ b : ℝ) (Y : State n)
    (hμ : μ ≠ 0) :
    μ * General.denominator (resonantParams n A μ c d K τ b) (scaleState A μ Y) =
      scaledDenom A μ Y := by
  have hsum :
      (∑ i, Real.sin (A*Y.2.1 i)^2)+(∑ i, Real.cos (A*Y.2.1 i)^2)=(n:ℝ) := by
    rw [← Finset.sum_add_distrib]
    simp [Real.sin_sq_add_cos_sq]
  change μ*(μ⁻¹-(n:ℝ)+1*(∑ i, Real.sin (A*Y.2.1 i)^2)) =
    1-μ*(∑ i, Real.cos (A*Y.2.1 i)^2)
  calc
    _ = μ*μ⁻¹-μ*((n:ℝ)-(∑ i, Real.sin (A*Y.2.1 i)^2)) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hμ]; congr 1; congr 1; linarith

opaque residualUnderScale {n : ℕ} (A μ c d K τ b : ℝ) (Y : State n) (q : Modes n)
    (i : Fin n) (hA : A ≠ 0) :
    General.residual (resonantParams n A μ c d K τ b) (scaleState A μ Y) q i =
      A*scaledResid A c τ Y q i := by
  have ht : General.torque (resonantParams n A μ c d K τ b) (q i) =
      A*(c*τ*driveSign (q i)) := by
    cases hq : q i <;> simp [hq,General.torque,resonantParams,driveSign] <;> ring
  rw [General.residual,scaledResid,ht]
  simp only [resonantParams,scaleState,one_mul]
  field_simp <;> ring

opaque beamUnderScale {n : ℕ} (A μ c d K τ b : ℝ) (Y : State n) (q : Modes n)
    (hA : A ≠ 0) (hμ : μ ≠ 0) :
    General.baseAcceleration (resonantParams n A μ c d K τ b) (scaleState A μ Y) q =
      A*μ*scaledBeam A μ c d K τ Y q := by
  let p := resonantParams n A μ c d K τ b
  let Z := scaleState A μ Y
  let D := General.denominator p Z
  have hD : scaledDenom A μ Y=μ*D := (denominatorUnderScale A μ c d K τ b Y hμ).symm
  have hg₁ (i : Fin n) :
      Real.cos (Z.2.1 i)*General.residual p Z q i/p.pendulumLength =
        A*(Real.cos (A*Y.2.1 i)*scaledResid A c τ Y q i) := by
    rw [show General.residual p Z q i = _ from residualUnderScale A μ c d K τ b Y q i hA]
    change Real.cos (A*Y.2.1 i)*(A*scaledResid A c τ Y q i)/1 = _
    ring
  have hg₂ (i : Fin n) :
      p.mass*p.pendulumLength*(Z.2.2 i)^2*Real.sin (Z.2.1 i) =
        A^2*((Y.2.2 i)^2*Real.sin (A*Y.2.1 i)) := by
    simp only [p,Z,resonantParams,scaleState,one_mul]
    ring
  have hX : -p.beamDamping*Z.1.2-p.stiffness*Z.1.1 =
      A*(-d*Y.1.2-K*Y.1.1) := by
    simp only [p,Z,resonantParams,scaleState]
    field_simp
  change General.baseAcceleration p Z q=A*μ*scaledBeam A μ c d K τ Y q
  unfold General.baseAcceleration scaledBeam
  rw [hD,hX]
  simp_rw [hg₁,hg₂,← Finset.mul_sum]
  change (A*(-d*Y.1.2-K*Y.1.1) -
    A*∑ i, Real.cos (A*Y.2.1 i)*scaledResid A c τ Y q i +
    A^2*∑ i, (Y.2.2 i)^2*Real.sin (A*Y.2.1 i))/D = _
  by_cases h : D=0
  · simp [h]
  · field_simp [h,hμ] <;> ring

opaque fieldUnderScale {n : ℕ} (A μ c d K τ b : ℝ) (Y : State n) (q : Modes n)
    (hA : A ≠ 0) (hμ : μ ≠ 0) :
    General.field (resonantParams n A μ c d K τ b) (scaleState A μ Y) q =
      scaleState A μ (scaledField A μ c d K τ Y q) := by
  refine Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl ?_)
  · exact beamUnderScale A μ c d K τ b Y q hA hμ
  · funext i
    change (General.residual (resonantParams n A μ c d K τ b) (scaleState A μ Y) q i -
      1*1*General.baseAcceleration (resonantParams n A μ c d K τ b) (scaleState A μ Y) q *
        Real.cos (A*Y.2.1 i))/(1*1^2) =
      A*(scaledResid A c τ Y q i-μ*scaledBeam A μ c d K τ Y q*Real.cos (A*Y.2.1 i))
    rw [residualUnderScale A μ c d K τ b Y q i hA,beamUnderScale A μ c d K τ b Y q hA hμ]
    ring

end
end Metronome.Certified
end

/- HalfShift -/
section
namespace Metronome.Certified.HalfStep
open scoped BigOperators
noncomputable section

def signedShift (k : Fin 7) : State 7 →L[ℝ] State 7 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Y => (-Y.1, (fun i => -Y.2.1 (i+k), fun i => -Y.2.2 (i+k)))
      map_add' := by intros; ext <;> simp [add_comm]
      map_smul' := by intros; ext <;> simp }

opaque signedShift_apply (k : Fin 7) (Y : State 7) :
    signedShift k Y = (-Y.1, (fun i => -Y.2.1 (i+k), fun i => -Y.2.2 (i+k))) := rfl

opaque signedShift_left (Y : State 7) : signedShift 3 (signedShift 4 Y) = Y := by
  ext <;> simp [signedShift_apply,add_assoc,show (3:Fin 7)+4=0 by decide]

opaque signedShift_right (Y : State 7) : signedShift 4 (signedShift 3 Y) = Y := by
  ext <;> simp [signedShift_apply,add_assoc,show (4:Fin 7)+3=0 by decide]

opaque signedShift_scale (A μ : ℝ) (Y : State 7) (k : Fin 7) :
    signedShift k (scaleState A μ Y) = scaleState A μ (signedShift k Y) := by
  ext <;> simp [signedShift_apply,scaleState]

opaque signedShift_square (Y : State 7) :
    signedShift 4 (signedShift 4 Y) =
      (Y.1, (fun i => Y.2.1 (i+1), fun i => Y.2.2 (i+1))) := by
  simp [signedShift_apply,add_assoc,show (4:Fin 7)+4=1 by decide]

opaque signedShift_fourteen (Y : State 7) : (signedShift 4)^[14] Y = Y := by
  have he (i : Fin 7) : i+4+4+4+4+4+4+4+4+4+4+4+4+4+4=i := by fin_cases i <;> decide
  simp only [Function.iterate_succ_apply',Function.iterate_zero_apply]
  ext <;> simp [signedShift_apply,he]

def flipMode : Mode → Mode
  | .pushPositive => .pushNegative
  | .pushNegative => .pushPositive
  | .waitPositive => .waitNegative
  | .waitNegative => .waitPositive

def shiftModes (k : Fin 7) (q : Modes 7) : Modes 7 :=
  fun i => flipMode (q (i+k))

opaque flip_twice (q : Mode) : flipMode (flipMode q) = q := by cases q <;> rfl

opaque shiftModes_fourteen (q : Modes 7) : (shiftModes 4)^[14] q = q := by
  funext i
  have he : i+4+4+4+4+4+4+4+4+4+4+4+4+4+4=i := by fin_cases i <;> decide
  simp only [Function.iterate_succ_apply',Function.iterate_zero_apply,shiftModes,flip_twice,he]

opaque flipped_admissible (p : Parameters) (a : ℝ) (q : Mode) :
    General.ModeAdmissible p (-a) (flipMode q) ↔ General.ModeAdmissible p a q := by
  have hn : -a ≤ p.escapementAngle ↔ -p.escapementAngle ≤ a := by constructor <;> intro h <;> linarith
  cases q <;> simp [flipMode,General.ModeAdmissible,hn] <;> tauto

opaque flipped_right (p : Parameters) (a v : ℝ) (q : Mode) :
    General.RightModeAdmissible p (-a) (-v) (flipMode q) ↔ General.RightModeAdmissible p a v q := by
  have hn : -a < p.escapementAngle ↔ -p.escapementAngle < a := by constructor <;> intro h <;> linarith
  cases q <;> simp [flipMode,General.RightModeAdmissible,neg_eq_iff_eq_neg,hn] <;> tauto

opaque flipped_reset (p : Parameters) (a v : ℝ) (q w : Mode) :
    General.Reset p (-a) (-v) (flipMode q) (flipMode w) ↔ General.Reset p a v q w := by
  cases q <;> cases w <;> simp [flipMode,General.Reset,neg_eq_iff_eq_neg]

opaque signedShift_admissible {p : Parameters} {Y : State 7} {q : Modes 7} (k : Fin 7)
    (h : General.Admissible p Y q) : General.Admissible p (signedShift k Y) (shiftModes k q) :=
  fun i => (flipped_admissible p _ _).2 (h (i+k))

opaque signedShift_rightAdmissible {p : Parameters} {Y : State 7} {q : Modes 7} (k : Fin 7)
    (h : General.RightAdmissible p Y q) :
    General.RightAdmissible p (signedShift k Y) (shiftModes k q) :=
  fun i => (flipped_right p _ _ _).2 (h (i+k))

opaque signedShift_reset {p : Parameters} {Y : State 7} {q w : Modes 7} (k : Fin 7)
    (h : ∀ i, General.Reset p (Y.2.1 i) (Y.2.2 i) (q i) (w i)) :
    ∀ i, General.Reset p ((signedShift k Y).2.1 i) ((signedShift k Y).2.2 i)
      (shiftModes k q i) (shiftModes k w i) :=
  fun i => (flipped_reset p _ _ _ _).2 (h (i+k))

private opaque sum_shift (k : Fin 7) (f : Fin 7 → ℝ) :
    (∑ i, f (i+k))=∑ i, f i := Equiv.sum_comp (Equiv.addRight k) f

private opaque torque_flip (p : Parameters) (q : Mode) :
    General.torque p (flipMode q) = -General.torque p q := by
  cases q <;> simp [General.torque,flipMode]

opaque signedShift_resid (p : Parameters) (Y : State 7) (q : Modes 7) (k i : Fin 7) :
    General.residual p (signedShift k Y) (shiftModes k q) i =
      -General.residual p Y q (i+k) := by
  simp [General.residual,signedShift_apply,shiftModes,torque_flip]
  ring

opaque signedShift_beam (p : Parameters) (Y : State 7) (q : Modes 7) (k : Fin 7) :
    General.baseAcceleration p (signedShift k Y) (shiftModes k q) =
      -General.baseAcceleration p Y q := by
  let D := fun i => Real.sin (Y.2.1 i)^2
  let F := fun i => Real.cos (Y.2.1 i)*General.residual p Y q i/p.pendulumLength
  let G := fun i => p.mass*p.pendulumLength*(Y.2.2 i)^2*Real.sin (Y.2.1 i)
  have hd : General.denominator p (signedShift k Y)=General.denominator p Y := by
    simp only [General.denominator,signedShift_apply,Real.sin_neg,neg_sq]
    rw [show (∑ i, Real.sin (Y.2.1 (i+k))^2) = ∑ i, D i from sum_shift k D]
  unfold General.baseAcceleration
  rw [hd]
  simp only [signedShift_resid]
  simp only [signedShift_apply,Prod.fst_neg,Prod.snd_neg,
    Real.cos_neg,Real.sin_neg,neg_sq,mul_neg,neg_div,Finset.sum_neg_distrib]
  rw [show (∑ i, Real.cos (Y.2.1 (i+k))*General.residual p Y q (i+k)/p.pendulumLength) =
    ∑ i, F i from sum_shift k F]
  rw [show (∑ i, p.mass*p.pendulumLength*(Y.2.2 (i+k))^2*Real.sin (Y.2.1 (i+k))) =
    ∑ i, G i from sum_shift k G]
  dsimp only [F,G]
  ring

/-- Equivariance for the exact trigonometric equations, valid at every
mechanical state (not just on a harmonic orbit). -/
opaque signedShift_field (p : Parameters) (Y : State 7) (q : Modes 7) (k : Fin 7) :
    General.field p (signedShift k Y) (shiftModes k q) = signedShift k (General.field p Y q) := by
  refine Prod.ext (Prod.ext rfl (signedShift_beam p Y q k)) (Prod.ext rfl ?_)
  funext i
  simp only [General.field,signedShift_beam,signedShift_resid]
  simp [signedShift_apply]
  ring

end
end Metronome.Certified.HalfStep
end

/- ReturnPower -/
section
/-! A finite-power, rather than a floating-point spectral-radius, criterion.
This file works in the ambient mechanical space. The two-flight map is
extended to an open set by using the positive-push branch for the first
flight even when the initial angle is not exactly on the section. -/
namespace Metronome.Certified
namespace ReturnPower
open Filter Metric Set
open scoped Topology ContDiff NNReal
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

opaque kernel_of_power_lt_one {B : E →L[ℝ] E} {k : ℕ} (hk : ‖B^k‖ < 1)
    {v : E} (hv : B v = v) : v = 0 := by
  have hp (j : ℕ) : (B^j) v = v := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, mul_apply_eq_comp, hv, ih]
  have hle := (B^k).le_opNorm v
  rw [hp] at hle
  by_contra h
  exact (not_lt_of_ge hle) (by simpa using mul_lt_mul_of_pos_right hk (norm_pos_iff.mpr h))

def dState (P : ℝ × E → E) (u : ℝ × E) : E →L[ℝ] E :=
  (fderiv ℝ P u).comp (ContinuousLinearMap.inr ℝ ℝ E)

def atScale (P : ℝ × E → E) (a : ℝ) (x : E) := P (a,x)

opaque strictDerivative {P : ℝ × E → E} {a : ℝ} {x : E}
    (h : ContDiffAt ℝ 1 P (a,x)) :
    HasStrictFDerivAt (atScale P a) (dState P (a,x)) x := by
  have hi : HasStrictFDerivAt (fun y : E => (a,y)) (ContinuousLinearMap.inr ℝ ℝ E) x :=
    (hasStrictFDerivAt_const a x).prodMk (hasStrictFDerivAt_id x)
  exact (h.hasStrictFDerivAt one_ne_zero).comp x hi

opaque state_power_continuous {P : ℝ × E → E} {u : ℝ × E}
    (h : ContDiffAt ℝ 1 P u) (k : ℕ) :
    ContinuousAt (fun z => ‖dState P z ^ k‖) u := by
  have hD := h.continuousAt_fderiv one_ne_zero
  unfold dState
  fun_prop

opaque block_contracts {P : ℝ × E → E} {a : ℝ} {x : E} {k : ℕ}
    (h : ContDiffAt ℝ 1 P (a,x)) (hp : P (a,x) = x)
    (hk : ‖dState P (a,x)^k‖ < 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∃ r : ℝ, 0 < r ∧
      ∀ y ∈ closedBall x r, ∀ z ∈ closedBall x r,
        ‖(atScale P a)^[k] y - (atScale P a)^[k] z‖ ≤ ρ * ‖y-z‖ := by
  have hh := (strictDerivative h).iterate hp k
  have hk' : ‖dState P (a,x)^k‖₊ < 1 := hk
  obtain ⟨ρ,hρ,hρ1⟩ := exists_between hk'
  obtain ⟨s,hs,hL⟩ := hh.exists_lipschitzOnWith_of_nnnorm_lt ρ hρ
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  refine ⟨ρ,NNReal.coe_pos.mpr (lt_of_le_of_lt zero_le hρ),hρ1,r,hr,?_⟩
  intro y hy z hz
  simpa only [dist_eq_norm] using hL.dist_le_mul y (hr' hy) z (hr' hz)

omit [NormedSpace ℝ E] in
opaque block_orbit_bound {f : E → E} {x : E} {r ρ : ℝ} {k : ℕ}
    (hp : f x = x) (hr : 0 < r) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hL : ∀ y ∈ closedBall x r, ∀ z ∈ closedBall x r,
      ‖f^[k] y - f^[k] z‖ ≤ ρ * ‖y-z‖)
    {y : E} (hy : y ∈ closedBall x r) (m : ℕ) :
    f^[k*m] y ∈ closedBall x r ∧ ‖f^[k*m] y - x‖ ≤ ρ^m * ‖y-x‖ := by
  have hpx : f^[k] x = x := Function.IsFixedPt.iterate hp k
  induction m with
  | zero => simpa
  | succ m ih =>
    rw [Nat.mul_succ, add_comm, Function.iterate_add_apply]
    have h := hL _ ih.1 x (mem_closedBall_self hr.le)
    rw [hpx] at h
    have hle : ‖f^[k*m] y-x‖ ≤ r := by simpa only [mem_closedBall,dist_eq_norm] using ih.1
    refine ⟨?_,?_⟩
    · rw [mem_closedBall,dist_eq_norm]
      exact h.trans ((mul_le_of_le_one_left (norm_nonneg _) hρ1.le).trans hle)
    · rw [pow_succ',mul_assoc]
      exact h.trans (mul_le_mul_of_nonneg_left ih.2 hρ.le)

variable [FiniteDimensional ℝ E]

opaque residual_invertible {P : ℝ × E → E} {u : ℝ × E} {k : ℕ}
    (h : ContDiffAt ℝ 1 P u)
    (hk : ‖dState P u ^ k‖ < 1) :
    (dState (fun z => P z-z.2) u).IsInvertible := by
  let L := dState (fun z => P z-z.2) u
  have hEq (v : E) : L v = dState P u v - v := by
    have hp := (h.differentiableAt one_ne_zero).hasFDerivAt
    unfold L dState
    rw [(hp.fun_sub hasFDerivAt_snd).fderiv]
    rfl
  have hI : Function.Injective L := by
    intro x y hxy
    have hL : L (x-y)=0 := by rw [map_sub,hxy,sub_self]
    rw [hEq] at hL
    exact sub_eq_zero.mp (kernel_of_power_lt_one hk (sub_eq_zero.mp hL))
  have hS : Function.Surjective L := LinearMap.injective_iff_surjective.mp
    (show Function.Injective L.toLinearMap from hI)
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨hI,hS⟩).toContinuousLinearEquiv,rfl⟩

/-- A joint C¹ continuation from the affine reference at scale zero.
For any prescribed open set of legal section starts, choose small A>0 and
a point on the continued branch in it. Block iterates contract in the
original norm. No hypothesis requiring a small one-step norm is made. -/
opaque stable_positive_scale {P : ℝ × E → E} {x : E} {k : ℕ}
    (h : ContDiffAt ℝ 1 P (0,x)) (hp : P (0,x) = x)
    (hk : ‖dState P (0,x)^k‖ < 1) :
    ∃ p : ℝ → E, p 0 = x ∧ ContDiffAt ℝ 1 p 0 ∧
      (∀ᶠ a in 𝓝[>] (0 : ℝ), 0<a ∧ P (a,p a) = p a ∧
        ‖dState P (a,p a)^k‖ < 1 ∧
        ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∃ r : ℝ, 0 < r ∧
          ∀ y ∈ closedBall (p a) r, ∀ m : ℕ,
            (atScale P a)^[k*m] y ∈ closedBall (p a) r ∧
            ‖(atScale P a)^[k*m] y - p a‖ ≤ ρ^m * ‖y-p a‖) := by
  let F : ℝ × E → E := fun z => P z-z.2
  have hf : ContDiffAt ℝ 1 F (0,x) := h.sub contDiffAt_snd
  have hi := residual_invertible h hk
  have hn : (1:ℕ∞ω) ≠ 0 := one_ne_zero
  let p := hf.implicitFunction hn hi
  have h0 : p 0=x := hf.implicitFunction_apply_self hn hi
  have hs : ContDiffAt ℝ 1 p 0 := hf.contDiffAt_implicitFunction hn hi
  have hu : Tendsto (fun a => (a,p a)) (𝓝 (0:ℝ)) (𝓝 (0,x)) := by
    rw [← h0]
    exact continuousAt_id.prodMk hs.continuousAt
  have he : ∀ᶠ a in 𝓝 (0:ℝ), P (a,p a) = p a := by
    have hf0 : F (0,x)=0 := sub_eq_zero.mpr hp
    exact (hf.eventually_apply_implicitFunction hn hi).mono (fun a ha =>
      sub_eq_zero.mp (ha.trans hf0))
  have hlt := hu.eventually ((state_power_continuous h k).eventually_lt continuousAt_const hk)
  have hc := hu.eventually (h.eventually (by simp))
  refine ⟨p,h0,hs,?_⟩
  filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds,
    hlt.filter_mono nhdsWithin_le_nhds,hc.filter_mono nhdsWithin_le_nhds]
    with a ha ha' hk' hc'
  obtain ⟨ρ,hρ,hρ1,r,hr,hL⟩ := block_contracts hc' ha' hk'
  exact ⟨ha,ha',hk',ρ,hρ,hρ1,r,hr,fun y hy m =>
    block_orbit_bound (f:=atScale P a) ha' hr hρ hρ1 hL hy m⟩

end
end ReturnPower
end Metronome.Certified
end

/- MovingHitPower -/
section
namespace Metronome.Certified.ReturnPower
open Filter
open scoped Topology ContDiff
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Project a fixed-time perturbation onto the moving guard along
the incoming field. This formula is applied at each of two impacts. -/
def hitProjection (e : E →L[ℝ] ℝ) (f : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E -
    (ContinuousLinearMap.toSpanSingleton ℝ f).comp ((e f)⁻¹ • e)

opaque hitProjection_apply (e : E →L[ℝ] ℝ) (f v : E) :
    hitProjection e f v = v - ((e f)⁻¹ * e v) • f := by
  simp [hitProjection,smul_smul]

abbrev LocalFlight (E : Type*) := (ℝ × E) × ℝ → E

def impact (ψ : LocalFlight E) (hit : ℝ × E → ℝ) (u : ℝ × E) : E :=
  ψ (u,hit u)

/-- Only derivatives of the genuine fixed-mode flow appear here. -/
structure Transverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : LocalFlight E) (e : E →L[ℝ] ℝ) (x : E) (t : ℝ)
    (F : E →L[ℝ] E) (f : E) : Prop where
  joint : ContDiffAt ℝ 1 ψ ((0,x),t)
  state : HasFDerivAt (fun y => ψ ((0,y),t)) F x
  time : HasDerivAt (fun s => ψ ((0,x),s)) f t
  cross : e f ≠ 0

variable [CompleteSpace E]
variable {ψ : LocalFlight E} {e : E →L[ℝ] ℝ} {x : E} {t : ℝ}
  {F : E →L[ℝ] E} {f : E}

opaque Transverse.hit_chart (h : Transverse ψ e x t F f) :
    ∃ hit : ℝ × E → ℝ, hit (0,x) = t ∧ ContDiffAt ℝ 1 hit (0,x) ∧
      (∀ᶠ u in 𝓝 ((0:ℝ),x), e (impact ψ hit u) = e (ψ ((0,x),t))) ∧
      (∀ᶠ p in 𝓝 (((0:ℝ),x),t), e (ψ p) = e (ψ ((0,x),t)) ↔ hit p.1 = p.2) ∧
      ContDiffAt ℝ 1 (impact ψ hit) (0,x) ∧
      dState (impact ψ hit) (0,x) = (hitProjection e f).comp F := by
  let X := ((0:ℝ),x)
  let U := (X,t)
  let g := fun u => e (ψ u)
  let D := fderiv ℝ ψ U
  let v := e f
  let J := ContinuousLinearMap.inr ℝ ℝ E
  let L := ContinuousLinearMap.inl ℝ (ℝ × E) ℝ
  let R := ContinuousLinearMap.inr ℝ (ℝ × E) ℝ
  have hψ : HasFDerivAt ψ D U := (h.joint.differentiableAt one_ne_zero).hasFDerivAt
  have hc : ContDiffAt ℝ 1 g U := e.contDiff.contDiffAt.comp U h.joint
  have hg : HasFDerivAt g (e.comp D) U := e.hasFDerivAt.comp U hψ
  have hJ : HasFDerivAt (fun y : E => ((0:ℝ),y)) J x :=
    (hasFDerivAt_const (0:ℝ) x).prodMk (hasFDerivAt_id x)
  have hL : HasFDerivAt (fun y : E => (((0:ℝ),y),t)) (L.comp J) x :=
    hJ.prodMk (hasFDerivAt_const t x)
  have hR : HasFDerivAt (fun s : ℝ => (X,s)) R t :=
    (hasFDerivAt_const X t).prodMk (hasFDerivAt_id t)
  have hF : D.comp (L.comp J) = F := (hψ.comp x hL).unique h.state
  have hf : D.comp R = ContinuousLinearMap.toSpanSingleton ℝ f :=
    (hψ.comp t hR).unique h.time.hasFDerivAt
  let P := (fderiv ℝ g U).comp R
  let Pinv := ContinuousLinearMap.toSpanSingleton ℝ v⁻¹
  have hp : P = ContinuousLinearMap.toSpanSingleton ℝ v := by
    unfold P
    rw [hg.fderiv]
    apply ContinuousLinearMap.ext
    intro z
    change e ((D.comp R) z) = z • v
    rw [hf]
    simp [v]
  have hv : v ≠ 0 := h.cross
  have h₁ : P.comp Pinv = ContinuousLinearMap.id ℝ ℝ := by
    ext
    simp [hp,Pinv,smul_eq_mul,hv]
  have h₂ : Pinv.comp P = ContinuousLinearMap.id ℝ ℝ := by
    ext
    simp [hp,Pinv,smul_eq_mul,hv]
  have hi : P.IsInvertible := ContinuousLinearMap.IsInvertible.of_inverse h₁ h₂
  have hInv : P.inverse = Pinv := ContinuousLinearMap.inverse_eq h₁ h₂
  have hn : (1:ℕ∞ω) ≠ 0 := one_ne_zero
  let hit := hc.implicitFunction hn hi
  have h0 : hit X = t := hc.implicitFunction_apply_self hn hi
  have hcd : ContDiffAt ℝ 1 hit X := hc.contDiffAt_implicitFunction hn hi
  have hh : HasFDerivAt hit ((-P.inverse).comp ((fderiv ℝ g U).comp L)) X :=
    (hc.hasStrictFDerivAt_implicitFunction hn hi).hasFDerivAt
  rw [hInv,hg.fderiv] at hh
  let V := (-Pinv).comp ((e.comp D).comp L)
  let ψhit := fun z => (z,hit z)
  have hψ₀ : ψhit X = U := Prod.ext rfl h0
  have hψ' : ContDiffAt ℝ 1 ψ (ψhit X) := hψ₀.symm ▸ (show ContDiffAt ℝ 1 ψ U from h.joint)
  have hI : ContDiffAt ℝ 1 (impact ψ hit) X :=
    hψ'.comp X (contDiffAt_id.prodMk hcd)
  refine ⟨hit,h0,hcd,hc.eventually_apply_implicitFunction hn hi,
    hc.eventually_apply_eq_iff_implicitFunction hn hi,hI,?_⟩
  have hD : HasFDerivAt ψ D (ψhit X) := hψ₀.symm ▸ hψ
  have hH : HasFDerivAt (impact ψ hit)
      (D.comp ((ContinuousLinearMap.id ℝ (ℝ×E)).prod V)) X :=
    hD.comp X ((hasFDerivAt_id X).prodMk hh)
  change (fderiv ℝ (impact ψ hit) X).comp J = _
  rw [hH.fderiv]
  apply ContinuousLinearMap.ext
  intro w
  have he : (J w, V (J w)) = (L.comp J) w + R (V (J w)) := by
    simp [L,R]
  change D (J w, V (J w)) = hitProjection e f (F w)
  rw [he,map_add]
  change (D.comp (L.comp J)) w + (D.comp R) (V (J w)) = _
  have hz : V (J w) = - (v⁻¹ * e (F w)) := by
    change - Pinv (e ((D.comp (L.comp J)) w)) = _
    rw [hF]
    simp [Pinv,mul_comm]
  rw [hF,hf,hz,hitProjection_apply]
  simp [v,sub_eq_add_neg]

end
end Metronome.Certified.ReturnPower
end

/- TwoFlightReturn -/
section
namespace Metronome.Certified.ReturnPower
open Filter Metric
open scoped Topology ContDiff
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def twoFlight (S : E →L[ℝ] E) (ψ χ : LocalFlight E)
    (p w : ℝ × E → ℝ) (u : ℝ × E) : E :=
  S (impact χ w (u.1,impact ψ p u))

def twoFlightMatrix (S : E →L[ℝ] E) (e j : E →L[ℝ] ℝ)
    (F G : E →L[ℝ] E) (f g : E) : E →L[ℝ] E :=
  S.comp (((hitProjection j g).comp G).comp ((hitProjection e f).comp F))

structure HitChart (ψ : LocalFlight E) (e : E →L[ℝ] ℝ)
    (x : E) (t : ℝ) (F : E →L[ℝ] E) (f : E) (p : ℝ × E → ℝ) : Prop where
  center : p (0,x) = t
  smooth : ContDiffAt ℝ 1 p (0,x)
  equation : ∀ᶠ u in 𝓝 ((0:ℝ),x), e (impact ψ p u) = e (ψ ((0,x),t))
  unique : ∀ᶠ z in 𝓝 (((0:ℝ),x),t), e (ψ z) = e (ψ ((0,x),t)) ↔ p z.1 = z.2
  endpoint : ContDiffAt ℝ 1 (impact ψ p) (0,x)
  jacobian : dState (impact ψ p) (0,x) = (hitProjection e f).comp F

variable {ψ χ : LocalFlight E} {e j : E →L[ℝ] ℝ}
  {x y : E} {t u : ℝ} {F G : E →L[ℝ] E} {f g : E}

opaque Transverse.exists_chart [CompleteSpace E] (h : Transverse ψ e x t F f) :
    ∃ p : ℝ × E → ℝ, HitChart ψ e x t F f p := by
  obtain ⟨p,h0,hs,he,hu,hp,hj⟩ := h.hit_chart
  exact ⟨p,h0,hs,he,hu,hp,hj⟩

opaque HitChart.compose {p w : ℝ × E → ℝ} (hp : HitChart ψ e x t F f p)
    (hw : HitChart χ j y u G g w) (S : E →L[ℝ] E)
    (hy : ψ ((0,x),t)=y) (hclose : S (χ ((0,y),u))=x) :
    twoFlight S ψ χ p w (0,x) = x ∧
    ContDiffAt ℝ 1 (twoFlight S ψ χ p w) (0,x) ∧
    dState (twoFlight S ψ χ p w) (0,x) = twoFlightMatrix S e j F G f g := by
  have hx : impact ψ p (0,x) = y := by rw [impact,hp.center,hy]
  have he : ((0:ℝ),impact ψ p (0,x)) = (0,y) := by rw [hx]
  have hw' : ContDiffAt ℝ 1 (impact χ w) (0,impact ψ p (0,x)) := by
    rw [he]; exact hw.endpoint
  have hi : ContDiffAt ℝ 1 (fun z : ℝ × E => (z.1,impact ψ p z)) (0,x) :=
    contDiffAt_fst.prodMk hp.endpoint
  have hs : ContDiffAt ℝ 1 (twoFlight S ψ χ p w) (0,x) :=
    S.contDiff.contDiffAt.comp _ (hw'.comp (f:=fun z : ℝ × E => (z.1,impact ψ p z)) (0,x) hi)
  refine ⟨?_,hs,?_⟩
  · change S (impact χ w (0,impact ψ p (0,x)))=x
    rw [hx,impact,hw.center,hclose]
  · have hhp := (strictDerivative hp.endpoint).hasFDerivAt
    have hhw := (strictDerivative hw').hasFDerivAt
    rw [hp.jacobian] at hhp
    rw [he,hw.jacobian] at hhw
    have hwx : HasFDerivAt (atScale (impact χ w) 0) ((hitProjection j g).comp G)
        (atScale (impact ψ p) 0 x) := by
      rw [atScale]
      exact hhw
    have hd : HasFDerivAt (atScale (twoFlight S ψ χ p w) 0)
        (twoFlightMatrix S e j F G f g) x :=
      S.hasFDerivAt.comp x (hwx.comp x hhp)
    exact (strictDerivative hs).hasFDerivAt.unique hd

variable [FiniteDimensional ℝ E]

/-- The two guard times are locally determined by the actual flows and
the specified section levels. A strict ambient power estimate yields one
local branch of *one-step* relative fixed points at all small positive
scales, plus geometric convergence of its k-step blocks. -/
opaque exists_stable_two_flight (S : E →L[ℝ] E) (k : ℕ)
    (h₁ : Transverse ψ e x t F f) (h₂ : Transverse χ j y u G g)
    (hy : ψ ((0,x),t)=y) (hclose : S (χ ((0,y),u))=x)
    (hpow : ‖twoFlightMatrix S e j F G f g ^ k‖ < 1) :
    ∃ p w : ℝ × E → ℝ, HitChart ψ e x t F f p ∧ HitChart χ j y u G g w ∧
    ∃ z : ℝ → E, z 0 = x ∧ ContDiffAt ℝ 1 z 0 ∧
      (∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a ∧ twoFlight S ψ χ p w (a,z a) = z a ∧
        ‖dState (twoFlight S ψ χ p w) (a,z a)^k‖ < 1 ∧
        ∃ ρ : ℝ, 0<ρ ∧ ρ<1 ∧ ∃ r : ℝ, 0<r ∧
          ∀ v ∈ closedBall (z a) r, ∀ m : ℕ,
            (atScale (twoFlight S ψ χ p w) a)^[k*m] v ∈ closedBall (z a) r ∧
            ‖(atScale (twoFlight S ψ χ p w) a)^[k*m] v-z a‖ ≤ ρ^m * ‖v-z a‖) := by
  obtain ⟨p,hp⟩ := h₁.exists_chart
  obtain ⟨w,hw⟩ := h₂.exists_chart
  obtain ⟨hfix,hsm,hjac⟩ := hp.compose hw S hy hclose
  rw [← hjac] at hpow
  exact ⟨p,w,hp,hw,stable_positive_scale hsm hfix hpow⟩

end
end Metronome.Certified.ReturnPower
end

/- PathC1 -/
section
namespace Metronome.Certified
open Set Filter
open scoped Topology ContDiff
noncomputable section

abbrev Frame := Set.Icc (0:ℝ) 1
abbrev Curve (E : Type) [TopologicalSpace E] := C(Frame,E)

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A continuously varying family of linear maps acts boundedly on continuous curves. -/
def curveL (A : Curve (E →L[ℝ] F)) : Curve E →L[ℝ] Curve F :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨fun t => A t (u t),A.continuous.clm_apply u.continuous⟩
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
    ‖A‖ (by
      intro u
      apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg A) (norm_nonneg u))).mpr
      intro t
      exact (A t).le_opNorm (u t) |>.trans (mul_le_mul (A.norm_coe_le_norm t)
        (u.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg _)))

opaque curveL_apply (A : Curve (E →L[ℝ] F)) (u : Curve E) (t : Frame) :
    curveL A u t=A t (u t) := rfl

def curveLinear : Curve (E →L[ℝ] F) →L[ℝ] Curve E →L[ℝ] Curve F :=
  LinearMap.mkContinuous
    { toFun := curveL (E := E) (F := F)
      map_add' := by intros; apply ContinuousLinearMap.ext; intro v; rfl
      map_smul' := by intros; apply ContinuousLinearMap.ext; intro v; rfl }
    1 (by
      intro A
      rw [one_mul]
      apply (curveL A).opNorm_le_bound (norm_nonneg A)
      intro u
      apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg A) (norm_nonneg u))).mpr
      intro t
      exact (A t).le_opNorm (u t) |>.trans (mul_le_mul (A.norm_coe_le_norm t)
        (u.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg _)))

opaque movingPoint_remainder {f : E→F} (hf : ContDiff ℝ 1 f) (x : E)
    {ε : ℝ} (he : 0<ε) :
    ∀ᶠ y : E×E in 𝓝 (x,x), ‖f y.1-f y.2-fderiv ℝ f y.2 (y.1-y.2)‖ ≤ ε*‖y.1-y.2‖ := by
  let D := fderiv ℝ f
  have hc : Continuous (fun y : E×E => ‖D x-D y.2‖) :=
    (continuous_const.sub ((hf.continuous_fderiv one_ne_zero).comp continuous_snd)).norm
  have hε : 0<ε/2 := half_pos he
  have hb : ∀ᶠ y : E×E in 𝓝 (x,x), ‖D x-D y.2‖ < ε/2 :=
    hc.continuousAt.eventually_lt continuousAt_const (by simpa using hε)
  have ha : ∀ᶠ y : E×E in 𝓝 (x,x), ‖f y.1-f y.2-D x (y.1-y.2)‖ ≤ ε/2*‖y.1-y.2‖ :=
    (hf.hasStrictFDerivAt (x := x) one_ne_zero).isLittleO.def hε
  filter_upwards [ha,hb] with y ha hb
  let u := y.1-y.2
  let v := f y.1-f y.2
  have hu := ((D x-D y.2).le_opNorm u).trans (mul_le_mul_of_nonneg_right hb.le (norm_nonneg u))
  change ‖v-D y.2 u‖ ≤ ε * ‖u‖
  rw [show v-D y.2 u=v-D x u + (D x-D y.2) u by rw [sub_apply]; abel]
  exact (norm_add_le _ _).trans ((add_le_add ha hu).trans (by rw [← add_mul,add_halves]))

/-- Differentiation on the entire normalized flight interval is justified
by compactness and the uniform strict derivative remainder, not by finite sampling. -/
opaque smooth_on_curves {f : E→F} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (fun g : Curve E => (⟨f,hf.continuous⟩:C(E,F)).comp g) := by
  let D : C(E,E→L[ℝ]F) := ⟨fderiv ℝ f,hf.continuous_fderiv one_ne_zero⟩
  refine contDiff_one_iff_hasFDerivAt.mpr ⟨fun g => curveLinear (D.comp g),
    curveLinear.continuous.comp (ContinuousMap.continuous_postcomp D),?_⟩
  intro g
  apply HasFDerivAt.of_isLittleO
  rw [Asymptotics.isLittleO_iff]
  intro ε he
  have hu : ∀ᶠ y in 𝓝 g, ∀ t ∈ (univ : Set Frame),
      ‖f (y t)-f (g t)-D (g t) (y t-g t)‖ ≤ ε * ‖y t-g t‖ := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro t _
    have heval : Continuous (fun z : Curve E × Frame => (z.1 z.2,g z.2)) :=
      continuous_eval.prodMk (g.continuous.comp continuous_snd)
    exact (heval.tendsto (g,t)).eventually (movingPoint_remainder hf (g t) he)
  filter_upwards [hu] with y hy
  apply (ContinuousMap.norm_le _ (mul_nonneg he.le (norm_nonneg (y-g)))).mpr
  intro t
  exact (hy t (mem_univ t)).trans (mul_le_mul_of_nonneg_left ((y-g).norm_coe_le_norm t) he.le)

end
end Metronome.Certified
end

/- IntegralPath -/
section
namespace Metronome.Certified
open Set Filter
open scoped Topology ContDiff
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def curveExtend (g : Curve E) (s : ℝ) : E :=
  g (Set.projIcc 0 1 zero_le_one s)

opaque curveExtend_continuous (g : Curve E) : Continuous (curveExtend g) :=
  g.continuous.comp continuous_projIcc

opaque curveExtend_val (g : Curve E) (s : Frame) : curveExtend g s=g s :=
  Set.IccExtend_val zero_le_one g s

/-- Extend by endpoint values to keep honest two-sided derivatives of
the primitive at the two ends of the normalized interval. -/
def primitivePath (g : Curve E) (s : ℝ) : E := ∫ u in (0:ℝ)..s, curveExtend g u

opaque primitivePath_deriv (g : Curve E) (s : ℝ) :
    HasDerivAt (primitivePath g) (curveExtend g s) s := by
  have h := curveExtend_continuous g
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 s)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

opaque primitivePath_zero (g : Curve E) : primitivePath g 0=0 := by
  simp [primitivePath]

def volterra : Curve E →L[ℝ] Curve E :=
  LinearMap.mkContinuous
    { toFun := fun g => ⟨fun t => primitivePath g t,
        (continuous_iff_continuousAt.mpr fun s => (primitivePath_deriv g s).continuousAt).comp
          continuous_subtype_val⟩
      map_add' := by
        intro u v
        apply ContinuousMap.ext; intro t
        exact intervalIntegral.integral_add
          ((curveExtend_continuous u).intervalIntegrable 0 t)
          ((curveExtend_continuous v).intervalIntegrable 0 t)
      map_smul' := by
        intro r u
        apply ContinuousMap.ext; intro t
        exact intervalIntegral.integral_smul r (curveExtend u) }
    1 (by
      intro g
      rw [one_mul]
      apply (ContinuousMap.norm_le _ (norm_nonneg g)).mpr
      intro t
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ))
        (b:=(t:ℝ)) (C:=‖g‖) (f:=curveExtend g) (fun u _ =>
          g.norm_coe_le_norm (Set.projIcc 0 1 zero_le_one u))
      rw [sub_zero,abs_of_nonneg t.property.1] at h
      exact h.trans (mul_le_of_le_one_right (norm_nonneg g) t.property.2))

opaque volterra_eval (g : Curve E) (t : Frame) : volterra g t=primitivePath g t := rfl

end
end Metronome.Certified
end

/- InteractionIFT -/
section
namespace Metronome.Certified
open Set Filter
open scoped Topology ContDiff
noncomputable section

variable {P E : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def frameLiftL : P × Curve E →L[ℝ] Curve (ℝ × P × E) :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨fun t => (0,u.1,u.2 t),
        continuous_const.prodMk (continuous_const.prodMk u.2.continuous)⟩
      map_add' := by
        intro u v
        apply ContinuousMap.ext; intro t
        exact Prod.ext (zero_add _).symm rfl
      map_smul' := by
        intro r u
        apply ContinuousMap.ext; intro t
        exact Prod.ext (show r • (0:ℝ)=0 from smul_zero r).symm rfl }
    1 (by
      intro u; rw [one_mul]
      apply (ContinuousMap.norm_le _ (norm_nonneg u)).mpr
      intro t
      change ‖((0:ℝ),u.1,u.2 t)‖ ≤ ‖u‖
      rw [Prod.norm_def,norm_zero,Prod.norm_def,Prod.norm_def,max_eq_right (by positivity)]
      exact max_le_max le_rfl (u.2.norm_coe_le_norm t))

def frameLift (u : P × Curve E) : Curve (ℝ × P × E) :=
  ⟨fun t => ((t:ℝ),u.1,u.2 t),
    continuous_subtype_val.prodMk (continuous_const.prodMk u.2.continuous)⟩

opaque frameLift_smooth : ContDiff ℝ 1 (frameLift (P:=P) (E:=E)) := by
  have e : frameLift (P:=P) (E:=E)=fun u => frameLift 0+frameLiftL u := by
    funext u
    apply ContinuousMap.ext; intro t
    change ((t:ℝ),u.1,u.2 t)=((t:ℝ),(0:P),(0:E))+((0:ℝ),u.1,u.2 t)
    simp
  rw [e]
  exact contDiff_const.add (frameLiftL (P:=P) (E:=E)).contDiff

variable [CompleteSpace E]

/-- The parameter p specifies the local field, initial data and duration.
In the interaction picture the vector field vanishes identically at
the reference parameter; this is crucial for the path-space IFT. -/
def interactionIntegrand {G : ℝ × P × E → E} (hG : ContDiff ℝ 1 G)
    (u : P × Curve E) : Curve E :=
  (⟨G,hG.continuous⟩:C(ℝ × P × E,E)).comp (frameLift u)

opaque interactionIntegrand_apply {G : ℝ × P × E → E} (hG : ContDiff ℝ 1 G)
    (p : P) (W : Curve E) (s : Frame) : interactionIntegrand hG (p,W) s=G (s,p,W s) := rfl

def interactionResidual {G : ℝ × P × E → E} (hG : ContDiff ℝ 1 G) (u : P × Curve E) :
    Curve E := u.2 - volterra (interactionIntegrand hG u)

opaque interactionResidual_smooth {G : ℝ × P × E → E} (hG : ContDiff ℝ 1 G) :
    ContDiff ℝ 1 (interactionResidual hG) :=
  contDiff_snd.sub ((volterra (E:=E)).contDiff.comp ((smooth_on_curves hG).comp frameLift_smooth))

opaque interactionResidual_zero_slice {G : ℝ × P × E → E} (hG : ContDiff ℝ 1 G) {p : P}
    (hz : ∀ (s : ℝ) (v : E),G (s,p,v)=0) (W : Curve E) :
    interactionResidual hG (p,W)=W := by
  have e : interactionIntegrand hG (p,W)=0 := by
    apply ContinuousMap.ext; intro t
    exact hz t (W t)
  simp [interactionResidual,e]

opaque interactionResidual_W_derivative {G : ℝ × P × E → E} (hG : ContDiff ℝ 1 G) {p : P}
    (hz : ∀ (s : ℝ) (v : E),G (s,p,v)=0) :
    (fderiv ℝ (interactionResidual hG) (p,0)).comp (ContinuousLinearMap.inr ℝ P (Curve E)) =
      ContinuousLinearMap.id ℝ (Curve E) := by
  let Q := fun W : Curve E => (p,W)
  have hQ : HasFDerivAt Q (ContinuousLinearMap.inr ℝ P (Curve E)) 0 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have hR := ((interactionResidual_smooth hG).differentiable one_ne_zero (Q 0)).hasFDerivAt
  have h := hR.comp 0 hQ
  have e : interactionResidual hG ∘ Q = id :=
    funext (fun W => interactionResidual_zero_slice hG hz W)
  rw [e] at h
  exact h.unique (hasFDerivAt_id _)

variable [CompleteSpace P]

opaque existsInteractionCurve {G : ℝ × P × E → E} (hG : ContDiff ℝ 1 G) (p : P)
    (hz : ∀ (s : ℝ) (v : E),G (s,p,v)=0) :
    ∃ W : P → Curve E, W p=0 ∧ ContDiffAt ℝ 1 W p ∧
      (∀ᶠ x in 𝓝 p, W x=volterra (interactionIntegrand hG (x,W x))) := by
  have hc : ContDiffAt ℝ 1 (interactionResidual hG) (p,0) :=
    (interactionResidual_smooth hG).contDiffAt
  have hi : ((fderiv ℝ (interactionResidual hG) (p,0)).comp
      (ContinuousLinearMap.inr ℝ P (Curve E))).IsInvertible := by
    rw [interactionResidual_W_derivative hG hz]
    exact ⟨ContinuousLinearEquiv.refl ℝ (Curve E),rfl⟩
  refine ⟨hc.implicitFunction one_ne_zero hi,hc.implicitFunction_apply_self one_ne_zero hi,
    hc.contDiffAt_implicitFunction one_ne_zero hi,?_⟩
  filter_upwards [hc.eventually_apply_implicitFunction one_ne_zero hi] with x h
  exact sub_eq_zero.mp (h.trans (interactionResidual_zero_slice hG hz 0))

end
end Metronome.Certified
end

/- CoupledAffineModel -/
section
namespace Metronome.Certified
open Filter
open scoped BigOperators Topology ContDiff
noncomputable section

def extendedScaledSine (A x : ℝ) : ℝ := x * Real.sinc (A*x)

opaque extendedScaledSine_zero (x : ℝ) : extendedScaledSine 0 x = x := by
  simp [extendedScaledSine]

opaque extendedScaledSine_of_ne_zero {A : ℝ} (hA : A ≠ 0) (x : ℝ) :
    extendedScaledSine A x = Real.sin (A*x)/A := by
  by_cases hx : x = 0
  · simp [hx,extendedScaledSine]
  · unfold extendedScaledSine
    rw [Real.sinc_of_ne_zero (mul_ne_zero hA hx)]
    field_simp

def affineResid {n : ℕ} (c τ : ℝ) (Y : State n) (q : Modes n) (i : Fin n) : ℝ :=
  c*τ*driveSign (q i)-c*Y.2.2 i-Y.2.1 i

def affineBeamNumerator {n : ℕ} (c d K τ : ℝ) (Y : State n) (q : Modes n) : ℝ :=
  -d*Y.1.2-K*Y.1.1-∑ i, affineResid c τ Y q i

def coupledAffineField {n : ℕ} (μ c d K τ : ℝ) (Y : State n) (q : Modes n) : State n :=
  let g := affineBeamNumerator c d K τ Y q/(1-μ*(n:ℝ))
  ((Y.1.2,g),(Y.2.2,fun i => affineResid c τ Y q i-μ*g))

def extendedScaledField {n : ℕ} (A μ c d K τ : ℝ) (Y : State n) (q : Modes n) : State n :=
  let f := fun i : Fin n => c*τ*driveSign (q i)-c*Y.2.2 i-extendedScaledSine A (Y.2.1 i)
  let g := (-d*Y.1.2-K*Y.1.1-(∑ i, Real.cos (A*Y.2.1 i)*f i)
    + A*∑ i, (Y.2.2 i)^2*Real.sin (A*Y.2.1 i)) / scaledDenom A μ Y
  ((Y.1.2,g),(Y.2.2,fun i => f i-μ*g*Real.cos (A*Y.2.1 i)))

opaque extendedScaledField_agrees {n : ℕ} (A μ c d K τ : ℝ)
    (Y : State n) (q : Modes n) (ha : A ≠ 0) :
    extendedScaledField A μ c d K τ Y q = scaledField A μ c d K τ Y q := by
  simp only [extendedScaledField,scaledField,scaledBeam,scaledResid,extendedScaledSine_of_ne_zero ha]

opaque extendedScaledField_limitValue {n : ℕ} (μ c d K τ : ℝ) (Y : State n) (q : Modes n) :
    extendedScaledField 0 μ c d K τ Y q = coupledAffineField μ c d K τ Y q := by
  simp [extendedScaledField,coupledAffineField,affineBeamNumerator,affineResid,scaledDenom,extendedScaledSine_zero]

def affineModeNumerator {n : ℕ} (c τ : ℝ) (q : Modes n) : ℝ :=
  -(∑ i, c*τ*driveSign (q i))

def affineModeOffset {n : ℕ} (μ c τ : ℝ) (q : Modes n) : State n :=
  let g := affineModeNumerator c τ q / (1-μ*(n:ℝ))
  ((0,g),(0,fun i => c*τ*driveSign (q i)-μ*g))

private def beamPosLin (n : ℕ) : State n →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.fst ℝ (ℝ×ℝ) ((Fin n→ℝ)×(Fin n→ℝ)))

private def beamVelLin (n : ℕ) : State n →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.fst ℝ (ℝ×ℝ) ((Fin n→ℝ)×(Fin n→ℝ)))

private def anglesLin (n : ℕ) : State n →L[ℝ] (Fin n→ℝ) :=
  (ContinuousLinearMap.fst ℝ (Fin n→ℝ) (Fin n→ℝ)).comp
    (ContinuousLinearMap.snd ℝ (ℝ×ℝ) ((Fin n→ℝ)×(Fin n→ℝ)))

private def velocitiesLin (n : ℕ) : State n →L[ℝ] (Fin n→ℝ) :=
  (ContinuousLinearMap.snd ℝ (Fin n→ℝ) (Fin n→ℝ)).comp
    (ContinuousLinearMap.snd ℝ (ℝ×ℝ) ((Fin n→ℝ)×(Fin n→ℝ)))

private def residueLin (n : ℕ) (c : ℝ) (i : Fin n) : State n →L[ℝ] ℝ :=
  -(c • ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n => ℝ) i).comp (velocitiesLin n))) -
    ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n => ℝ) i).comp (anglesLin n))

private def beamLin (n : ℕ) (μ c d K : ℝ) : State n →L[ℝ] ℝ :=
  (1-μ*(n:ℝ))⁻¹ • (-(d • beamVelLin n) - (K • beamPosLin n) - ∑ i, residueLin n c i)

def coupledAffineGenerator (n : ℕ) (μ c d K : ℝ) : State n →L[ℝ] State n :=
  (beamVelLin n |>.prod (beamLin n μ c d K)).prod
    ((velocitiesLin n).prod (ContinuousLinearMap.pi (fun i => residueLin n c i - μ • beamLin n μ c d K)))

private opaque residueLin_apply {n : ℕ} (c : ℝ) (i : Fin n) (Y : State n) :
    residueLin n c i Y = -(c*Y.2.2 i)-Y.2.1 i := by
  simp [residueLin,anglesLin,velocitiesLin]

private opaque beamLin_apply {n : ℕ} (μ c d K : ℝ) (Y : State n) :
    beamLin n μ c d K Y =
      (-d*Y.1.2-K*Y.1.1-∑ i, residueLin n c i Y)/(1-μ*(n:ℝ)) := by
  simp [beamLin,beamPosLin,beamVelLin,div_eq_mul_inv,mul_comm,neg_mul]

opaque coupledAffineDecomposition {n : ℕ} (μ c d K τ : ℝ) (Y : State n) (q : Modes n) :
    coupledAffineField μ c d K τ Y q =
      coupledAffineGenerator n μ c d K Y + affineModeOffset μ c τ q := by
  have hr (i : Fin n) : affineResid c τ Y q i = residueLin n c i Y + c*τ*driveSign (q i) := by
    rw [residueLin_apply,affineResid]
    ring
  have hg : affineBeamNumerator c d K τ Y q / (1-μ*(n:ℝ)) =
      beamLin n μ c d K Y + affineModeNumerator c τ q / (1-μ*(n:ℝ)) := by
    unfold affineBeamNumerator affineModeNumerator
    simp_rw [hr]
    rw [Finset.sum_add_distrib,beamLin_apply]
    ring
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · simp [coupledAffineField,coupledAffineGenerator,beamVelLin,affineModeOffset]
  · exact hg
  · simp [coupledAffineField,coupledAffineGenerator,velocitiesLin,affineModeOffset]
  · funext i
    simp only [coupledAffineField,coupledAffineGenerator,affineModeOffset,ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.pi_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
      Prod.snd_add,Pi.add_apply]
    rw [hg,hr]
    ring

opaque coupledAffinePendulumMuonDeriv {n : ℕ} (c d K τ : ℝ) (Y : State n) (q : Modes n)
    (i : Fin n) :
    HasDerivAt (fun μ => (coupledAffineField μ c d K τ Y q).2.2 i)
      (-affineBeamNumerator c d K τ Y q) 0 := by
  let g := affineBeamNumerator c d K τ Y q
  have hμ : HasDerivAt (fun x : ℝ => x*(n:ℝ)) (n:ℝ) 0 :=
    by simpa using (hasDerivAt_id 0).mul_const (n:ℝ)
  have hDen : HasDerivAt (fun x : ℝ => 1-x*(n:ℝ)) (-(n:ℝ)) 0 := by
    convert (hasDerivAt_const 0 (1:ℝ)).sub hμ using 1 <;> first | rfl | simp
  have hG := (hasDerivAt_const 0 g).div hDen (by simp)
  have H := (hasDerivAt_const 0 (affineResid c τ Y q i)).sub ((hasDerivAt_id 0).mul hG)
  convert H using 1 <;> first | rfl | simp [coupledAffineField,g]

/-- Strict denominator bound on the open physical chart, valid for
arbitrary positions and at A=0. -/
opaque scaledDenom_pos {n : ℕ} (A μ : ℝ) (Y : State n)
    (hμ : 0≤μ) (hm : μ*(n:ℝ)<1) : 0<scaledDenom A μ Y := by
  have hsum : (∑ i : Fin n, Real.cos (A*Y.2.1 i)^2)≤(n:ℝ) := by
    calc
      _ ≤ ∑ _ : Fin n, (1:ℝ) := Finset.sum_le_sum (fun i _ => by
        nlinarith [Real.sin_sq_add_cos_sq (A*Y.2.1 i)])
      _ = _ := by simp
  exact sub_pos.mpr ((mul_le_mul_of_nonneg_left hsum hμ).trans_lt hm)

opaque realSinc_smooth : ContDiff ℝ ⊤ Real.sinc := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x=0
  · subst x
    rw [Real.sinc_eq_dslope]
    obtain ⟨p,hp⟩ := (Real.analyticAt_sin : AnalyticAt ℝ Real.sin 0)
    exact (show AnalyticAt ℝ (dslope Real.sin 0) 0 from
      ⟨p.fslope,hp.has_fpower_series_dslope_fslope⟩).contDiffAt
  · have he : (fun y => Real.sin y/y)=ᶠ[𝓝 x] Real.sinc := by
      filter_upwards [eventually_ne_nhds hx] with y hy
      exact (Real.sinc_of_ne_zero hy).symm
    exact (Real.contDiff_sin.contDiffAt.div contDiffAt_id hx).congr_of_eventuallyEq he.symm

opaque extendedScaledField_parameterSmooth {n : ℕ} (A μ c d K τ : ℝ)
    (Y : State n) (q : Modes n) (h : scaledDenom A μ Y≠0) :
    ContDiffAt ℝ ⊤ (fun p : (ℝ×ℝ)×State n =>
      extendedScaledField p.1.1 p.1.2 c d K τ p.2 q) ((A,μ),Y) := by
  let G := fun p : (ℝ×ℝ)×State n => p.1.1
  let F := fun p : (ℝ×ℝ)×State n => p.1.2
  let V := fun p : (ℝ×ℝ)×State n => p.2
  let p₀ := ((A,μ),Y)
  have hAng (i : Fin n) : ContDiffAt ℝ ⊤ (fun p : (ℝ×ℝ)×State n => V p |>.2.1 i) p₀ := by
    unfold V p₀
    fun_prop
  have hMul (i : Fin n) : ContDiffAt ℝ ⊤ (fun p => G p*((V p).2.1 i)) p₀ :=
    (by unfold G p₀; fun_prop : ContDiffAt ℝ ⊤ G p₀).mul (hAng i)
  have hSinc (i : Fin n) : ContDiffAt ℝ ⊤ (fun p => Real.sinc (G p*((V p).2.1 i))) p₀ :=
    realSinc_smooth.contDiffAt.comp p₀ (hMul i)
  have hSin (i : Fin n) : ContDiffAt ℝ ⊤ (fun p => extendedScaledSine (G p) ((V p).2.1 i)) p₀ :=
    (hAng i).mul (hSinc i)
  change ContDiffAt ℝ ⊤ (fun p => extendedScaledField (G p) (F p) c d K τ (V p) q) p₀
  unfold extendedScaledField
  dsimp only
  have hB : (fun p : (ℝ×ℝ)×State n => scaledDenom (G p) (F p) (V p)) p₀≠0 := h
  unfold scaledDenom at hB ⊢
  dsimp only [G,F,V,p₀] at hSin hB ⊢
  fun_prop (disch := exact hB)

end
end Metronome.Certified
end

/- CoupledAffineFlight -/
section
namespace Metronome.Certified
noncomputable section

abbrev AugmentedState (n : ℕ) := ℝ×State n

def coupledAugmentedGenerator (n : ℕ) (μ c d K τ : ℝ) (q : Modes n) :
    AugmentedState n →L[ℝ] AugmentedState n :=
  (0 : AugmentedState n →L[ℝ] ℝ).prod
    (((coupledAffineGenerator n μ c d K).comp (ContinuousLinearMap.snd ℝ ℝ (State n)))+
     (ContinuousLinearMap.toSpanSingleton ℝ (affineModeOffset μ c τ q)).comp
       (ContinuousLinearMap.fst ℝ ℝ (State n)))

opaque coupledAugmentedGenerator_apply {n : ℕ} (μ c d K τ : ℝ) (q : Modes n)
    (X : AugmentedState n) :
    coupledAugmentedGenerator n μ c d K τ q X =
      (0,coupledAffineGenerator n μ c d K X.2 + X.1 • affineModeOffset μ c τ q) := by
  simp [coupledAugmentedGenerator]

def augmentedAffineFlight {n : ℕ} (μ c d K τ : ℝ) (q : Modes n)
    (X : AugmentedState n) (t : ℝ) : AugmentedState n :=
  NormedSpace.exp (t • coupledAugmentedGenerator n μ c d K τ q) X

/-- Actual affine-model fixed-mode flight; the artificial coordinate is
always one. This is not a claim about the A>0 trigonometric flow. -/
def coupledAffineFlight {n : ℕ} (μ c d K τ : ℝ) (q : Modes n)
    (X : State n) (t : ℝ) : State n :=
  (augmentedAffineFlight μ c d K τ q (1,X) t).2

opaque augmentedAffineFlight_zero {n : ℕ} (μ c d K τ : ℝ) (q : Modes n)
    (X : AugmentedState n) : augmentedAffineFlight μ c d K τ q X 0=X := by
  simp [augmentedAffineFlight]

opaque coupledAffineFlight_zero {n : ℕ} (μ c d K τ : ℝ) (q : Modes n)
    (X : State n) : coupledAffineFlight μ c d K τ q X 0=X := by
  rw [coupledAffineFlight,augmentedAffineFlight_zero]

opaque augmentedAffineFlight_derivative {n : ℕ} (μ c d K τ : ℝ) (q : Modes n)
    (X : AugmentedState n) (t : ℝ) :
    HasDerivAt (augmentedAffineFlight μ c d K τ q X)
      (coupledAugmentedGenerator n μ c d K τ q (augmentedAffineFlight μ c d K τ q X t)) t := by
  let A := coupledAugmentedGenerator n μ c d K τ q
  let E := ContinuousLinearMap.apply ℝ (AugmentedState n) X
  have h := (E.hasFDerivAt).comp_hasDerivAt t (hasDerivAt_exp_smul_const' A t)
  exact h

opaque augmentedAffineFlight_fst {n : ℕ} (μ c d K τ : ℝ) (q : Modes n)
    (X : AugmentedState n) (t : ℝ) :
    (augmentedAffineFlight μ c d K τ q X t).1=X.1 := by
  let f := fun t => (augmentedAffineFlight μ c d K τ q X t).1
  have hf (t : ℝ) : HasDerivAt f 0 t := by
    let P := ContinuousLinearMap.fst ℝ ℝ (State n)
    have h := P.hasFDerivAt.comp_hasDerivAt t (augmentedAffineFlight_derivative μ c d K τ q X t)
    rw [coupledAugmentedGenerator_apply] at h
    exact h
  have h := is_const_of_deriv_eq_zero (fun t => (hf t).differentiableAt)
    (fun t => (hf t).deriv) t 0
  change f t=f 0 at h
  simpa only [f,augmentedAffineFlight_zero] using h

opaque coupledAffineFlight_derivative {n : ℕ} (μ c d K τ : ℝ) (q : Modes n)
    (X : State n) (t : ℝ) :
    HasDerivAt (coupledAffineFlight μ c d K τ q X)
      (coupledAffineField μ c d K τ (coupledAffineFlight μ c d K τ q X t) q) t := by
  let P := ContinuousLinearMap.snd ℝ ℝ (State n)
  have h := P.hasFDerivAt.comp_hasDerivAt t (augmentedAffineFlight_derivative μ c d K τ q (1,X) t)
  rw [coupledAugmentedGenerator_apply,augmentedAffineFlight_fst] at h
  rw [coupledAffineDecomposition]
  change HasDerivAt (coupledAffineFlight μ c d K τ q X)
    (coupledAffineGenerator n μ c d K (coupledAffineFlight μ c d K τ q X t)+
      (1:ℝ) • affineModeOffset μ c τ q) t at h
  simpa only [one_smul] using h

opaque augmentedAffineFlight_semigroup {n : ℕ} (μ c d K τ : ℝ) (q : Modes n)
    (X : AugmentedState n) (s t : ℝ) :
    augmentedAffineFlight μ c d K τ q (augmentedAffineFlight μ c d K τ q X s) t =
      augmentedAffineFlight μ c d K τ q X (s+t) := by
  let A := coupledAugmentedGenerator n μ c d K τ q
  have hA : Commute (t • A) (s • A) := ((Commute.refl A).smul_left t).smul_right s
  change (NormedSpace.exp (t • A)) ((NormedSpace.exp (s • A)) X)=
    (NormedSpace.exp ((s+t) • A)) X
  have hBall (r : ℝ) : r • A ∈ Metric.eball (0 : AugmentedState n →L[ℝ] AugmentedState n)
      (NormedSpace.expSeries ℝ (AugmentedState n →L[ℝ] AugmentedState n)).radius := by
    rw [NormedSpace.expSeries_radius_eq_top]
    exact edist_lt_top _ _
  rw [add_comm s t,add_smul,NormedSpace.exp_add_of_commute_of_mem_ball hA (hBall t) (hBall s)]
  rfl

opaque coupledAffineFlight_semigroup {n : ℕ} (μ c d K τ : ℝ) (q : Modes n)
    (X : State n) (s t : ℝ) :
    coupledAffineFlight μ c d K τ q (coupledAffineFlight μ c d K τ q X s) t =
      coupledAffineFlight μ c d K τ q X (s+t) := by
  have h := augmentedAffineFlight_semigroup μ c d K τ q (1,X) s t
  have he : augmentedAffineFlight μ c d K τ q ((1:ℝ),X) s =
      (1,coupledAffineFlight μ c d K τ q X s) :=
    Prod.ext (augmentedAffineFlight_fst μ c d K τ q (1,X) s) rfl
  nth_rw 1 [he] at h
  exact congrArg Prod.snd h

def affineGuard {n : ℕ} (μ c d K τ : ℝ) (q : Modes n) (i : Fin n)
    (p : State n×ℝ) : ℝ :=
  (coupledAffineFlight μ c d K τ q p.1 p.2).2.1 i

opaque affineGuard_timeDerivative {n : ℕ} (μ c d K τ : ℝ) (q : Modes n) (i : Fin n)
    (Y : State n) (t : ℝ) :
    HasDerivAt (fun s => affineGuard μ c d K τ q i (Y,s))
      ((coupledAffineFlight μ c d K τ q Y t).2.2 i) t := by
  let L := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n=>ℝ) i
  exact L.hasFDerivAt.comp_hasDerivAt t
    (coupledAffineFlight_derivative μ c d K τ q Y t).snd.fst

end
end Metronome.Certified
end

/- InteractionField -/
section
namespace Metronome.Certified
open Set Filter
open scoped Topology ContDiff
noncomputable section

abbrev FlightData (n : ℕ) := (ℝ×State n)×ℝ
abbrev FrameData (n : ℕ) := ℝ × FlightData n × State n

variable {n : ℕ}

def pictureState (μ c d K τ : ℝ) (q : Modes n) (z : FrameData n) : State n :=
  coupledAffineFlight μ c d K τ q z.2.1.1.2 (z.1*z.2.1.2) +
  NormedSpace.exp ((z.1*z.2.1.2) • coupledAffineGenerator n μ c d K) z.2.2

def pictureRHS (μ c d K τ : ℝ) (q : Modes n) (z : FrameData n) : State n :=
  let Y := pictureState μ c d K τ q z
  NormedSpace.exp (-((z.1*z.2.1.2) • coupledAffineGenerator n μ c d K))
    (z.2.1.2 • (extendedScaledField z.2.1.1.1 μ c d K τ Y q - coupledAffineField μ c d K τ Y q))

opaque pictureRHS_zero (μ c d K τ : ℝ) (q : Modes n) (Y : State n) (t s : ℝ) (v : State n) :
    pictureRHS μ c d K τ q (s,((0,Y),t),v)=0 := by
  simp only [pictureRHS,extendedScaledField_limitValue,sub_self,smul_zero,map_zero]

opaque flightExp_smooth :
    ContDiff ℝ 1 (NormedSpace.exp : (State n →L[ℝ] State n)→(State n →L[ℝ] State n)) :=
  contDiff_iff_contDiffAt.mpr (fun z => (NormedSpace.exp_analytic (𝕂 := ℝ) z).contDiffAt)

opaque pictureState_smooth (μ c d K τ : ℝ) (q : Modes n) (hm : μ*(n:ℝ)<1) :
    ContDiff ℝ 1 (pictureState μ c d K τ q) := by
  have hU : ContDiff ℝ 1 (fun z : FrameData n =>
      coupledAffineFlight μ c d K τ q z.2.1.1.2 (z.1*z.2.1.2)) := by
    let H := AugmentedState n →L[ℝ] AugmentedState n
    have hE : ContDiff ℝ 1 (NormedSpace.exp : H → H) :=
      contDiff_iff_contDiffAt.mpr (fun z => (NormedSpace.exp_analytic (𝕂 := ℝ) z).contDiffAt)
    have hG : ContDiff ℝ 1 (fun z : FrameData n =>
        (z.1*z.2.1.2) • coupledAugmentedGenerator n μ c d K τ q) := by fun_prop
    have hZ : ContDiff ℝ 1 (fun z : FrameData n => ((1:ℝ),z.2.1.1.2)) := by fun_prop
    exact contDiff_snd.comp ((hE.comp hG).clm_apply hZ)
  have hL : ContDiff ℝ 1 (fun z : FrameData n =>
      (z.1*z.2.1.2) • coupledAffineGenerator n μ c d K) := by fun_prop
  exact hU.add ((flightExp_smooth.comp hL).clm_apply (contDiff_snd.comp contDiff_snd))

opaque pictureRHS_smooth (μ c d K τ : ℝ) (q : Modes n) (hμ : 0≤μ) (hm : μ*(n:ℝ)<1) :
    ContDiff ℝ 1 (pictureRHS μ c d K τ q) := by
  let Y := pictureState μ c d K τ q
  have hY : ContDiff ℝ 1 Y := pictureState_smooth μ c d K τ q hm
  have hW : ContDiff ℝ 1 (fun z : FrameData n =>
      extendedScaledField z.2.1.1.1 μ c d K τ (Y z) q) := by
    rw [contDiff_iff_contDiffAt]; intro z
    let R := fun a : FrameData n => ((a.2.1.1.1,μ),Y a)
    have hR : ContDiff ℝ 1 R := by unfold R; fun_prop
    exact ((extendedScaledField_parameterSmooth z.2.1.1.1 μ c d K τ (Y z) q
      (scaledDenom_pos _ _ _ hμ hm).ne').of_le le_top).comp z hR.contDiffAt
  have hV : ContDiff ℝ 1 (fun z : FrameData n =>
      coupledAffineField μ c d K τ (Y z) q) := by
    simp_rw [coupledAffineDecomposition]
    exact ((coupledAffineGenerator n μ c d K).contDiff.comp hY).add contDiff_const
  have hL : ContDiff ℝ 1 (fun z : FrameData n =>
      -((z.1*z.2.1.2) • coupledAffineGenerator n μ c d K)) := by fun_prop
  have hT : ContDiff ℝ 1 (fun z : FrameData n => z.2.1.2) := by fun_prop
  exact (flightExp_smooth.comp hL).clm_apply (hT.smul (hW.sub hV))

opaque exp_cancel_picture (L : State n →L[ℝ] State n) (v : State n) :
    NormedSpace.exp L (NormedSpace.exp (-L) v)=v := by
  have h : NormedSpace.exp L * NormedSpace.exp (-L)=1 := by
    have hb (M : State n →L[ℝ] State n) : M ∈ Metric.eball (0 : State n →L[ℝ] State n)
        (NormedSpace.expSeries ℝ (State n →L[ℝ] State n)).radius := by
      rw [NormedSpace.expSeries_radius_eq_top]
      exact edist_lt_top _ _
    rw [← NormedSpace.exp_add_of_commute_of_mem_ball (Commute.refl L).neg_right (hb L)
      (hb (-L)),add_neg_cancel, NormedSpace.exp_zero]
  exact congrArg (fun M : State n →L[ℝ] State n => M v) h

opaque pictureState_derivative (μ c d K τ : ℝ) (q : Modes n) (p : FlightData n)
    (W : ℝ→State n) (s : ℝ) (hw : HasDerivAt W (pictureRHS μ c d K τ q (s,p,W s)) s) :
    HasDerivAt (fun u => pictureState μ c d K τ q (u,p,W u))
      (p.2 • extendedScaledField p.1.1 μ c d K τ (pictureState μ c d K τ q (s,p,W s)) q) s := by
  let L := coupledAffineGenerator n μ c d K
  let U := coupledAffineFlight μ c d K τ q p.1.2 (s*p.2)
  let H := NormedSpace.exp ((s*p.2) • L)
  let Y := U+H (W s)
  have hs : HasDerivAt (fun u => u*p.2) p.2 s := by
    simpa only [id_eq,one_mul] using (hasDerivAt_id s).mul_const p.2
  have hf := (coupledAffineFlight_derivative μ c d K τ q p.1.2 (s*p.2)).scomp s hs
  have he := (hasDerivAt_exp_smul_const' L (s*p.2)).scomp s hs
  have heq : p.2 • coupledAffineField μ c d K τ U q +
      ((p.2 • (L * H)) (W s) + H (pictureRHS μ c d K τ q (s,p,W s))) =
      p.2 • extendedScaledField p.1.1 μ c d K τ Y q := by
    have hW : H (pictureRHS μ c d K τ q (s,p,W s)) =
        p.2 • (extendedScaledField p.1.1 μ c d K τ Y q - coupledAffineField μ c d K τ Y q) :=
      exp_cancel_picture ((s*p.2) • L) _
    rw [hW, coupledAffineDecomposition, coupledAffineDecomposition]
    change p.2 • (L U + affineModeOffset μ c τ q) +
      (p.2 • L (H (W s)) + p.2 • (extendedScaledField p.1.1 μ c d K τ Y q -
        (L (U+H (W s)) + affineModeOffset μ c τ q))) = _
    rw [map_add,← smul_add,← smul_add]
    congr 1
    abel
  exact heq ▸ hf.add (he.clm_apply hw)

end
end Metronome.Certified
end

/- NonlinearFlow -/
section
namespace Metronome.Certified
open Set Filter
open scoped Topology ContDiff
noncomputable section

variable {n : ℕ}

/-- Dimensionless normalized trajectory on the *entire* unit interval,
with an extension whose two-sided derivatives at the endpoints agree with
the given fixed-mode vector field. -/
def SolvesFrame (μ c d K τ : ℝ) (q : Modes n) (p : FlightData n) (Y : Curve (State n)) : Prop :=
  ∃ y : ℝ → State n, y 0 = p.1.2 ∧
    ∀ s : Frame, y s = Y s ∧
      HasDerivAt y (p.2 • extendedScaledField p.1.1 μ c d K τ (Y s) q) s

structure FlightChart (μ c d K τ : ℝ) (q : Modes n) (X : State n) (t : ℝ) where
  family : FlightData n → Curve (State n)
  smooth : ContDiffAt ℝ 1 family ((0,X),t)
  solves : ∀ᶠ p in 𝓝 (((0:ℝ),X),t), SolvesFrame μ c d K τ q p (family p)
  affine : ∀ᶠ z in 𝓝 (X,t), ∀ s : Frame,
    family ((0,z.1),z.2) s=coupledAffineFlight μ c d K τ q z.1 (s*z.2)

opaque existsFlightChart (μ c d K τ : ℝ) (q : Modes n) (X : State n) (t : ℝ)
    (hμ : 0≤μ) (hm : μ*(n:ℝ)<1) : Nonempty (FlightChart μ c d K τ q X t) := by
  let p₀ : FlightData n := ((0,X),t)
  let G := pictureRHS μ c d K τ q
  let V := pictureState μ c d K τ q
  have hG : ContDiff ℝ 1 G := pictureRHS_smooth μ c d K τ q hμ hm
  have hV : ContDiff ℝ 1 V := pictureState_smooth μ c d K τ q hm
  obtain ⟨W,hw,hs,he⟩ := existsInteractionCurve hG p₀ (pictureRHS_zero μ c d K τ q X t)
  let Y := fun p : FlightData n => (⟨V,hV.continuous⟩:C(FrameData n,State n)).comp
    (frameLift (p,W p))
  have hc : ContDiffAt ℝ 1 Y p₀ :=
    ((smooth_on_curves hV).comp frameLift_smooth).contDiffAt.comp p₀ (contDiffAt_id.prodMk hs)
  refine ⟨⟨Y,hc,?_,?_⟩⟩
  · filter_upwards [he] with p hp
    let I := interactionIntegrand hG (p,W p)
    let w := primitivePath I
    let y := fun s : ℝ => V (s,p,w s)
    have hW (s : Frame) : w s=W p s := by
      have hh := congrArg (fun u : Curve (State n) => u s) hp
      exact hh.symm
    refine ⟨y,?_,?_⟩
    · change pictureState μ c d K τ q (0,p,primitivePath I 0)=_
      simp [pictureState,primitivePath_zero,coupledAffineFlight_zero]
    · intro s
      have hys : y s=Y p s := by
        change V ((s:ℝ),p,w s)=V ((s:ℝ),p,W p s)
        rw [hW]
      refine ⟨hys,?_⟩
      have hA : HasDerivAt w (pictureRHS μ c d K τ q (s,p,w s)) s := by
        have h := primitivePath_deriv I s
        rw [curveExtend_val] at h
        rw [hW]
        exact h
      rw [← hys]
      exact pictureState_derivative μ c d K τ q p w s hA
  · have hi : Continuous (fun z : State n × ℝ => (((0:ℝ),z.1),z.2)) := by fun_prop
    filter_upwards [(hi.tendsto (X,t)).eventually he] with z hz
    have h0 : W ((0,z.1),z.2)=0 := by
      have h₀ : interactionIntegrand hG ((((0:ℝ),z.1),z.2),W ((0,z.1),z.2))=0 := by
        apply ContinuousMap.ext; intro s
        exact pictureRHS_zero μ c d K τ q z.1 z.2 s (W ((0,z.1),z.2) s)
      exact hz.trans ((congrArg (volterra (E:=State n)) h₀).trans (map_zero _))
    intro s
    change pictureState μ c d K τ q (s,((0,z.1),z.2),W ((0,z.1),z.2) s)=_
    rw [h0]
    simp [pictureState]

namespace FlightChart
variable {μ c d K τ : ℝ} {q : Modes n} {X : State n} {t : ℝ}
  (C : FlightChart μ c d K τ q X t)

def endpoint (p : FlightData n) : State n := C.family p ⟨1,zero_le_one,le_rfl⟩

opaque endpoint_smooth : ContDiffAt ℝ 1 C.endpoint ((0,X),t) := by
  let ev := ContinuousMap.evalCLM ℝ (⟨1,zero_le_one,le_rfl⟩:Frame) (M:=State n)
  exact ev.contDiff.contDiffAt.comp ((0,X),t) C.smooth

opaque endpoint_affine : ∀ᶠ z in 𝓝 (X,t),
    C.endpoint ((0,z.1),z.2)=coupledAffineFlight μ c d K τ q z.1 z.2 := by
  filter_upwards [C.affine] with z hz
  simpa only [endpoint,one_mul] using hz ⟨1,zero_le_one,le_rfl⟩

opaque endpoint_base : C.endpoint ((0,X),t)=coupledAffineFlight μ c d K τ q X t :=
  C.endpoint_affine.self_of_nhds

end FlightChart

end
end Metronome.Certified
end

/- FlightTangent -/
section
namespace Metronome.Certified
open Set Filter
open scoped Topology ContDiff
noncomputable section

variable {n : ℕ}

opaque affineFlight_delta (μ c d K τ : ℝ) (q : Modes n) (X Y : State n) (t : ℝ) :
    coupledAffineFlight μ c d K τ q X t - coupledAffineFlight μ c d K τ q Y t =
      NormedSpace.exp (t • coupledAffineGenerator n μ c d K) (X-Y) := by
  let L := coupledAffineGenerator n μ c d K
  let U := coupledAffineFlight μ c d K τ q X
  let V := coupledAffineFlight μ c d K τ q Y
  let W := fun s => U s - V s
  let E := fun s : ℝ => NormedSpace.exp (-(s • L))
  have hw (s : ℝ) : HasDerivAt W (L (W s)) s := by
    have h := (coupledAffineFlight_derivative μ c d K τ q X s).fun_sub
      (coupledAffineFlight_derivative μ c d K τ q Y s)
    rw [coupledAffineDecomposition,coupledAffineDecomposition,add_sub_add_right_eq_sub,
      ← map_sub] at h
    exact h
  have hz (s : ℝ) : HasDerivAt (fun u => E u (W u)) 0 s := by
    have he : HasDerivAt E (-(E s * L)) s := by
      have hn := (hasDerivAt_id s).neg
      have h := (hasDerivAt_exp_smul_const L (-s)).scomp s hn
      simpa only [E,Function.comp_def, id_eq,neg_smul,one_smul] using h
    have h := he.clm_apply (hw s)
    rw [show (-(E s * L)) (W s) + E s (L (W s))=0 by
      exact neg_add_cancel (E s (L (W s)))] at h
    exact h
  have h := is_const_of_deriv_eq_zero (fun s => (hz s).differentiableAt)
    (fun s => (hz s).deriv) t 0
  have h0 : E 0 (W 0)=X-Y := by
    simp [E,W,U,V,coupledAffineFlight_zero]
  change E t (W t) = E 0 (W 0) at h
  rw [h0] at h
  exact (exp_cancel_picture (t • L) (W t)).symm.trans
    (congrArg (fun x : State n => NormedSpace.exp (t • L) x) h)

namespace FlightChart
variable {μ c d K τ : ℝ} {q : Modes n} {X : State n} {t : ℝ}
  (C : FlightChart μ c d K τ q X t)

opaque endpoint_velocity : HasDerivAt (fun s => C.endpoint ((0,X),s))
    (coupledAffineField μ c d K τ (coupledAffineFlight μ c d K τ q X t) q) t := by
  have hi : Continuous (fun s : ℝ => (X,s)) := continuous_const.prodMk continuous_id
  exact (coupledAffineFlight_derivative μ c d K τ q X t).congr_of_eventuallyEq
    ((hi.tendsto t).eventually C.endpoint_affine)

opaque endpoint_spatial : HasFDerivAt (fun Y => C.endpoint ((0,Y),t))
    (NormedSpace.exp (t • coupledAffineGenerator n μ c d K)) X := by
  let L := NormedSpace.exp (t • coupledAffineGenerator n μ c d K)
  let U := coupledAffineFlight μ c d K τ q
  have hi : Continuous (fun Y : State n => (Y,t)) := continuous_id.prodMk continuous_const
  have he := L.hasFDerivAt (x:=X)
  have hh := he.add_const (U 0 t)
  apply hh.congr_of_eventuallyEq
  filter_upwards [(hi.tendsto X).eventually C.endpoint_affine] with y hy
  change C.endpoint ((0,y),t)=L y+U 0 t
  have ha := affineFlight_delta μ c d K τ q y 0 t
  rw [sub_zero] at ha
  exact hy.trans (sub_eq_iff_eq_add.mp ha)

end FlightChart

def physicalScalingL (n : ℕ) (A μ : ℝ) : State n →L[ℝ] State n :=
  LinearMap.toContinuousLinearMap
    { toFun := scaleState A μ
      map_add' := by intros; ext <;> simp [scaleState,mul_add]
      map_smul' := by intros; ext <;> simp [scaleState] <;> ring }

opaque physicalScalingL_apply (A μ : ℝ) (X : State n) :
    physicalScalingL n A μ X=scaleState A μ X := rfl

/-- The chart recovers fixed-mode solutions of the exact official vector
field on the physical, unnormalized time interval, including both endpoint
values. There is no limit or asymptotic remainder in this statement. -/
opaque SolvesFrame.physical {A μ c d K τ t : ℝ} {q : Modes n}
    {X : State n} {Y : Curve (State n)}
    (h : SolvesFrame μ c d K τ q ((A,X),t) Y) (b : ℝ)
    (hA : A ≠ 0) (hμ : μ ≠ 0) (ht : 0<t) :
    ∃ y : ℝ → State n, y 0 = scaleState A μ X ∧
      (∀ s : Frame, y (s*t) = scaleState A μ (Y s)) ∧
      (∀ u∈Icc (0:ℝ) t, HasDerivAt y (General.field
        (resonantParams n A μ c d K τ b) (y u) q) u) := by
  obtain ⟨v,hv,hc⟩ := h
  let S := physicalScalingL n A μ
  let y := fun u => S (v (u/t))
  refine ⟨y,?_,?_,?_⟩
  · simp only [y,zero_div,hv]; rfl
  · intro s
    simp only [y,mul_div_cancel_right₀ _ ht.ne',(hc s).1]; rfl
  · intro u hu
    let s : Frame := ⟨u/t,div_nonneg hu.1 ht.le,(div_le_one ht).mpr hu.2⟩
    have hv' : HasDerivAt v (t • extendedScaledField A μ c d K τ (v (u/t)) q) (u/t) := by
      have h := (hc s).2
      rw [← (hc s).1] at h
      exact h
    have hu' : HasDerivAt (fun u => u/t) (1/t) u := (hasDerivAt_id u).div_const t
    have he := hv'.scomp u hu'
    rw [smul_smul,one_div,inv_mul_cancel₀ ht.ne',one_smul,extendedScaledField_agrees _ _ _ _ _ _ _ _ hA] at he
    have hf := S.hasFDerivAt.comp_hasDerivAt u he
    change HasDerivAt y (General.field (resonantParams n A μ c d K τ b)
      (scaleState A μ (v (u/t))) q) u
    rw [fieldUnderScale A μ c d K τ b _ q hA hμ]
    exact hf

end
end Metronome.Certified
end

/- HalfStepModes -/
section
namespace Metronome.Certified.HalfStep
open Set Filter
open scoped Topology ContDiff
noncomputable section

/-- The three successive controllers on a signed half-step.
The moving thresholds are θ₀=b and θ₃=0. -/
def pushModes : Modes 7 := fun i =>
  if i=0 then .pushPositive else if i.val≤3 then .waitNegative else .waitPositive
def waitModes : Modes 7 := fun i =>
  if i.val≤3 then .waitNegative else .waitPositive
def endModes : Modes 7 := fun i =>
  if i=3 then .pushNegative else if i.val≤3 then .waitNegative else .waitPositive

/-- Uniform signs needed through *both* closed subintervals. The two
remaining angular signs follow from strict velocity and the exact hits. -/
structure Signs (x : State 7) : Prop where
  v0 : 0<x.2.2 0
  v3 : x.2.2 3<0
  a1 : 0<x.2.1 1
  a2 : 0<x.2.1 2
  a4 : x.2.1 4<0
  a5 : x.2.1 5<0
  a6 : x.2.1 6<0

opaque signs_open : IsOpen {x : State 7 | Signs x} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  change Signs x at hx
  have hA (i : Fin 7) : ContinuousAt (fun x : State 7 => x.2.1 i) x := by fun_prop
  have hV (i : Fin 7) : ContinuousAt (fun x : State 7 => x.2.2 i) x := by fun_prop
  have h0 : ∀ᶠ y in 𝓝 x, 0<y.2.2 0 := continuousAt_const.eventually_lt (hV 0) hx.v0
  have h3 : ∀ᶠ y in 𝓝 x, y.2.2 3<0 := (hV 3).eventually_lt continuousAt_const hx.v3
  have h1 : ∀ᶠ y in 𝓝 x, 0<y.2.1 1 := continuousAt_const.eventually_lt (hA 1) hx.a1
  have h2 : ∀ᶠ y in 𝓝 x, 0<y.2.1 2 := continuousAt_const.eventually_lt (hA 2) hx.a2
  have h4 : ∀ᶠ y in 𝓝 x, y.2.1 4<0 := (hA 4).eventually_lt continuousAt_const hx.a4
  have h5 : ∀ᶠ y in 𝓝 x, y.2.1 5<0 := (hA 5).eventually_lt continuousAt_const hx.a5
  have h6 : ∀ᶠ y in 𝓝 x, y.2.1 6<0 := (hA 6).eventually_lt continuousAt_const hx.a6
  change ∀ᶠ y in 𝓝 x, Signs y
  filter_upwards [h0,h3,h1,h2,h4,h5,h6] with y h0 h3 h1 h2 h4 h5 h6
  exact ⟨h0,h3,h1,h2,h4,h5,h6⟩

opaque signs_under_scale (A μ : ℝ) {x : State 7} (hA : 0<A) (h : Signs x) :
    Signs (scaleState A μ x) :=
  ⟨mul_pos hA h.v0,mul_neg_of_pos_of_neg hA h.v3,mul_pos hA h.a1,mul_pos hA h.a2,
    mul_neg_of_pos_of_neg hA h.a4,mul_neg_of_pos_of_neg hA h.a5,mul_neg_of_pos_of_neg hA h.a6⟩

end
end Metronome.Certified.HalfStep
end

/- CertifiedHalfReturn -/
section
/-! The independent interval verifier addresses only the hypotheses
of AffineInput. The continuation below uses the actual C¹ trigonometric
flight charts at nonzero scale and the actual sign-reversed permutation.
There is no asserted Lean instance of AffineInput in this module. -/
namespace Metronome.Certified.HalfStep
open Filter Metric ReturnPower
open scoped Topology ContDiff
noncomputable section

opaque signed_modes_close : shiftModes 4 pushModes = endModes := by
  funext i
  fin_cases i <;> rfl

def angle (i : Fin 7) : State 7 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Y => Y.2.1 i
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

opaque angle_apply (i : Fin 7) (X : State 7) : angle i X = X.2.1 i := rfl

namespace Concrete
abbrev E := State 7
def μ : ℝ := 1/32
def c : ℝ := 3/5
def d : ℝ := 1
def K : ℝ := 35
def τ : ℝ := 5/3
def P : ℝ := 1/5
def φ (q : Modes 7) (X : E) (t : ℝ) : E := coupledAffineFlight μ c d K τ q X t
def L : E →L[ℝ] E := coupledAffineGenerator 7 μ c d K
def U (t : ℝ) : E →L[ℝ] E := NormedSpace.exp (t • L)
def field (q : Modes 7) (X : E) := coupledAffineField μ c d K τ X q
def Y (X : E) := φ pushModes X P
def V (X : E) (s : ℝ) := φ waitModes (Y X) (s-P)
def b (X : E) := (Y X).2.1 0
def params (X : E) (a : ℝ) := resonantParams 7 a μ c d K τ (b X)
def B (X : E) (s : ℝ) :=
  twoFlightMatrix (signedShift 3) (angle 0) (angle 3) (U P) (U (s-P))
    (field pushModes (Y X)) (field waitModes (V X s))

opaque μ_pos : 0<μ := by norm_num [μ]
opaque μ_bound : μ*((7:ℕ):ℝ)<1 := by norm_num [μ]
opaque P_pos : 0<P := by norm_num [P]

/-- Exact affine endpoint equalities, signs over entire closed flights,
and a finite power bound. These are what the external directed-integer
IVT certificate must supply, not an assumption about nonlinear stability. -/
structure AffineInput (X : E) (s : ℝ) : Prop where
  waitPos : P<s
  zero : X.2.1 0=0
  positive : 0<b X
  close : V X s=signedShift 4 X
  push_signs : ∀ v : Frame, Signs (φ pushModes X (v*P))
  wait_signs : ∀ v : Frame, Signs (φ waitModes (Y X) (v*(s-P)))
  power : ‖B X s ^ 256‖ < 1

variable {X : E} {s : ℝ}
abbrev PushChart (X : E) := FlightChart μ c d K τ pushModes X P
abbrev WaitChart (X : E) (s : ℝ) := FlightChart μ c d K τ waitModes (Y X) (s-P)
abbrev Hit := ℝ × E → ℝ

def relative (C : PushChart X) (D : WaitChart X s) (p w : Hit) :=
  twoFlight (signedShift 3) C.endpoint D.endpoint p w

structure SignedChart (C : PushChart X) (D : WaitChart X s) (p w : Hit) : Prop where
  push : HitChart C.endpoint (angle 0) X P (U P) (field pushModes (Y X)) p
  wait : HitChart D.endpoint (angle 3) (Y X) (s-P) (U (s-P)) (field waitModes (V X s)) w

opaque AffineInput.endpoint_zero (h : AffineInput X s) : (V X s).2.1 3=0 := by
  rw [h.close]
  change - X.2.1 0=0
  rw [h.zero,neg_zero]

opaque AffineInput.physical (h : AffineInput X s) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), (params X a).Physical := by
  have ht : ∀ᶠ a in 𝓝 (0:ℝ), a*b X<Real.pi :=
    (continuousAt_id.mul continuousAt_const).eventually_lt continuousAt_const
      (by simpa using Real.pi_pos)
  filter_upwards [self_mem_nhdsWithin,ht.filter_mono nhdsWithin_le_nhds] with a ha hb
  exact resonantParamsPhysical ha μ_pos μ_bound (by norm_num [c]) (by norm_num [d])
    (by norm_num [K]) (by norm_num [τ]) h.positive hb

opaque AffineInput.push_transverse (h : AffineInput X s) (C : PushChart X) :
    Transverse C.endpoint (angle 0) X P (U P) (field pushModes (Y X)) := by
  have hs : Signs (Y X) := by
    simpa only [Y,one_mul] using h.push_signs ⟨1,zero_le_one,le_rfl⟩
  exact ⟨C.endpoint_smooth,C.endpoint_spatial,C.endpoint_velocity,hs.v0.ne'⟩

opaque AffineInput.wait_transverse (h : AffineInput X s) (D : WaitChart X s) :
    Transverse D.endpoint (angle 3) (Y X) (s-P) (U (s-P)) (field waitModes (V X s)) := by
  have hs : Signs (V X s) := by
    simpa only [V,one_mul] using h.wait_signs ⟨1,zero_le_one,le_rfl⟩
  exact ⟨D.endpoint_smooth,D.endpoint_spatial,D.endpoint_velocity,hs.v3.ne⟩

/-- An exact stable one-step relative fixed point with positive
feedback, positive scale, the real nonlinear flights and both moving
hits. The terminal mode is the transformed starting mode. -/
opaque AffineInput.stable_return (h : AffineInput X s) :
    ∃ (C : PushChart X) (D : WaitChart X s) (p w : Hit), SignedChart C D p w ∧
    ∃ z : ℝ → E, z 0 = X ∧ ContDiffAt ℝ 1 z 0 ∧
      (∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a ∧ (params X a).Physical ∧
        relative C D p w (a,z a) = z a ∧
        ‖dState (relative C D p w) (a,z a)^256‖ < 1 ∧
        ∃ ρ : ℝ, 0<ρ ∧ ρ<1 ∧ ∃ r : ℝ, 0<r ∧
          ∀ v ∈ closedBall (z a) r, ∀ m : ℕ,
            (atScale (relative C D p w) a)^[256*m] v ∈ closedBall (z a) r ∧
            ‖(atScale (relative C D p w) a)^[256*m] v-z a‖ ≤ ρ^m * ‖v-z a‖) := by
  obtain ⟨C⟩ := existsFlightChart μ c d K τ pushModes X P μ_pos.le μ_bound
  obtain ⟨D⟩ := existsFlightChart μ c d K τ waitModes (Y X) (s-P) μ_pos.le μ_bound
  have hc : signedShift 3 (D.endpoint ((0,Y X),s-P)) = X := by
    rw [D.endpoint_base]
    change signedShift 3 (V X s)=X
    rw [h.close,signedShift_left]
  obtain ⟨p,w,hp,hw,z,h0,hs,he⟩ := exists_stable_two_flight (signedShift 3) 256
    (h.push_transverse C) (h.wait_transverse D) C.endpoint_base hc h.power
  refine ⟨C,D,p,w,⟨hp,hw⟩,z,h0,hs,?_⟩
  filter_upwards [he,h.physical] with a ha hphys
  exact ⟨ha.1,hphys,ha.2⟩

end Concrete
end
end Metronome.Certified.HalfStep
end

/- Rows16 -/
section
namespace Metronome.Certified.HalfStep.Concrete.Rows
open Set
open scoped BigOperators
noncomputable section
abbrev Idx := Fin 16
abbrev Vec := Idx → ℝ
abbrev Mat := Idx → Vec
abbrev Op := E →L[ℝ] E

def coord (x : E) : Vec :=
  ![x.2.1 0,x.2.1 1,x.2.1 2,x.2.1 3,x.2.1 4,x.2.1 5,x.2.1 6,
    x.2.2 0,x.2.2 1,x.2.2 2,x.2.2 3,x.2.2 4,x.2.2 5,x.2.2 6,
    x.1.1,x.1.2]

def unpack (z : Vec) : E :=
  ((z 14,z 15),(![z 0,z 1,z 2,z 3,z 4,z 5,z 6],![z 7,z 8,z 9,z 10,z 11,z 12,z 13]))

opaque coord_unpack (z : Vec) : coord (unpack z)=z := by
  funext i; fin_cases i <;> rfl

opaque unpack_coord (x : E) : unpack (coord x)=x := by
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> funext i <;> fin_cases i <;> rfl

opaque inj : Function.Injective coord := fun x y h =>
  (unpack_coord x).symm.trans ((congrArg unpack h).trans (unpack_coord y))

opaque coord_add (x y : E) (i : Idx) : coord (x+y) i=coord x i+coord y i := by
  fin_cases i <;> rfl

opaque coord_sub (x y : E) (i : Idx) : coord (x-y) i=coord x i-coord y i := by
  fin_cases i <;> rfl

opaque coord_smul (c : ℝ) (x : E) (i : Idx) : coord (c • x) i=c*coord x i := by
  fin_cases i <;> rfl

opaque coord_zero (i : Idx) : coord 0 i=0 := by fin_cases i <;> rfl

opaque coord_le (x : E) (i : Idx) : |coord x i| ≤ ‖x‖ := by
  have h₁ (j : Fin 7) : |x.2.1 j| ≤ ‖x‖ := by
    rw [Prod.norm_def,Prod.norm_def x.2]
    exact (norm_le_pi_norm x.2.1 j).trans ((le_max_left _ _).trans (le_max_right _ _))
  have h₂ (j : Fin 7) : |x.2.2 j| ≤ ‖x‖ := by
    rw [Prod.norm_def,Prod.norm_def x.2]
    exact (norm_le_pi_norm x.2.2 j).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h₃ : |x.1.1| ≤ ‖x‖ := by
    rw [Prod.norm_def,Prod.norm_def x.1]
    exact (le_max_left _ _).trans (le_max_left _ _)
  have h₄ : |x.1.2| ≤ ‖x‖ := by
    rw [Prod.norm_def,Prod.norm_def x.1]
    exact (le_max_right _ _).trans (le_max_left _ _)
  fin_cases i
  · exact h₁ 0
  · exact h₁ 1
  · exact h₁ 2
  · exact h₁ 3
  · exact h₁ 4
  · exact h₁ 5
  · exact h₁ 6
  · exact h₂ 0
  · exact h₂ 1
  · exact h₂ 2
  · exact h₂ 3
  · exact h₂ 4
  · exact h₂ 5
  · exact h₂ 6
  · exact h₃
  · exact h₄

opaque norm_le_coord {x : E} {r : ℝ} (h : ∀ i, |coord x i|≤r) : ‖x‖≤r := by
  rw [Prod.norm_def,Prod.norm_def x.1,Prod.norm_def x.2,max_le_iff,max_le_iff,max_le_iff]
  refine ⟨⟨h 14,h 15⟩,(pi_norm_le_iff_of_nonempty _).mpr ?_,(pi_norm_le_iff_of_nonempty _).mpr ?_⟩
  · intro i
    fin_cases i
    · exact h 0
    · exact h 1
    · exact h 2
    · exact h 3
    · exact h 4
    · exact h 5
    · exact h 6
  · intro i
    fin_cases i
    · exact h 7
    · exact h 8
    · exact h 9
    · exact h 10
    · exact h 11
    · exact h 12
    · exact h 13

def op (M : Mat) : Op :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => unpack (fun i => ∑ j, M i j*coord x j)
      map_add' := by
        intro x y
        apply inj; funext i
        simp only [coord_add,coord_unpack,mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro a x
        apply inj; funext i
        simp only [RingHom.id_apply,coord_smul,coord_unpack,Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        ring }

opaque op_coord (M : Mat) (x : E) (i : Idx) :
    coord (op M x) i=∑ j, M i j*coord x j :=
  congrFun (coord_unpack _) i

opaque op_norm {M : Mat} {r : ℝ} (h : ∀ i, ∑ j, |M i j| ≤ r) : ‖op M‖≤r := by
  have hr := (Finset.sum_nonneg (s:=Finset.univ) (fun j _ => abs_nonneg (M 0 j))).trans (h 0)
  apply ContinuousLinearMap.opNorm_le_bound (op M) hr
  intro x
  apply norm_le_coord
  intro i
  rw [op_coord]
  calc
    _ ≤ ∑ j, |M i j*coord x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |M i j| * ‖x‖ := by
      apply Finset.sum_le_sum; intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (coord_le x j) (abs_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)

opaque op_mul (M N : Mat) : op M * op N=op (fun i j => ∑ k, M i k*N k j) := by
  apply ContinuousLinearMap.ext; intro x; apply inj; funext i
  change coord (op M (op N x)) i=_
  simp only [op_coord,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  exact Finset.sum_comm

opaque op_add (M N : Mat) : op M+op N=op (fun i j => M i j+N i j) := by
  apply ContinuousLinearMap.ext; intro x; apply inj; funext i
  simp only [ContinuousLinearMap.add_apply,coord_add,op_coord,add_mul,Finset.sum_add_distrib]

opaque op_sub (M N : Mat) : op M-op N=op (fun i j => M i j-N i j) := by
  apply ContinuousLinearMap.ext; intro x; apply inj; funext i
  simp only [ContinuousLinearMap.sub_apply,coord_sub,op_coord,sub_mul,Finset.sum_sub_distrib]

opaque op_smul (c : ℝ) (M : Mat) : c • op M=op (fun i j => c*M i j) := by
  apply ContinuousLinearMap.ext; intro x; apply inj; funext i
  simp only [ContinuousLinearMap.smul_apply,coord_smul,op_coord,mul_assoc,Finset.mul_sum]

end
end Metronome.Certified.HalfStep.Concrete.Rows
end

/- Pack16 -/
section
namespace Metronome.Certified.HalfStep.Concrete.Rows
open scoped BigOperators
noncomputable section
abbrev Pack := Idx → ℕ
def D : ℕ := 10^60
def bias : ℕ := 10^65
def radix : ℕ := 10^70
def entry (a : Pack) (i j : Idx) : ℤ := ((a i / radix^j.val % radix : ℕ) : ℤ)-bias
def mat (a : Pack) : Mat := fun i j => (entry a i j : ℝ) / D
def rep (a : Pack) : Op := op (mat a)

opaque Dpos : (0:ℝ)<D := by norm_num [D]

def total (f : Idx → ℤ) : ℤ :=
  f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8+f 9+f 10+f 11+f 12+f 13+f 14+f 15

opaque total_eq (f : Idx → ℤ) : total f=∑ i : Idx, f i := by
  simp only [total,Idx,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  simp only [add_assoc]
  rfl

def dot (a b : Pack) (i j : Idx) : ℤ := total (fun k => entry a i k * entry b k j)
def row (a : Pack) (i : Idx) : ℤ := total (fun j => |entry a i j|)
def normTest (a : Pack) (r : ℕ) : Bool :=
  (List.finRange 16).all fun i => decide (row a i ≤ (r:ℤ))
def delta (a b c e : Pack) (m : ℤ) (d : ℕ) (i j : Idx) : ℤ :=
  m*dot a b i j + (d:ℤ)*D*(entry c i j-entry e i j)
def mulTest (a b c e : Pack) (m : ℤ) (d : ℕ) : Bool :=
  (List.finRange 16).all fun i => (List.finRange 16).all fun j =>
    decide ((delta a b c e m d i j).natAbs ≤ 10000*d*D)

opaque normTest_ok {a : Pack} {r : ℕ} (h : normTest a r=true) :
    ‖rep a‖ ≤ (r:ℝ)/D := by
  apply op_norm
  intro i
  have hi : row a i ≤ (r:ℤ) := of_decide_eq_true
    (List.all_eq_true.mp h i (List.mem_finRange i))
  have he : (∑ j, |(entry a i j : ℝ)|) ≤ (r:ℝ) := by
    rw [row,total_eq] at hi
    exact_mod_cast hi
  simp only [mat,abs_div,abs_of_pos Dpos,← Finset.sum_div]
  exact div_le_div_of_nonneg_right he Dpos.le

opaque delta_eq (a b c e : Pack) (m : ℤ) (d : ℕ) (hd : 0<d) (i j : Idx) :
    ((m:ℝ)/d)*(∑ k,mat a i k * mat b k j)+mat c i j-mat e i j =
      (delta a b c e m d i j:ℝ)/((d:ℝ)*D^2) := by
  have hh : (0:ℝ)<d := by exact_mod_cast hd
  have hD := Dpos
  simp only [mat,delta,dot,total_eq,Int.cast_add,Int.cast_mul,Int.cast_natCast,
    Int.cast_sub,Int.cast_sum,div_mul_div_comm,← Finset.sum_div]
  field_simp
  ring

opaque mulTest_ok {a b c e : Pack} {m : ℤ} {d : ℕ} (hd : 0<d)
    (h : mulTest a b c e m d=true) :
    ‖((m:ℝ)/d) • (rep a*rep b) + rep c-rep e‖ ≤ (1:ℝ)/10^54 := by
  unfold rep
  rw [op_mul,op_smul,op_add,op_sub]
  apply op_norm
  intro i
  have hu (j : Idx) :
      |((m:ℝ)/d)*(∑ k,mat a i k * mat b k j)+mat c i j-mat e i j| ≤ (10000:ℝ)/D := by
    have he : (delta a b c e m d i j).natAbs ≤ 10000*d*D := of_decide_eq_true
      (List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange i)) j (List.mem_finRange j))
    have hb : |(delta a b c e m d i j:ℝ)| ≤ (10000:ℝ)*d*D := by
      rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
      exact_mod_cast he
    have hh : (0:ℝ)<d := by exact_mod_cast hd
    have hD := Dpos
    rw [delta_eq _ _ _ _ _ _ hd,abs_div,abs_of_pos (by positivity : 0<(d:ℝ)*D^2)]
    apply (div_le_iff₀ (by positivity)).mpr
    exact hb.trans (by field_simp; exact le_of_eq (by ring))
  apply le_trans (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hu j))
  norm_num [D,Idx]

end
end Metronome.Certified.HalfStep.Concrete.Rows
end

/- Sparse16 -/
section
namespace Metronome.Certified.HalfStep.Concrete.Rows
open scoped BigOperators
noncomputable section

def σ : Equiv.Perm Idx where
  toFun := ![1,2,3,4,5,6,0,8,9,10,11,12,13,7,14,15]
  invFun := ![6,0,1,2,3,4,5,13,7,8,9,10,11,12,14,15]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def symmTest (a : Pack) : Bool :=
  (List.finRange 16).all fun i => (List.finRange 16).all fun j =>
    decide (entry a (σ i) (σ j)=entry a i j)

opaque symmTest_ok {a : Pack} (h : symmTest a=true) (i j : Idx) :
    entry a (σ i) (σ j)=entry a i j :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange i))
    j (List.mem_finRange j))

opaque dot_eq {a b : Pack} (ha : symmTest a=true) (hb : symmTest b=true) (i j : Idx) :
    dot a b (σ i) (σ j)=dot a b i j := by
  rw [dot,dot,total_eq,total_eq]
  rw [← Equiv.sum_comp σ (fun k => entry a (σ i) k * entry b k (σ j))]
  simp only [symmTest_ok ha,symmTest_ok hb]

opaque delta_eq_σ {a b c e : Pack} (ha : symmTest a=true) (hb : symmTest b=true)
    (hc : symmTest c=true) (he : symmTest e=true) (m : ℤ) (d : ℕ) (i j : Idx) :
    delta a b c e m d (σ i) (σ j)=delta a b c e m d i j := by
  rw [delta,delta,dot_eq ha hb,symmTest_ok hc,symmTest_ok he]

def smallRows : List Idx := [0,7,14,15]

def smallTest (a b c e : Pack) (m : ℤ) (d : ℕ) : Bool :=
  smallRows.all fun i => (List.finRange 16).all fun j =>
    decide ((delta a b c e m d i j).natAbs ≤ 10000*d*D)

opaque rows_induction (p : Idx → Prop) (h : ∀ i ∈ smallRows, p i)
    (hs : ∀ i, p i → p (σ i)) (i : Idx) : p i := by
  have h0 := h 0 (by decide)
  have h7 := h 7 (by decide)
  fin_cases i
  · exact h0
  · exact (hs 0 h0)
  · exact (hs 1 (hs 0 h0))
  · exact (hs 2 (hs 1 (hs 0 h0)))
  · exact (hs 3 (hs 2 (hs 1 (hs 0 h0))))
  · exact (hs 4 (hs 3 (hs 2 (hs 1 (hs 0 h0)))))
  · exact (hs 5 (hs 4 (hs 3 (hs 2 (hs 1 (hs 0 h0))))))
  · exact h7
  · exact (hs 7 h7)
  · exact (hs 8 (hs 7 h7))
  · exact (hs 9 (hs 8 (hs 7 h7)))
  · exact (hs 10 (hs 9 (hs 8 (hs 7 h7))))
  · exact (hs 11 (hs 10 (hs 9 (hs 8 (hs 7 h7)))))
  · exact (hs 12 (hs 11 (hs 10 (hs 9 (hs 8 (hs 7 h7))))))
  · exact h 14 (by decide)
  · exact h 15 (by decide)

opaque small_ok {a b c e : Pack} {m : ℤ} {d : ℕ}
    (ha : symmTest a=true) (hb : symmTest b=true)
    (hc : symmTest c=true) (he : symmTest e=true)
    (h : smallTest a b c e m d=true) : mulTest a b c e m d=true := by
  apply List.all_eq_true.mpr
  intro i _
  refine rows_induction (fun i => (List.finRange 16).all (fun j =>
    decide ((delta a b c e m d i j).natAbs ≤ 10000*d*D)) = true)
    (List.all_eq_true.mp h) ?_ i
  intro k hk
  apply List.all_eq_true.mpr
  intro j _
  obtain ⟨l,rfl⟩ := σ.surjective j
  rw [delta_eq_σ ha hb hc he]
  exact List.all_eq_true.mp hk l (List.mem_finRange _)

end
end Metronome.Certified.HalfStep.Concrete.Rows
end

/- ConcreteFlight -/
section
namespace Metronome.Certified.HalfStep.Concrete
open Set Filter
open scoped Topology ContDiff
noncomputable section

def e0 : E := ((0,0),(![1,0,0,0,0,0,0],0))

opaque field_equilibrium (q : Modes 7) (g : E)
    (hb : g.1 = 0) (hv : g.2.2 = 0)
    (hy : ∀ i, g.2.1 i = c*τ*driveSign (q i)) :
    field q g = 0 := by
  have hr (i : Fin 7) : affineResid c τ g q i = 0 := by simp [affineResid,hy,hv]
  simp only [field,coupledAffineField,affineBeamNumerator,hr,hb,hv]
  simp
  rfl

opaque field_translate (q : Modes 7) (g X : E) (hg : field q g = 0) :
    field q X = L (X-g) := by
  unfold field at *
  rw [coupledAffineDecomposition] at hg ⊢
  unfold L
  rw [map_sub,← sub_zero (coupledAffineGenerator 7 μ c d K X + _),← hg,add_sub_add_right_eq_sub]

opaque field_push_eq (X : E) : field pushModes X=L (X-e0) := by
  apply field_translate
  refine field_equilibrium _ _ rfl rfl ?_
  intro i
  fin_cases i <;> norm_num [e0,pushModes,driveSign,c,τ]

opaque field_wait_eq (X : E) : field waitModes X=L X := by
  have hg : field waitModes 0=0 := by
    refine field_equilibrium _ _ rfl rfl ?_
    intro i
    fin_cases i <;> norm_num [waitModes,driveSign]
  simpa only [sub_zero] using field_translate _ _ X hg

opaque affine_translate (q : Modes 7) (g X : E) (t : ℝ)
    (hg : ∀ Z, field q Z = L (Z-g)) : φ q X t = U t (X-g)+g := by
  let W : ℝ → E := fun s => φ q X s - g
  let J := fun s : ℝ => NormedSpace.exp (-(s • L))
  have hw (s : ℝ) : HasDerivAt W (L (W s)) s := by
    have hd : HasDerivAt (φ q X) (field q (φ q X s)) s :=
      coupledAffineFlight_derivative μ c d K τ q X s
    rw [hg] at hd
    exact hd.sub_const g
  have hz (s : ℝ) : HasDerivAt (fun u => J u (W u)) 0 s := by
    have he : HasDerivAt J (-(J s * L)) s := by
      have h := (hasDerivAt_exp_smul_const L (-s)).scomp s (hasDerivAt_id s).neg
      simpa only [J,Function.comp_def,id_eq,neg_smul,one_smul] using h
    have h := he.clm_apply (hw s)
    rw [show (-(J s * L)) (W s) + J s (L (W s))=0 by
      exact neg_add_cancel (J s (L (W s)))] at h
    exact h
  have h := is_const_of_deriv_eq_zero (fun s => (hz s).differentiableAt)
    (fun s => (hz s).deriv) t 0
  have h0 : J 0 (W 0)=X-g := by simp [J,W,φ,coupledAffineFlight_zero]
  change J t (W t) = J 0 (W 0) at h
  rw [h0] at h
  apply sub_eq_iff_eq_add.mp
  exact (exp_cancel_picture (t • L) (W t)).symm.trans (congrArg (U t) h)

opaque push_eq (X : E) (t : ℝ) : φ pushModes X t = U t (X-e0)+e0 :=
  affine_translate _ _ _ _ field_push_eq

opaque wait_eq (X : E) (t : ℝ) : φ waitModes X t = U t X := by
  simpa only [sub_zero,add_zero] using affine_translate waitModes 0 X t (fun Z => by
    rw [field_wait_eq,sub_zero])

opaque U_deriv (X : E) (t : ℝ) :
    HasDerivAt (fun s => U s X) (L (U t X)) t :=
  (ContinuousLinearMap.apply ℝ E X).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const' L t)

opaque U_deriv_right (X : E) (t : ℝ) :
    HasDerivAt (fun s => U s X) (U t (L X)) t :=
  (ContinuousLinearMap.apply ℝ E X).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const L t)

end
end Metronome.Certified.HalfStep.Concrete
end

/- Base16 -/
section
namespace Metronome.Certified.HalfStep.Concrete.Rows
noncomputable section

def rotationRow (r : ℕ) (j : ℕ) :=
  let B := radix^7
  let rotate := fun t : ℕ => t % radix^(7-j) * radix^j + t / radix^(7-j)
  rotate (r%B) + B * (rotate (r/B%B)+B * (r/B/B))

def rotationRows (a b c e : ℕ) : Pack := fun i =>
  if i.val<7 then rotationRow a i.val else
  if i.val<14 then rotationRow b (i.val-7) else
  if i.val=14 then c else e

def empty : Pack := fun _ => 100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000
def iden : Pack := fun i => empty i + D * radix^i.val

opaque empty_eq : rep empty=0 := by
  have h : (List.finRange 16).all (fun i => (List.finRange 16).all
      (fun j => decide (entry empty i j=0)))=true := by decide +kernel
  have he (i j : Idx) : entry empty i j=0 := of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange i)) j (List.mem_finRange j))
  apply ContinuousLinearMap.ext
  intro x
  apply inj
  funext i
  simp [rep,op_coord,mat,he,coord_zero]

opaque iden_eq : rep iden=1 := by
  have h : (List.finRange 16).all (fun i => (List.finRange 16).all
      (fun j => decide (entry iden i j=if j=i then (D:ℤ) else 0)))=true := by decide +kernel
  have he (i j : Idx) : entry iden i j=if j=i then (D:ℤ) else 0 := of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange i)) j (List.mem_finRange j))
  apply ContinuousLinearMap.ext
  intro x
  apply inj
  funext i
  have hd := Dpos.ne'
  simp [rep,op_coord,mat,he,ite_div,ite_mul,hd]

def agree (a : Pack) (T : Idx → Idx → ℤ) (d : ℕ) : Bool :=
  (List.finRange 16).all fun i => (List.finRange 16).all fun j =>
    decide ((d:ℤ)*entry a i j=(D:ℤ)*T i j)

opaque agree_eq {a : Pack} {T : Idx → Idx → ℤ} {n : ℕ}
    (hd : 0<n) (h : agree a T n=true) (i j : Idx) :
    mat a i j=(T i j:ℝ)/(n:ℝ) := by
  have he : (n:ℤ)*entry a i j=(D:ℤ)*T i j := of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange i)) j (List.mem_finRange j))
  have h₁ := Dpos
  have h₂ : 0<(n:ℝ) := by exact_mod_cast hd
  rw [mat,div_eq_div_iff h₁.ne' h₂.ne',mul_comm,mul_comm (T i j:ℝ)]
  exact_mod_cast he

def generator : Pack := rotationRows 100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000010000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000
 100000040000000000000000000000000000000000000000000000000000000000000010000140000000000000000000000000000000000000000000000000000000000000000999999760000000000000000000000000000000000000000000000000000000000000099999976000000000000000000000000000000000000000000000000000000000000009999997600000000000000000000000000000000000000000000000000000000000000999999760000000000000000000000000000000000000000000000000000000000000099999976000000000000000000000000000000000000000000000000000000000000009999997600000000000000000000000000000000000000000000000000000000000000999993760000000000000000000000000000000000000000000000000000000000000099999960000000000000000000000000000000000000000000000000000000000000009999996000000000000000000000000000000000000000000000000000000000000000999999600000000000000000000000000000000000000000000000000000000000000099999960000000000000000000000000000000000000000000000000000000000000009999996000000000000000000000000000000000000000000000000000000000000000999999600000000000000000000000000000000000000000000000000000000000000099998960000000000000000000000000000000000000000000000000000000000
 100001000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000
 99998720000000000000000000000000000000000000000000000000000000000000009995520000000000000000000000000000000000000000000000000000000000000001000007680000000000000000000000000000000000000000000000000000000000000100000768000000000000000000000000000000000000000000000000000000000000010000076800000000000000000000000000000000000000000000000000000000000001000007680000000000000000000000000000000000000000000000000000000000000100000768000000000000000000000000000000000000000000000000000000000000010000076800000000000000000000000000000000000000000000000000000000000001000007680000000000000000000000000000000000000000000000000000000000000100001280000000000000000000000000000000000000000000000000000000000000010000128000000000000000000000000000000000000000000000000000000000000001000012800000000000000000000000000000000000000000000000000000000000000100001280000000000000000000000000000000000000000000000000000000000000010000128000000000000000000000000000000000000000000000000000000000000001000012800000000000000000000000000000000000000000000000000000000000000100001280000000000000000000000000000000000000000000000000000000000
def forward : Pack := rotationRows 100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000999990000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000
 100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000009999900000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000
 100000000000000000000000000000000000000000000000000000000000000000000009999900000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000
 99999000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000
def backward : Pack := rotationRows 100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000099999000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000
 100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000999990000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000
 100000000000000000000000000000000000000000000000000000000000000000000009999900000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000
 99999000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000

def coefficients : Idx → Idx → ℤ := ![![0,0,0,0,0,0,0,125,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,125,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,125,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,125,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,125,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,125,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,125,0,0],
![-130,-5,-5,-5,-5,-5,-5,-78,-3,-3,-3,-3,-3,-3,175,5],
![-5,-130,-5,-5,-5,-5,-5,-3,-78,-3,-3,-3,-3,-3,175,5],
![-5,-5,-130,-5,-5,-5,-5,-3,-3,-78,-3,-3,-3,-3,175,5],
![-5,-5,-5,-130,-5,-5,-5,-3,-3,-3,-78,-3,-3,-3,175,5],
![-5,-5,-5,-5,-130,-5,-5,-3,-3,-3,-3,-78,-3,-3,175,5],
![-5,-5,-5,-5,-5,-130,-5,-3,-3,-3,-3,-3,-78,-3,175,5],
![-5,-5,-5,-5,-5,-5,-130,-3,-3,-3,-3,-3,-3,-78,175,5],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,125],
![160,160,160,160,160,160,160,96,96,96,96,96,96,96,-5600,-160]]

private opaque pc90059Succ2 {n : ℕ} : Fin.succ (2 : Fin n.succ.succ.succ) = 3 := rfl
private opaque pc90059Succ3 {n : ℕ} : Fin.succ (3 : Fin n.succ.succ.succ.succ) = 4 := rfl
private opaque pc90059Succ4 {n : ℕ} : Fin.succ (4 : Fin n.succ.succ.succ.succ.succ) = 5 := rfl
private opaque pc90059Succ5 {n : ℕ} : Fin.succ (5 : Fin n.succ.succ.succ.succ.succ.succ) = 6 := rfl
private opaque pc90059Succ6 {n : ℕ} : Fin.succ (6 : Fin n.succ.succ.succ.succ.succ.succ.succ) = 7 := rfl
private opaque pc90059Succ7 {n : ℕ} : Fin.succ (7 : Fin n.succ.succ.succ.succ.succ.succ.succ.succ) = 8 := rfl
private opaque pc90059Succ8 {n : ℕ} : Fin.succ (8 : Fin n.succ.succ.succ.succ.succ.succ.succ.succ.succ) = 9 := rfl
private opaque pc90059Succ9 {n : ℕ} : Fin.succ (9 : Fin n.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ) = 10 := rfl
private opaque pc90059Succ10 {n : ℕ} : Fin.succ (10 : Fin n.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ) = 11 := rfl
private opaque pc90059Succ11 {n : ℕ} : Fin.succ (11 : Fin n.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ) = 12 := rfl
private opaque pc90059Succ12 {n : ℕ} : Fin.succ (12 : Fin n.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ) = 13 := rfl
private opaque pc90059Succ13 {n : ℕ} : Fin.succ (13 : Fin n.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ) = 14 := rfl
private opaque pc90059Succ14 {n : ℕ} : Fin.succ (14 : Fin n.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ) = 15 := rfl

private opaque pc90059Vec5 {α : Type*} {n : ℕ} (x : α) (u : Fin n.succ.succ.succ.succ.succ → α) :
    Matrix.vecCons x u 5 = Matrix.vecHead (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail u)))) := rfl
private opaque pc90059Vec6 {α : Type*} {n : ℕ} (x : α) (u : Fin n.succ.succ.succ.succ.succ.succ → α) :
    Matrix.vecCons x u 6 = Matrix.vecHead (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail u))))) := rfl
private opaque pc90059Vec7 {α : Type*} {n : ℕ} (x : α) (u : Fin n.succ.succ.succ.succ.succ.succ.succ → α) :
    Matrix.vecCons x u 7 = Matrix.vecHead (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail u)))))) := rfl
private opaque pc90059Vec8 {α : Type*} {n : ℕ} (x : α) (u : Fin n.succ.succ.succ.succ.succ.succ.succ.succ → α) :
    Matrix.vecCons x u 8 = Matrix.vecHead (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail u))))))) := rfl
private opaque pc90059Vec9 {α : Type*} {n : ℕ} (x : α) (u : Fin n.succ.succ.succ.succ.succ.succ.succ.succ.succ → α) :
    Matrix.vecCons x u 9 = Matrix.vecHead (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail u)))))))) := rfl
private opaque pc90059Vec10 {α : Type*} {n : ℕ} (x : α) (u : Fin n.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ → α) :
    Matrix.vecCons x u 10 = Matrix.vecHead (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail u))))))))) := rfl
private opaque pc90059Vec11 {α : Type*} {n : ℕ} (x : α) (u : Fin n.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ → α) :
    Matrix.vecCons x u 11 = Matrix.vecHead (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail u)))))))))) := rfl
private opaque pc90059Vec12 {α : Type*} {n : ℕ} (x : α) (u : Fin n.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ → α) :
    Matrix.vecCons x u 12 = Matrix.vecHead (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail u))))))))))) := rfl
private opaque pc90059Vec13 {α : Type*} {n : ℕ} (x : α) (u : Fin n.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ → α) :
    Matrix.vecCons x u 13 = Matrix.vecHead (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail u)))))))))))) := rfl
private opaque pc90059Vec14 {α : Type*} {n : ℕ} (x : α) (u : Fin n.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ → α) :
    Matrix.vecCons x u 14 = Matrix.vecHead (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail u))))))))))))) := rfl
private opaque pc90059Vec15 {α : Type*} {n : ℕ} (x : α) (u : Fin n.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ → α) :
    Matrix.vecCons x u 15 = Matrix.vecHead (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail u)))))))))))))) := rfl

opaque generator_eq : rep generator=L := by
  have h := agree_eq (show 0<125 by decide)
    (show agree generator coefficients 125=true by decide +kernel)
  apply ContinuousLinearMap.ext
  intro x
  rw [← field_wait_eq]
  apply inj
  funext i
  rw [rep,op_coord]
  simp only [h]
  fin_cases i <;> norm_num [Idx,Fin.sum_univ_succ,coord,coefficients,field,
    coupledAffineField,affineBeamNumerator,affineResid,waitModes,driveSign,
    c,τ,μ,d,K, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
    pc90059Vec5, pc90059Vec6, pc90059Vec7, pc90059Vec8, pc90059Vec9, pc90059Vec10, pc90059Vec11, pc90059Vec12, pc90059Vec13, pc90059Vec14, pc90059Vec15,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    pc90059Succ2, pc90059Succ3, pc90059Succ4, pc90059Succ5, pc90059Succ6, pc90059Succ7, pc90059Succ8, pc90059Succ9, pc90059Succ10, pc90059Succ11, pc90059Succ12, pc90059Succ13, pc90059Succ14] <;> ring

opaque L_norm : ‖L‖≤61 := by
  rw [←generator_eq]
  exact (normTest_ok (show normTest generator (61*D)=true by decide +kernel)).trans
    (by norm_num [D])

def S4 : Idx → Idx := ![4,5,6,0,1,2,3,11,12,13,7,8,9,10,14,15]
def S3 : Idx → Idx := ![3,4,5,6,0,1,2,10,11,12,13,7,8,9,14,15]

opaque perm_eq (a : Pack) (M : Idx → Idx) (k : Fin 7)
    (hc : ∀ (x : E) (i : Idx), -coord x (M i)=coord (signedShift k x) i)
    (h : agree a (fun i j => if j=M i then -1 else 0) 1=true) :
    rep a=signedShift k := by
  apply ContinuousLinearMap.ext
  intro x; apply inj; funext i
  rw [rep,op_coord,←hc]
  simp [agree_eq (show 0<1 by decide) h,ite_mul]

opaque forward_eq : rep forward=signedShift 4 := by
  exact perm_eq _ S4 _ (by intro x i; fin_cases i <;> rfl) (by decide +kernel)

opaque backward_eq : rep backward=signedShift 3 := by
  exact perm_eq _ S3 _ (by intro x i; fin_cases i <;> rfl) (by decide +kernel)


end
end Metronome.Certified.HalfStep.Concrete.Rows
end

/- Squared -/
section
namespace Metronome.Certified.HalfStep.Concrete.Rows
noncomputable section
def Approx (a : Pack) (X : Op) (k : ℕ) : Prop := ‖X-rep a‖ ≤ (k:ℝ)/D

opaque Approx.zero (a : Pack) : Approx a (rep a) 0 := by
  simp [Approx]

opaque Approx.shrink {a : Pack} {X : Op} {m n : ℕ} (h : Approx a X m) (hm : m≤n) :
    Approx a X n :=
  le_trans h (div_le_div_of_nonneg_right (Nat.cast_le.mpr hm) Dpos.le)

opaque mul_bound {X Y A B : Op} {m n p q : ℝ}
    (hx : ‖X-A‖≤p) (hy : ‖Y-B‖≤q) (hm : ‖A‖≤m) (hn : ‖B‖≤n) :
    ‖X*Y-A*B‖≤m*q+p*(n+q) := by
  have hmq := le_trans (norm_nonneg _) hm
  have hp := le_trans (norm_nonneg _) hx
  have hny := (norm_le_norm_add_norm_sub' Y B).trans (add_le_add hn hy)
  have he : X*Y-A*B=A*(Y-B)+(X-A)*Y := by
    rw [mul_sub,sub_mul]; abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul hm hy (norm_nonneg _) hmq))
    ((norm_mul_le _ _).trans (mul_le_mul hx hny (norm_nonneg _) hp)))

def stepTest (a b c e : Pack) (i j m n k : ℕ) :=
  normTest a m && normTest b n && mulTest a b c e 1 1 &&
    decide (m*j+i*(n+j)+10^6*D≤k*D)

opaque approx_step {a b c e : Pack} {X Y : Op} {i j m n k : ℕ}
    (hx : Approx a X i) (hy : Approx b Y j)
    (h : stepTest a b c e i j m n k=true) : Approx e (X*Y+rep c) k := by
  simp only [stepTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha,hb⟩,hm⟩,hcall⟩ := h
  have hn : ‖rep a*rep b+rep c-rep e‖≤(1:ℝ)/10^54 := by
    simpa using mulTest_ok (show 0<1 by decide) hm
  have h₁ := mul_bound hx hy (normTest_ok ha) (normTest_ok hb)
  have h₂ : (m:ℝ)*j+i*((n:ℝ)+j)+10^6*D≤(k:ℝ)*D := by exact_mod_cast hcall
  have h₃ : (m:ℝ)/D*(j/D)+i/D*(n/D+j/D)+(1:ℝ)/10^54≤k/D := by
    have hd := Dpos
    have he : (1:ℝ)/10^54=(10^6:ℝ)/D := by norm_num [D]
    rw [he]
    field_simp
    linarith only [h₂]
  unfold Approx
  rw [show X*Y+rep c-rep e=(X*Y-rep a*rep b)+(rep a*rep b+rep c-rep e) by abel]
  exact (norm_add_le _ _).trans ((add_le_add h₁ hn).trans h₃)

opaque square_step {a c e : Pack} {X : Op} {i m k : ℕ} (hc : rep c=0)
    (hx : Approx a X i) (h : stepTest a a c e i i m m k=true) : Approx e (X^2) k := by
  have he := approx_step hx hx h
  rwa [hc,add_zero,← sq] at he

opaque U_add (u v : ℝ) : U (u+v)=U u * U v := by
  have hb (M : Op) : M ∈ Metric.eball (0 : Op) (NormedSpace.expSeries ℝ Op).radius := by
    rw [NormedSpace.expSeries_radius_eq_top]
    exact edist_lt_top _ _
  unfold U
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute_of_mem_ball
    (((Commute.refl L).smul_left u).smul_right v) (hb _) (hb _)

opaque square_exp {a c e : Pack} {t : ℝ} {i m k : ℕ} (hc : rep c=0)
    (hx : Approx a (U t) i) (h : stepTest a a c e i i m m k=true) :
    Approx e (U (2*t)) k := by
  have hh := square_step hc hx h
  have hU : U (2*t)=U t^2 := by
    rw [two_mul,U_add,sq]
  rw [hU]
  exact hh

opaque final_contraction {a : Pack} {X : Op} {i m : ℕ}
    (hx : Approx a X i) (ha : normTest a m=true) (h : m+i<D) : ‖X‖<1 := by
  apply lt_of_le_of_lt ((norm_le_norm_add_norm_sub' X (rep a)).trans
    (add_le_add (normTest_ok ha) hx))
  rw [← add_div,div_lt_one Dpos,← Nat.cast_add]
  exact Nat.cast_lt.mpr h

end
end Metronome.Certified.HalfStep.Concrete.Rows
end

/- TaylorEngine -/
section
namespace Metronome.Certified.HalfStep.Concrete
open Finset
noncomputable section

def trunc (x : E →L[ℝ] E) (j : ℕ) : ℕ → (E →L[ℝ] E)
  | 0 => 1
  | n+1 => 1+(((j+1:ℕ):ℝ)⁻¹) • (x * trunc x (j+1) n)

opaque trunc_scaled (x : E →L[ℝ] E) (j n : ℕ) :
    ((j.factorial:ℝ)⁻¹) • (x^j * trunc x j n) =
      ∑ i ∈ range (n+1), (((j+i).factorial:ℝ)⁻¹) • x^(j+i) := by
  induction n generalizing j with
  | zero => simp [trunc]
  | succ n ih =>
    have he : (j.factorial:ℝ)⁻¹ * ((↑(j+1):ℝ)⁻¹) = ((j+1).factorial:ℝ)⁻¹ := by
      rw [Nat.factorial_succ,Nat.cast_mul,mul_inv_rev]
    rw [trunc,mul_add,mul_one,mul_smul_comm,← mul_assoc,← pow_succ,smul_add,smul_smul,
        he,ih,Finset.sum_range_succ' _ (n+1),add_comm]
    simp only [Nat.succ_add,Nat.add_succ,Nat.add_zero]

opaque trunc_sum (x : E →L[ℝ] E) (n : ℕ) (hn : 1≤n) :
    trunc x 0 (n-1) = ∑ i ∈ range n, (i.factorial:ℝ)⁻¹ • x^i := by
  simpa [Nat.sub_add_cancel hn] using trunc_scaled x 0 (n-1)

opaque geometric_majorant (r : ℝ) (n : ℕ) (hr0 : 0≤r) (hr : r≤((n:ℝ)+1)/2) (i : ℕ) :
    r^(i+n) / ((i+n).factorial:ℝ) ≤
      (r^n / (n.factorial:ℝ)) * (1/2:ℝ)^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have he : r / (↑(i+n+1):ℝ) ≤ 1/2 := by
      apply (div_le_iff₀ (by positivity : (0:ℝ)<↑(i+n+1))).mpr
      push_cast; linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ ↑i)]
    rw [Nat.succ_add,pow_succ,Nat.factorial_succ,Nat.cast_mul,mul_comm ((↑(i+n+1):ℝ)),
        ← div_mul_div_comm,pow_succ (1/2:ℝ),← mul_assoc]
    exact mul_le_mul ih he (by positivity) (by positivity)

opaque exp_sum_le (x : E →L[ℝ] E) (r : ℝ) (n : ℕ) (hx : ‖x‖≤r)
    (hr : r≤((n:ℝ)+1)/2) :
    ‖NormedSpace.exp x - ∑ i ∈ range n, (i.factorial:ℝ)⁻¹ • x^i‖ ≤
      2*r^n/(n.factorial:ℝ) := by
  have hr0 := (norm_nonneg _).trans hx
  have hs := (hasSum_nat_add_iff' n).mpr (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) x)
  have ht := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2)
    (by norm_num : (1/2:ℝ)<1)).mul_left (r^n/(n.factorial:ℝ))
  have hb (i : ℕ) : ‖(((i+n).factorial:ℝ)⁻¹) • x^(i+n)‖ ≤
      (r^n/(n.factorial:ℝ))*(1/2:ℝ)^i := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    refine le_trans ?_ (geometric_majorant r n hr0 hr i)
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left
      ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hx _)) (by positivity)
  refine (hs.norm_le_of_bounded ht hb).trans ?_
  norm_num
  exact le_of_eq (by ring)

opaque exp_trunc_le_general (x : E →L[ℝ] E) (r : ℝ) (n : ℕ) (hx : ‖x‖≤r)
    (hr : r≤((n:ℝ)+1)/2) (hn : 1≤n) :
    ‖NormedSpace.exp x - trunc x 0 (n-1)‖ ≤ 2*r^n/(n.factorial:ℝ) := by
  rw [trunc_sum _ _ hn]
  exact exp_sum_le x r n hx hr

opaque exp_trunc_le (x : E →L[ℝ] E) (r : ℝ) (n : ℕ) (hx : ‖x‖≤r)
    (hr : r≤1/2) (hn : 1≤n) :
    ‖NormedSpace.exp x - trunc x 0 (n-1)‖ ≤ 2*r^n/(n.factorial:ℝ) :=
  exp_trunc_le_general x r n hx (by linarith [show (0:ℝ) ≤ n by positivity]) hn

end
end Metronome.Certified.HalfStep.Concrete
end

/- Horner16 -/
section
namespace Metronome.Certified.HalfStep.Concrete.Rows
noncomputable section

def Tiny (t : ℝ) := ‖t‖≤(1:ℝ)/13000

opaque Tiny.generator {t : ℝ} (ht : Tiny t) : ‖t • L‖≤(1:ℝ)/200 := by
  rw [norm_smul]
  exact (mul_le_mul ht L_norm (norm_nonneg _) (by norm_num)).trans (by norm_num)

def Horner (t : ℝ) (j n : ℕ) (a : Pack) :=
  ‖trunc (t • L) j n-rep a‖≤(1:ℝ)/10^52

opaque Horner.init (t : ℝ) (j : ℕ) : Horner t j 0 iden := by
  simp [Horner,trunc,iden_eq]

opaque generator_symm : symmTest generator=true := by decide +kernel
opaque iden_symm : symmTest iden=true := by decide +kernel
opaque empty_symm : symmTest empty=true := by decide +kernel

opaque Horner.lift {t : ℝ} {j n : ℕ} {a b : Pack} {m : ℤ} {d : ℕ}
    (ht : Tiny t) (hd : 0<d) (hs : ((j+1:ℕ):ℝ)⁻¹ * t = (m:ℝ)/d)
    (h : Horner t (j+1) n a) (ha : symmTest a=true) (hb : symmTest b=true)
    (hm : smallTest generator a iden b m d=true) : Horner t j (n+1) b := by
  have hmul := mulTest_ok hd (small_ok generator_symm ha iden_symm hb hm)
  rw [generator_eq,iden_eq,←hs,←smul_smul,←smul_mul_assoc] at hmul
  let Z := trunc (t • L) (j+1) n
  let c := ((j+1:ℕ):ℝ)⁻¹
  have hc : ‖c‖≤1 := by
    unfold c
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    apply inv_le_one_of_one_le₀
    simp
  have he : ‖c • ((t • L)*(Z-rep a))‖≤(1:ℝ)*((1:ℝ)/200*((1:ℝ)/10^52)) := by
    rw [norm_smul]
    exact mul_le_mul hc ((norm_mul_le _ _).trans
      (mul_le_mul ht.generator h (norm_nonneg _) (by norm_num))) (norm_nonneg _) (by norm_num)
  unfold Horner
  rw [trunc]
  change ‖1+c • ((t • L)*Z)-rep b‖≤_
  rw [show 1+c • ((t • L)*Z)-rep b=c • ((t • L)*(Z-rep a))+
      (c • ((t • L)*rep a)+1-rep b) by rw [mul_sub,smul_sub]; abel]
  exact (norm_add_le _ _).trans ((add_le_add he hmul).trans (by norm_num))

opaque horner_triangle {x y z : Op}
    (hx : ‖x-y‖≤2*((1:ℝ)/200)^16/(Nat.factorial 16:ℝ))
    (hy : ‖y-z‖≤(1:ℝ)/10^52) : ‖x-z‖≤((10^12:ℕ):ℝ)/D := by
  apply le_trans (norm_sub_le_norm_sub_add_norm_sub _ y _)
  refine (add_le_add hx hy).trans ?_
  rw [show Nat.factorial 16=20922789888000 by decide]
  norm_num [D]

opaque Horner.finish_aux {t : ℝ} {a : Pack} {n : ℕ} (ht : Tiny t)
    (hn : (16:ℕ)-1=n) (h : Horner t 0 n a) : Approx a (U t) (10^12) := by
  have he := exp_trunc_le _ (1/200) 16 ht.generator (by norm_num) (by norm_num)
  rw [hn] at he
  unfold Horner at h
  exact @horner_triangle (U t) (trunc (t • L) 0 n) (rep a) he h

opaque Horner.finish {t : ℝ} {a : Pack} (ht : Tiny t) (h : Horner t 0 15 a) :
    Approx a (U t) (10^12) :=
  Horner.finish_aux (n:=15) ht rfl h

opaque symm_sqr {t : ℝ} {a b : Pack} {i m k : ℕ}
    (hx : Approx a (U t) i) (ha : symmTest a=true) (hb : symmTest b=true)
    (hm : normTest a m=true) (hs : smallTest a a empty b 1 1=true)
    (hk : m*i+i*(m+i)+10^6*D≤k*D) : Approx b (U (2*t)) k := by
  apply square_exp (m:=m) empty_eq hx
  simp only [stepTest,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨hm,hm⟩,small_ok ha ha empty_symm hb hs⟩,hk⟩

end
end Metronome.Certified.HalfStep.Concrete.Rows
end

/- Main16 -/
section
namespace Metronome.Certified.HalfStep.Concrete.Rows
noncomputable section
def Fp12 : Pack := rotationRows 100000002139177745046921173389357073506301676317641177588293762863000010000002094792888272626826979891315990687284351986864090677451385200000999999996150009447763275887035691279232705015294944539528528675130000099999999615000944776327588703569127923270501529494453952852867513000009999999961500094477632758870356912792327050152949445395285286751300000999999996150009447763275887035691279232705015294944539528528675130000099999999615000944776327588703569127923270501529494453952852867513000009999999961500094477632758870356912792327050152949445395285286751300001000001868273112266371812139037279323474729475663016238444587343610000099999999429287341968856610158736445005242504582139494114441843913000009999999942928734196885661015873644500524250458213949411444184391300000999999994292873419688566101587364450052425045821394941144418439130000099999999429287341968856610158736445005242504582139494114441843913000009999999942928734196885661015873644500524250458213949411444184391300000999999994292873419688566101587364450052425045821394941144418439130000100000980269328137974866323807208235118686371953345658769254075694
 100000025590474044878015037705541813814290536103018667496221534965000010000016248908067531113687673200288675961924041025093063064573895400000999999968747596778120119961926177759068295881145528057890619107380000099999996874759677812011996192617775906829588114552805789061910738000009999999687475967781201199619261777590682958811455280578906191073800000999999968747596778120119961926177759068295881145528057890619107380000099999996874759677812011996192617775906829588114552805789061910738000009999999687475967781201199619261777590682958811455280578906191073800001000008653874143047015095347209942833657519878636746685089106224100000099999995742453893071925643389802218169311805887355519457700111374000009999999574245389307192564338980221816931180588735551945770011137400000999999957424538930719256433898022181693118058873555194577001113740000099999995742453893071925643389802218169311805887355519457700111374000009999999574245389307192564338980221816931180588735551945770011137400000999999957424538930719256433898022181693118058873555194577001113740000099999808530143611211072018189643413745109359850548349566094244526
 100000128963672775750700550210519894352753740969341725209012020291000010000029749155108095329716419398841253424196197757503690291078265500001000000129000437219570313525448035466673114263905910604728364924670000100000012900043721957031352544803546667311426390591060472836492467000010000001290004372195703135254480354666731142639059106047283649246700001000000129000437219570313525448035466673114263905910604728364924670000100000012900043721957031352544803546667311426390591060472836492467000010000001290004372195703135254480354666731142639059106047283649246700001000000129000437219570313525448035466673114263905910604728364924670000100000019152392121349730989530434889057712314075308471686193841236000010000001915239212134973098953043488905771231407530847168619384123600001000000191523921213497309895304348890577123140753084716861938412360000100000019152392121349730989530434889057712314075308471686193841236000010000001915239212134973098953043488905771231407530847168619384123600001000000191523921213497309895304348890577123140753084716861938412360000100000019152392121349730989530434889057712314075308471686193841236
 100000136030062170140369238637067940829564372926183125567769614574000009999434884788812154752260550778349033628438320128310327005911714100001000001082892592346632689333377050440801320116717889822035766466050000100000108289259234663268933337705044080132011671788982203576646605000010000010828925923466326893333770504408013201167178898220357664660500001000001082892592346632689333377050440801320116717889822035766466050000100000108289259234663268933337705044080132011671788982203576646605000010000010828925923466326893333770504408013201167178898220357664660500001000001082892592346632689333377050440801320116717889822035766466050000100000148561445188855896573012116925037366162660800850862304675615000010000014856144518885589657301211692503736616266080085086230467561500001000001485614451888558965730121169250373661626608008508623046756150000100000148561445188855896573012116925037366162660800850862304675615000010000014856144518885589657301211692503736616266080085086230467561500001000001485614451888558965730121169250373661626608008508623046756150000100000148561445188855896573012116925037366162660800850862304675615
def Gp12 : Pack := rotationRows 100000004688824886891030067969350519677586360629422429757721708282000010000003341882693631272711059274151862902356079504599227201731973700000999999993668673179191731715263341957073082347929235381206932069360000099999999366867317919173171526334195707308234792923538120693206936000009999999936686731791917317152633419570730823479292353812069320693600000999999993668673179191731715263341957073082347929235381206932069360000099999999366867317919173171526334195707308234792923538120693206936000009999999936686731791917317152633419570730823479292353812069320693600001000002539534209503445376171676452015524666849319343434081866958360000099999999113941710716312971985353151618936781825826464300511449278000009999999911394171071631297198535315161893678182582646430051144927800000999999991139417107163129719853531516189367818258264643005114492780000099999999113941710716312971985353151618936781825826464300511449278000009999999911394171071631297198535315161893678182582646430051144927800000999999991139417107163129719853531516189367818258264643005114492780000100000962197369454820201372015297560425847281476186498274740762366
 100000037423316075406591689444998868473565662936964305067427370633000010000014015711986828526025982900724455897357496714094783935178138000000999999970911278365084903217581982242878265796649213537508494945790000099999997091127836508490321758198224287826579664921353750849494579000009999999709112783650849032175819822428782657966492135375084949457900000999999970911278365084903217581982242878265796649213537508494945790000099999997091127836508490321758198224287826579664921353750849494579000009999999709112783650849032175819822428782657966492135375084949457900001000008074226234011571600544033560295876420092318749045525827143270000099999996628643542986962249621408454448149663065158149083896742168000009999999662864354298696224962140845444814966306515814908389674216800000999999966286435429869622496214084544481496630651581490838967421680000099999996628643542986962249621408454448149663065158149083896742168000009999999662864354298696224962140845444814966306515814908389674216800000999999966286435429869622496214084544481496630651581490838967421680000099999742042089910561597803980097448602991212926147343796403253268
 100000121858786120251185105514619177918835657885739498565038536013000009999984975403362776495549526970700218144626282658660878205866908800001000000217465576429045706342081854318052831043377816786797872635980000100000021746557642904570634208185431805283104337781678679787263598000010000002174655764290457063420818543180528310433778167867978726359800001000000217465576429045706342081854318052831043377816786797872635980000100000021746557642904570634208185431805283104337781678679787263598000010000002174655764290457063420818543180528310433778167867978726359800001000000217465576429045706342081854318052831043377816786797872635980000100000030554356056057350501113363674175107255584042050077272978045000010000003055435605605735050111336367417510725558404205007727297804500001000000305543560560573505011133636741751072555840420500772729780450000100000030554356056057350501113363674175107255584042050077272978045000010000003055435605605735050111336367417510725558404205007727297804500001000000305543560560573505011133636741751072555840420500772729780450000100000030554356056057350501113363674175107255584042050077272978045
 99999699863823533856718337789286375350815889947418920649149776799000009999475384264671321169948818527806092793694922913091534818876990000001000001074405475266595504150767047911903156167088736557491459552590000100000107440547526659550415076704791190315616708873655749145955259000010000010744054752665955041507670479119031561670887365574914595525900001000001074405475266595504150767047911903156167088736557491459552590000100000107440547526659550415076704791190315616708873655749145955259000010000010744054752665955041507670479119031561670887365574914595525900001000001074405475266595504150767047911903156167088736557491459552590000100000128143652451003666523272235195025347268541386009453121628691000010000012814365245100366652327223519502534726854138600945312162869100001000001281436524510036665232722351950253472685413860094531216286910000100000128143652451003666523272235195025347268541386009453121628691000010000012814365245100366652327223519502534726854138600945312162869100001000001281436524510036665232722351950253472685413860094531216286910000100000128143652451003666523272235195025347268541386009453121628691
def X0 : ℕ := 99999400184517235856050641046804808597753531463466613874543066928000010000003366623629702928619131702695079461798390109400357058077541800001000001553373592505465845927615558926256849146449359210421046322880000100000030540007111990881569950463207221248891494422740194061987917000009999979594830169523034542515492430310500047211613291394101465049300000999998784326126476668196491130088740204511012160415224117731909560000099999927130410469298007522080132131818945876451905065557971506370000010000012071840881027579213072239697635387997972305331546902449436700001000001374147633184967268200305570061240797132882706933602955983480000099999869006508526594852013382694344269233568276431973153539737725000009999978633743290647328197821579939076090171384452944569656100460200000999998851568111557541087564045600308628526795014984329532782725150000100000061573937108258997422782622162828907010597042445888445516027000010000018582078367107611429618934467659982855285857601453429238061400001000001913509535385787514025952143912144212973135664410267425897030000099999999999999999999999999999999935275100565156000784717821210439
def Y0 : ℕ := 99999581438943095719116887509001986766876893759894603718719068649000009999991369837454580629098788237452707894972672257920146479018377700001000001537605282968756237779333866558696607408187751732233581110230000100000060849117336320702872281992132471559165953140979268795965498000009999983860304840869582347937480527591107486231095423262041899425800000999998772142585562117695132089290940654747232737855383217850191590000099999896248373026499354319722088316716182992814072277485345635699000010000006334668349238154897135074941202448575413409657797762886205900001000003008832430373633459636817804178662394483912491766605972227100000099999900584561479958813172876189295131061908526814835499004030625000009999979613582136523272517311900373046832384455665905329553359052100000999998491433692146598092133991911478278867313568151072187279653330000100000037622428646441865551191390293500535125609678812556785585466000010000016860553793371705104337484920969320689390368086358783785678700001000002102718063844226779514450918459682842407840023977364128862090000100000044872851614051439095439883395515371700944918825527750839028
def V0 : ℕ := 100000599815482764143949358953195191402246468536533386125456933072000009999996633376370297071380868297304920538201609890599642941922458200001000001215673873523331803508869911259795488987839584775882268090440000100000072869589530701992477919867868181054123548094934442028493630000009999987928159118972420786927760302364612002027694668453097550563300000999998625852366815032731799694429938759202867117293066397044016520000099999844662640749453415407238444107374315085355064078957895367712000009999996945999288800911843004953679277875110850557725980593801208300001000002040516983047696545748450756968949995278838670860589853495070000099999938426062891741002577217377837171092989402957554111554483973000009999981417921632892388570381065532340017144714142398546570761938600000999998086490464614212485974047856087855787026864335589732574102970000100000000000000000000000000000000064724899434843999215282178789561000010000013099349147340514798661730565573076643172356802684646026227500001000002136625670935267180217842006092390982861554705543034389953980000100000114843188844245891243595439969137147320498501567046721727485

end
end Metronome.Certified.HalfStep.Concrete.Rows
end

/- Col16 -/
section
namespace Metronome.Certified.HalfStep.Concrete.Rows
noncomputable section

def col (a : ℕ) : Pack := fun i => a / radix^i.val % radix
def val (a : ℕ) : E := unpack (fun i => mat (col a) i 0)
def Z : ℕ := empty 0
def J : ℕ := Z+D

opaque val_coord (a : ℕ) (i : Idx) : coord (val a) i=mat (col a) i 0 :=
  congrFun (coord_unpack _) i

def vecTest (a : ℕ) (r : ℕ) : Bool :=
  (List.finRange 16).all fun i => decide ((entry (col a) i 0).natAbs ≤ r)

opaque vecTest_ok {a r : ℕ} (h : vecTest a r=true) : ‖val a‖≤(r:ℝ)/D := by
  apply norm_le_coord
  intro i
  rw [val_coord,mat,abs_div,abs_of_pos Dpos]
  apply div_le_div_of_nonneg_right _ Dpos.le
  have h₁ : (entry (col a) i 0).natAbs ≤ r := of_decide_eq_true
    (List.all_eq_true.mp h i (List.mem_finRange i))
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  exact Nat.cast_le.mpr h₁

def colTest (a : Pack) (b c e : ℕ) : Bool :=
  (List.finRange 16).all fun i =>
    decide ((delta a (col b) (col c) (col e) 1 1 i 0).natAbs ≤ 1000000*D)

opaque colTest_ok {a : Pack} {b c e : ℕ} (h : colTest a b c e=true) :
    ‖rep a (val b)+val c-val e‖≤(1:ℝ)/10^54 := by
  apply norm_le_coord
  intro i
  have h₁ : (delta a (col b) (col c) (col e) 1 1 i 0).natAbs ≤ 1000000*D :=
    of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))
  have h₂ : |(delta a (col b) (col c) (col e) 1 1 i 0:ℝ)| ≤ (1000000:ℝ)*D := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact_mod_cast h₁
  have h₃ := delta_eq a (col b) (col c) (col e) 1 1 (by decide) i 0
  simp only [Int.cast_one,Nat.cast_one,div_one,one_mul] at h₃
  rw [coord_sub,coord_add,rep,op_coord]
  simp only [val_coord]
  rw [h₃,abs_div,abs_of_pos (pow_pos Dpos 2)]
  exact (div_le_div_of_nonneg_right h₂ (pow_nonneg Dpos.le 2)).trans (by norm_num [D])

def vaddTest (a b c : ℕ) : Bool :=
  (List.finRange 16).all fun i =>
    decide (entry (col a) i 0 + entry (col b) i 0=entry (col c) i 0)

opaque vaddTest_ok {a b c : ℕ} (h : vaddTest a b c=true) : val a+val b=val c := by
  apply inj
  funext i
  have he : entry (col a) i 0 + entry (col b) i 0=entry (col c) i 0 :=
    of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))
  rw [coord_add,val_coord,val_coord,val_coord,mat,mat,mat,←add_div,←Int.cast_add,he]

opaque val_zero : val Z=0 := by
  apply norm_le_zero_iff.mp
  simpa using vecTest_ok (show vecTest Z 0=true by decide +kernel)

opaque val_one : val J=e0 := by
  have h : (List.finRange 16).all (fun i =>
    decide (entry (col J) i 0=if i=0 then (D:ℤ) else 0))=true := by decide +kernel
  apply inj; funext i
  have he : entry (col J) i 0=if i=0 then (D:ℤ) else 0 :=
    of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))
  have hc (j : Idx) : coord e0 j = if j=0 then (1:ℝ) else 0 := by
    fin_cases j <;> rfl
  rw [val_coord,mat,he,hc]
  by_cases hi : i=0 <;> simp [hi,D]

end
end Metronome.Certified.HalfStep.Concrete.Rows
end

/- Shots16 -/
section
namespace Metronome.Certified.HalfStep.Concrete.Rows
noncomputable section
def T : ℝ := 48024190253336862647929246825/10^29
def ε : ℝ := 1/10^28
def lo := T-ε
def hi := T+ε
opaque ordered : lo≤hi := by norm_num [lo,hi,T,ε]
opaque perturb {s : ℝ} (h : s∈Set.Icc lo hi) : ‖s-T‖≤ε := by
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith only [show T-ε≤s from h.1,show s≤T+ε from h.2]
def inverse : Pack := ![100000006943171138138665111199821240937454161459316693757379449198000010000008846993648499754335576606082001121467572748776809283918661600001000006764018785944188045305146718412452735019840149497008930560530000100001053903709169869469901780677133509242682670528305513879026073000010000058078740015097905021979644222222719680141294250402262250625600000999999367859750796880144931680425447297051916789200501786191777480000099998991402781745950081980976772213611948311044684313905158111037000009999911381742280398464801741764946169025470883646043814142991954800000999997568413792249967467956916904324521088764180061722670493887540000100001397696391791496288695428827444744576125944863869587936001735000010000047569850024315719290533535129486999050072503313790738431599300000999996471193418927847630814607258629638829986110911994167044107170000099998408948880823103349506744348674501937225669028726925941421935000009999901377360053677008031635702229587072104238506002589094457273400000999999923112104706141360383070813926049856060181062316964157304870000100000545606169308785461193722654171961227477046436899409793973225,
100000006943171138138665111199821240937454161459316693757379449198000010000008846993648499754335576606082001121467572748776809283918661600001000010539037091698694699017806771335092426826705283055138790260730000100000580787400150979050219796442222227196801412942504022622506256000009999993678597507968801449316804254472970519167892005017861917774800000999989914027817459500819809767722136119483110446843139051581110370000099999113817422803984648017417649461690254708836460438141429919548000009999975684137922499674679569169043245210887641800617226704938875400001000006764018785944188045305146718412452735019840149497008930560530000100000475698500243157192905335351294869990500725033137907384315993000009999964711934189278476308146072586296388299861109119941670441071700000999984089488808231033495067443486745019372256690287269259414219350000099999013773600536770080316357022295870721042385060025890944572734000009999999231121047061413603830708139260498560601810623169641573048700001000005456061693087854611937226541719612274770464368994097939732250000100001397696391791496288695428827444744576125944863869587936001735,
100000006943171138138665111199821240937454161459316693757379449198000010000008846993648499754335576606082001121467572748776809283918661600001000005807874001509790502197964422222271968014129425040226225062560000099999936785975079688014493168042544729705191678920050178619177748000009999899140278174595008198097677221361194831104468431390515811103700000999991138174228039846480174176494616902547088364604381414299195480000099999756841379224996746795691690432452108876418006172267049388754000010000067640187859441880453051467184124527350198401494970089305605300001000010539037091698694699017806771335092426826705283055138790260730000099999647119341892784763081460725862963882998611091199416704410717000009999840894888082310334950674434867450193722566902872692594142193500000999990137736005367700803163570222958707210423850600258909445727340000099999992311210470614136038307081392604985606018106231696415730487000010000054560616930878546119372265417196122747704643689940979397322500001000013976963917914962886954288274447445761259448638695879360017350000100000475698500243157192905335351294869990500725033137907384315993,
100000006943171138138665111199821240937454161459316693757379449198000010000008846993648499754335576606082001121467572748776809283918661600000999999367859750796880144931680425447297051916789200501786191777480000099998991402781745950081980976772213611948311044684313905158111037000009999911381742280398464801741764946169025470883646043814142991954800000999997568413792249967467956916904324521088764180061722670493887540000100000676401878594418804530514671841245273501984014949700893056053000010000105390370916986946990178067713350924268267052830551387902607300001000005807874001509790502197964422222271968014129425040226225062560000099998408948880823103349506744348674501937225669028726925941421935000009999901377360053677008031635702229587072104238506002589094457273400000999999923112104706141360383070813926049856060181062316964157304870000100000545606169308785461193722654171961227477046436899409793973225000010000139769639179149628869542882744474457612594486386958793600173500001000004756985002431571929053353512948699905007250331379073843159930000099999647119341892784763081460725862963882998611091199416704410717,
100000006943171138138665111199821240937454161459316693757379449198000010000008846993648499754335576606082001121467572748776809283918661600000999989914027817459500819809767722136119483110446843139051581110370000099999113817422803984648017417649461690254708836460438141429919548000009999975684137922499674679569169043245210887641800617226704938875400001000006764018785944188045305146718412452735019840149497008930560530000100001053903709169869469901780677133509242682670528305513879026073000010000058078740015097905021979644222222719680141294250402262250625600000999999367859750796880144931680425447297051916789200501786191777480000099999013773600536770080316357022295870721042385060025890944572734000009999999231121047061413603830708139260498560601810623169641573048700001000005456061693087854611937226541719612274770464368994097939732250000100001397696391791496288695428827444744576125944863869587936001735000010000047569850024315719290533535129486999050072503313790738431599300000999996471193418927847630814607258629638829986110911994167044107170000099998408948880823103349506744348674501937225669028726925941421935,
100000006943171138138665111199821240937454161459316693757379449198000010000008846993648499754335576606082001121467572748776809283918661600000999991138174228039846480174176494616902547088364604381414299195480000099999756841379224996746795691690432452108876418006172267049388754000010000067640187859441880453051467184124527350198401494970089305605300001000010539037091698694699017806771335092426826705283055138790260730000100000580787400150979050219796442222227196801412942504022622506256000009999993678597507968801449316804254472970519167892005017861917774800000999989914027817459500819809767722136119483110446843139051581110370000099999992311210470614136038307081392604985606018106231696415730487000010000054560616930878546119372265417196122747704643689940979397322500001000013976963917914962886954288274447445761259448638695879360017350000100000475698500243157192905335351294869990500725033137907384315993000009999964711934189278476308146072586296388299861109119941670441071700000999984089488808231033495067443486745019372256690287269259414219350000099999013773600536770080316357022295870721042385060025890944572734,
100000006943171138138665111199821240937454161459316693757379449198000010000008846993648499754335576606082001121467572748776809283918661600000999997568413792249967467956916904324521088764180061722670493887540000100000676401878594418804530514671841245273501984014949700893056053000010000105390370916986946990178067713350924268267052830551387902607300001000005807874001509790502197964422222271968014129425040226225062560000099999936785975079688014493168042544729705191678920050178619177748000009999899140278174595008198097677221361194831104468431390515811103700000999991138174228039846480174176494616902547088364604381414299195480000100000545606169308785461193722654171961227477046436899409793973225000010000139769639179149628869542882744474457612594486386958793600173500001000004756985002431571929053353512948699905007250331379073843159930000099999647119341892784763081460725862963882998611091199416704410717000009999840894888082310334950674434867450193722566902872692594142193500000999990137736005367700803163570222958707210423850600258909445727340000099999992311210470614136038307081392604985606018106231696415730487,
100000083980299298975524651004127465589902552021384669432579539061000009999984286269848922934533333233259525407567028639154689091233557400001000009945490469464582171999771843526501992989781167589635559566360000099999846050057052848722187124105027417232165346378013795212688883000009999930134068411381054417244002054228035219198698755619928669549600000999984495710780869037520337006831603169013848853385560149257038190000099999621625713800813242350628118980356339329981911296744005494644000010000052671453909983655845071365172824362005493989182800771356729100001000006941951240854006243391647999251427494254192950552457201285050000099999328087758591603214174247261513176038621722088148959366591502000009999895058592801615254880298125622091206944103557479314638062148200000999994237022370350429684849654911321941153222931605946376371412990000100000067703662106334004211593890809691606932027183048481640469807000010000101308685544007193672378516114080936381266141878475510153651800001000008906722143820373706873442838927310574148696426605188297280070000100000247648257961025271909070242921969203247288096926393210258801,
100000083980299298975524651004127465589902552021384669432579539061000009999984286269848922934533333233259525407567028639154689091233557400000999998460500570528487221871241050274172321653463780137952126888830000099999301340684113810544172440020542280352191986987556199286695496000009999844957107808690375203370068316031690138488533855601492570381900000999996216257138008132423506281189803563393299819112967440054946440000100000526714539099836558450713651728243620054939891828007713567291000010000069419512408540062433916479992514274942541929505524572012850500001000009945490469464582171999771843526501992989781167589635559566360000099998950585928016152548802981256220912069441035574793146380621482000009999942370223703504296848496549113219411532229316059463763714129900001000000677036621063340042115938908096916069320271830484816404698070000100001013086855440071936723785161140809363812661418784755101536518000010000089067221438203737068734428389273105741486964266051882972800700001000002476482579610252719090702429219692032472880969263932102588010000099999328087758591603214174247261513176038621722088148959366591502,
100000083980299298975524651004127465589902552021384669432579539061000009999984286269848922934533333233259525407567028639154689091233557400000999993013406841138105441724400205422803521919869875561992866954960000099998449571078086903752033700683160316901384885338556014925703819000009999962162571380081324235062811898035633932998191129674400549464400001000005267145390998365584507136517282436200549398918280077135672910000100000694195124085400624339164799925142749425419295055245720128505000010000099454904694645821719997718435265019929897811675896355595663600000999998460500570528487221871241050274172321653463780137952126888830000099999423702237035042968484965491132194115322293160594637637141299000010000006770366210633400421159389080969160693202718304848164046980700001000010130868554400719367237851611408093638126614187847551015365180000100000890672214382037370687344283892731057414869642660518829728007000010000024764825796102527190907024292196920324728809692639321025880100000999993280877585916032141742472615131760386217220881489593665915020000099998950585928016152548802981256220912069441035574793146380621482,
100000083980299298975524651004127465589902552021384669432579539061000009999984286269848922934533333233259525407567028639154689091233557400000999984495710780869037520337006831603169013848853385560149257038190000099999621625713800813242350628118980356339329981911296744005494644000010000052671453909983655845071365172824362005493989182800771356729100001000006941951240854006243391647999251427494254192950552457201285050000100000994549046946458217199977184352650199298978116758963555956636000009999984605005705284872218712410502741723216534637801379521268888300000999993013406841138105441724400205422803521919869875561992866954960000100000067703662106334004211593890809691606932027183048481640469807000010000101308685544007193672378516114080936381266141878475510153651800001000008906722143820373706873442838927310574148696426605188297280070000100000247648257961025271909070242921969203247288096926393210258801000009999932808775859160321417424726151317603862172208814895936659150200000999989505859280161525488029812562209120694410355747931463806214820000099999423702237035042968484965491132194115322293160594637637141299,
100000083980299298975524651004127465589902552021384669432579539061000009999984286269848922934533333233259525407567028639154689091233557400000999996216257138008132423506281189803563393299819112967440054946440000100000526714539099836558450713651728243620054939891828007713567291000010000069419512408540062433916479992514274942541929505524572012850500001000009945490469464582171999771843526501992989781167589635559566360000099999846050057052848722187124105027417232165346378013795212688883000009999930134068411381054417244002054228035219198698755619928669549600000999984495710780869037520337006831603169013848853385560149257038190000100001013086855440071936723785161140809363812661418784755101536518000010000089067221438203737068734428389273105741486964266051882972800700001000002476482579610252719090702429219692032472880969263932102588010000099999328087758591603214174247261513176038621722088148959366591502000009999895058592801615254880298125622091206944103557479314638062148200000999994237022370350429684849654911321941153222931605946376371412990000100000067703662106334004211593890809691606932027183048481640469807,
100000083980299298975524651004127465589902552021384669432579539061000009999984286269848922934533333233259525407567028639154689091233557400001000005267145390998365584507136517282436200549398918280077135672910000100000694195124085400624339164799925142749425419295055245720128505000010000099454904694645821719997718435265019929897811675896355595663600000999998460500570528487221871241050274172321653463780137952126888830000099999301340684113810544172440020542280352191986987556199286695496000009999844957107808690375203370068316031690138488533855601492570381900000999996216257138008132423506281189803563393299819112967440054946440000100000890672214382037370687344283892731057414869642660518829728007000010000024764825796102527190907024292196920324728809692639321025880100000999993280877585916032141742472615131760386217220881489593665915020000099998950585928016152548802981256220912069441035574793146380621482000009999942370223703504296848496549113219411532229316059463763714129900001000000677036621063340042115938908096916069320271830484816404698070000100001013086855440071936723785161140809363812661418784755101536518,
100000083980299298975524651004127465589902552021384669432579539061000009999984286269848922934533333233259525407567028639154689091233557400001000006941951240854006243391647999251427494254192950552457201285050000100000994549046946458217199977184352650199298978116758963555956636000009999984605005705284872218712410502741723216534637801379521268888300000999993013406841138105441724400205422803521919869875561992866954960000099998449571078086903752033700683160316901384885338556014925703819000009999962162571380081324235062811898035633932998191129674400549464400001000005267145390998365584507136517282436200549398918280077135672910000100000247648257961025271909070242921969203247288096926393210258801000009999932808775859160321417424726151317603862172208814895936659150200000999989505859280161525488029812562209120694410355747931463806214820000099999423702237035042968484965491132194115322293160594637637141299000010000006770366210633400421159389080969160693202718304848164046980700001000010130868554400719367237851611408093638126614187847551015365180000100000890672214382037370687344283892731057414869642660518829728007,
99999940328140574032171297061118151432197767184179160912024780541000009999665026311099110790705918677611856315715931730500711169282769900001000000525690702245826389161094520119650008598367566274185159694170000100000052569070224582638916109452011965000859836756627418515969417000010000005256907022458263891610945201196500085983675662741851596941700001000000525690702245826389161094520119650008598367566274185159694170000100000052569070224582638916109452011965000859836756627418515969417000010000005256907022458263891610945201196500085983675662741851596941700001000000525690702245826389161094520119650008598367566274185159694170000100000080886799071997753925271827035438824846379417387970595827763000010000008088679907199775392527182703543882484637941738797059582776300001000000808867990719977539252718270354388248463794173879705958277630000100000080886799071997753925271827035438824846379417387970595827763000010000008088679907199775392527182703543882484637941738797059582776300001000000808867990719977539252718270354388248463794173879705958277630000100000080886799071997753925271827035438824846379417387970595827763,
99996741362430719229866695459191448080144258075847536821485580043000010000318847619048426858726953453653309454845654898853984274633203000000999999946857651003749947938427066305496320712222378936936105947060000099999994685765100374994793842706630549632071222237893693610594706000009999999468576510037499479384270663054963207122223789369361059470600000999999946857651003749947938427066305496320712222378936936105947060000099999994685765100374994793842706630549632071222237893693610594706000009999999468576510037499479384270663054963207122223789369361059470600000999999946857651003749947938427066305496320712222378936936105947060000099999856331610047295401447618132658518012041404700842871691278239000009999985633161004729540144761813265851801204140470084287169127823900000999998563316100472954014476181326585180120414047008428716912782390000099999856331610047295401447618132658518012041404700842871691278239000009999985633161004729540144761813265851801204140470084287169127823900000999998563316100472954014476181326585180120414047008428716912782390000099999856331610047295401447618132658518012041404700842871691278239]
def system : Pack := ![99999986603850180895040224891652074588885099635654288002769532255000009999995586337343105526004880013270368869600937824860001954363161400001000000009271026724697379042985623465403882529150451366159545010820000100000000927102672469737904298562346540388252915045136615954501082000010000000092710267246973790429856234654038825291504513661595450108200001000000009271026724697379042985623465403882529150451366159545010820000100000000927102672469737904298562346540388252915045136615954501082000010000000092710267246973790429856234654038825291504513661595450108200000999995995143856427137126024119359426289599921927134886971916403090000100000001025071096704638855982520491212987503370414832815101796558000010000000102507109670463885598252049121298750337041483281510179655800000999990010250710967046388559825204912129875033704148328151017965580000100000001025071096704638855982520491212987503370414832815101796558000010000000102507109670463885598252049121298750337041483281510179655800001000000010250710967046388559825204912129875033704148328151017965580000099999104056019410443701562408182620208351280732022760209764097122,
99999986603850180895040224891652074588885099635654288002769532255000009999995586337343105526004880013270368869600937824860001954363161400001000000009271026724697379042985623465403882529150451366159545010820000100000000927102672469737904298562346540388252915045136615954501082000010000000092710267246973790429856234654038825291504513661595450108200001000000009271026724697379042985623465403882529150451366159545010820000100000000927102672469737904298562346540388252915045136615954501082000009999959951438564271371260241193594262895999219271348869719164030900001000000009271026724697379042985623465403882529150451366159545010820000100000001025071096704638855982520491212987503370414832815101796558000009999900102507109670463885598252049121298750337041483281510179655800001000000010250710967046388559825204912129875033704148328151017965580000100000001025071096704638855982520491212987503370414832815101796558000010000000102507109670463885598252049121298750337041483281510179655800000999991040560194104437015624081826202083512807320227602097640971220000100000001025071096704638855982520491212987503370414832815101796558,
99999986603850180895040224891652074588885099635654288002769532255000009999995586337343105526004880013270368869600937824860001954363161400001000000009271026724697379042985623465403882529150451366159545010820000100000000927102672469737904298562346540388252915045136615954501082000010000000092710267246973790429856234654038825291504513661595450108200001000000009271026724697379042985623465403882529150451366159545010820000099999599514385642713712602411935942628959992192713488697191640309000010000000092710267246973790429856234654038825291504513661595450108200001000000009271026724697379042985623465403882529150451366159545010820000099999001025071096704638855982520491212987503370414832815101796558000010000000102507109670463885598252049121298750337041483281510179655800001000000010250710967046388559825204912129875033704148328151017965580000100000001025071096704638855982520491212987503370414832815101796558000009999910405601941044370156240818262020835128073202276020976409712200001000000010250710967046388559825204912129875033704148328151017965580000100000001025071096704638855982520491212987503370414832815101796558,
99999986603850180895040224891652074588885099635654288002769532255000009999995586337343105526004880013270368869600937824860001954363161400001000000009271026724697379042985623465403882529150451366159545010820000100000000927102672469737904298562346540388252915045136615954501082000010000000092710267246973790429856234654038825291504513661595450108200000999995995143856427137126024119359426289599921927134886971916403090000100000000927102672469737904298562346540388252915045136615954501082000010000000092710267246973790429856234654038825291504513661595450108200001000000009271026724697379042985623465403882529150451366159545010820000100000001025071096704638855982520491212987503370414832815101796558000010000000102507109670463885598252049121298750337041483281510179655800001000000010250710967046388559825204912129875033704148328151017965580000099999104056019410443701562408182620208351280732022760209764097122000010000000102507109670463885598252049121298750337041483281510179655800001000000010250710967046388559825204912129875033704148328151017965580000099999001025071096704638855982520491212987503370414832815101796558,
99999986603850180895040224891652074588885099635654288002769532255000009999995586337343105526004880013270368869600937824860001954363161400001000000009271026724697379042985623465403882529150451366159545010820000100000000927102672469737904298562346540388252915045136615954501082000009999959951438564271371260241193594262895999219271348869719164030900001000000009271026724697379042985623465403882529150451366159545010820000100000000927102672469737904298562346540388252915045136615954501082000010000000092710267246973790429856234654038825291504513661595450108200001000000009271026724697379042985623465403882529150451366159545010820000100000001025071096704638855982520491212987503370414832815101796558000010000000102507109670463885598252049121298750337041483281510179655800000999991040560194104437015624081826202083512807320227602097640971220000100000001025071096704638855982520491212987503370414832815101796558000010000000102507109670463885598252049121298750337041483281510179655800000999990010250710967046388559825204912129875033704148328151017965580000100000001025071096704638855982520491212987503370414832815101796558,
99999986603850180895040224891652074588885099635654288002769532255000009999995586337343105526004880013270368869600937824860001954363161400001000000009271026724697379042985623465403882529150451366159545010820000099999599514385642713712602411935942628959992192713488697191640309000010000000092710267246973790429856234654038825291504513661595450108200001000000009271026724697379042985623465403882529150451366159545010820000100000000927102672469737904298562346540388252915045136615954501082000010000000092710267246973790429856234654038825291504513661595450108200001000000009271026724697379042985623465403882529150451366159545010820000100000001025071096704638855982520491212987503370414832815101796558000009999910405601941044370156240818262020835128073202276020976409712200001000000010250710967046388559825204912129875033704148328151017965580000100000001025071096704638855982520491212987503370414832815101796558000009999900102507109670463885598252049121298750337041483281510179655800001000000010250710967046388559825204912129875033704148328151017965580000100000001025071096704638855982520491212987503370414832815101796558,
99999986603850180895040224891652074588885099635654288002769532255000009999995586337343105526004880013270368869600937824860001954363161400000999995995143856427137126024119359426289599921927134886971916403090000100000000927102672469737904298562346540388252915045136615954501082000010000000092710267246973790429856234654038825291504513661595450108200001000000009271026724697379042985623465403882529150451366159545010820000100000000927102672469737904298562346540388252915045136615954501082000010000000092710267246973790429856234654038825291504513661595450108200001000000009271026724697379042985623465403882529150451366159545010820000099999104056019410443701562408182620208351280732022760209764097122000010000000102507109670463885598252049121298750337041483281510179655800001000000010250710967046388559825204912129875033704148328151017965580000099999001025071096704638855982520491212987503370414832815101796558000010000000102507109670463885598252049121298750337041483281510179655800001000000010250710967046388559825204912129875033704148328151017965580000100000001025071096704638855982520491212987503370414832815101796558,
99999957213525266610894162066950449089774662231930483711715376199000010000004725531424444719396433862108903775284987886592922601106049900000999999996587183918894156454432924360481073599091786206302260491570000099999999658718391889415645443292436048107359909178620630226049157000009999899965871839188941564544329243604810735990917862063022604915700000999999996587183918894156454432924360481073599091786206302260491570000099999999658718391889415645443292436048107359909178620630226049157000009999999965871839188941564544329243604810735990917862063022604915700000999993435372969234820935330009304073903280937041855367761460661850000099999997722745491974627982434619908058533094231272979691873754332000009999999772274549197462798243461990805853309423127297969187375433200000999999977227454919746279824346199080585330942312729796918737543320000099999997722745491974627982434619908058533094231272979691873754332000009999999772274549197462798243461990805853309423127297969187375433200000999999977227454919746279824346199080585330942312729796918737543320000100000399135462521730653284321246311969961354953604627610636615105,
99999957213525266610894162066950449089774662231930483711715376199000010000004725531424444719396433862108903775284987886592922601106049900000999999996587183918894156454432924360481073599091786206302260491570000099998999658718391889415645443292436048107359909178620630226049157000009999999965871839188941564544329243604810735990917862063022604915700000999999996587183918894156454432924360481073599091786206302260491570000099999999658718391889415645443292436048107359909178620630226049157000009999934353729692348209353300093040739032809370418553677614606618500000999999996587183918894156454432924360481073599091786206302260491570000099999997722745491974627982434619908058533094231272979691873754332000009999999772274549197462798243461990805853309423127297969187375433200000999999977227454919746279824346199080585330942312729796918737543320000099999997722745491974627982434619908058533094231272979691873754332000009999999772274549197462798243461990805853309423127297969187375433200001000003991354625217306532843212463119699613549536046276106366151050000099999997722745491974627982434619908058533094231272979691873754332,
99999957213525266610894162066950449089774662231930483711715376199000010000004725531424444719396433862108903775284987886592922601106049900000999989996587183918894156454432924360481073599091786206302260491570000099999999658718391889415645443292436048107359909178620630226049157000009999999965871839188941564544329243604810735990917862063022604915700000999999996587183918894156454432924360481073599091786206302260491570000099999343537296923482093533000930407390328093704185536776146066185000009999999965871839188941564544329243604810735990917862063022604915700000999999996587183918894156454432924360481073599091786206302260491570000099999997722745491974627982434619908058533094231272979691873754332000009999999772274549197462798243461990805853309423127297969187375433200000999999977227454919746279824346199080585330942312729796918737543320000099999997722745491974627982434619908058533094231272979691873754332000010000039913546252173065328432124631196996135495360462761063661510500000999999977227454919746279824346199080585330942312729796918737543320000099999997722745491974627982434619908058533094231272979691873754332,
99999957213525266610894162066950449089774662231930483711715376199000010000004725531424444719396433862108903775284987886592922601106049900000999999996587183918894156454432924360481073599091786206302260491570000099999999658718391889415645443292436048107359909178620630226049157000009999999965871839188941564544329243604810735990917862063022604915700000999993435372969234820935330009304073903280937041855367761460661850000099999999658718391889415645443292436048107359909178620630226049157000009999999965871839188941564544329243604810735990917862063022604915700000999989996587183918894156454432924360481073599091786206302260491570000099999997722745491974627982434619908058533094231272979691873754332000009999999772274549197462798243461990805853309423127297969187375433200000999999977227454919746279824346199080585330942312729796918737543320000100000399135462521730653284321246311969961354953604627610636615105000009999999772274549197462798243461990805853309423127297969187375433200000999999977227454919746279824346199080585330942312729796918737543320000099999997722745491974627982434619908058533094231272979691873754332,
99999957213525266610894162066950449089774662231930483711715376199000010000004725531424444719396433862108903775284987886592922601106049900000999999996587183918894156454432924360481073599091786206302260491570000099999999658718391889415645443292436048107359909178620630226049157000009999934353729692348209353300093040739032809370418553677614606618500000999999996587183918894156454432924360481073599091786206302260491570000099999999658718391889415645443292436048107359909178620630226049157000009999899965871839188941564544329243604810735990917862063022604915700000999999996587183918894156454432924360481073599091786206302260491570000099999997722745491974627982434619908058533094231272979691873754332000009999999772274549197462798243461990805853309423127297969187375433200001000003991354625217306532843212463119699613549536046276106366151050000099999997722745491974627982434619908058533094231272979691873754332000009999999772274549197462798243461990805853309423127297969187375433200000999999977227454919746279824346199080585330942312729796918737543320000099999997722745491974627982434619908058533094231272979691873754332,
99999957213525266610894162066950449089774662231930483711715376199000010000004725531424444719396433862108903775284987886592922601106049900000999999996587183918894156454432924360481073599091786206302260491570000099999343537296923482093533000930407390328093704185536776146066185000009999999965871839188941564544329243604810735990917862063022604915700000999999996587183918894156454432924360481073599091786206302260491570000099998999658718391889415645443292436048107359909178620630226049157000009999999965871839188941564544329243604810735990917862063022604915700000999999996587183918894156454432924360481073599091786206302260491570000099999997722745491974627982434619908058533094231272979691873754332000010000039913546252173065328432124631196996135495360462761063661510500000999999977227454919746279824346199080585330942312729796918737543320000099999997722745491974627982434619908058533094231272979691873754332000009999999772274549197462798243461990805853309423127297969187375433200000999999977227454919746279824346199080585330942312729796918737543320000099999997722745491974627982434619908058533094231272979691873754332,
99999957213525266610894162066950449089774662231930483711715376199000010000004725531424444719396433862108903775284987886592922601106049900000999993435372969234820935330009304073903280937041855367761460661850000099999999658718391889415645443292436048107359909178620630226049157000009999999965871839188941564544329243604810735990917862063022604915700000999989996587183918894156454432924360481073599091786206302260491570000099999999658718391889415645443292436048107359909178620630226049157000009999999965871839188941564544329243604810735990917862063022604915700000999999996587183918894156454432924360481073599091786206302260491570000100000399135462521730653284321246311969961354953604627610636615105000009999999772274549197462798243461990805853309423127297969187375433200000999999977227454919746279824346199080585330942312729796918737543320000099999997722745491974627982434619908058533094231272979691873754332000009999999772274549197462798243461990805853309423127297969187375433200000999999977227454919746279824346199080585330942312729796918737543320000099999997722745491974627982434619908058533094231272979691873754332,
99999998446751969280903021964921393312939184684097628284383247588000009999970412404165535901448226250973328561930261958633996261888452500000999999646929560803900501902944777582859728633420505359800896329460000099999964692956080390050190294477758285972863342050535980089632946000009999996469295608039005019029447775828597286334205053598008963294600000999999646929560803900501902944777582859728633420505359800896329460000099999964692956080390050190294477758285972863342050535980089632946000009999996469295608039005019029447775828597286334205053598008963294600000999999646929560803900501902944777582859728633420505359800896329460000099999959646512851250523473188692757658236351431541577160725606047000009999995964651285125052347318869275765823635143154157716072560604700000999999596465128512505234731886927576582363514315415771607256060470000099999959646512851250523473188692757658236351431541577160725606047000009999995964651285125052347318869275765823635143154157716072560604700000999999596465128512505234731886927576582363514315415771607256060470000099999959646512851250523473188692757658236351431541577160725606047,
99999696226226837188672667429864122165129547959715525833033424837000009999972357648136403803648085740361078285858690452150546450891092900000999999855694280939186984479115934693589464862222337440504231020920000099999985569428093918698447911593469358946486222233744050423102092000009999998556942809391869844791159346935894648622223374405042310209200000999999855694280939186984479115934693589464862222337440504231020920000099999985569428093918698447911593469358946486222233744050423102092000009999998556942809391869844791159346935894648622223374405042310209200000999999855694280939186984479115934693589464862222337440504231020920000100000043204858737780291624538167852834516891317820278149495826742000010000004320485873778029162453816785283451689131782027814949582674200001000000432048587377802916245381678528345168913178202781494958267420000100000043204858737780291624538167852834516891317820278149495826742000010000004320485873778029162453816785283451689131782027814949582674200001000000432048587377802916245381678528345168913178202781494958267420000100000043204858737780291624538167852834516891317820278149495826742]
def Glo : Pack := rotationRows 100000004688824886891030067969350515935254753088763260813221821435000010000003341882693631272711059274150461331157396651996628911659528100000999999993668673179191731715263341959981954511420745059448733845070000099999999366867317919173171526334195998195451142074505944873384507000009999999936686731791917317152633419599819545114207450594487338450700000999999993668673179191731715263341959981954511420745059448733845070000099999999366867317919173171526334195998195451142074505944873384507000009999999936686731791917317152633419599819545114207450594487338450700001000002539534209503445376171676451208102043448162183379678510928770000099999999113941710716312971985353151956072427527130239338370603833000009999999911394171071631297198535315195607242752713023933837060383300000999999991139417107163129719853531519560724275271302393383706038330000099999999113941710716312971985353151956072427527130239338370603833000009999999911394171071631297198535315195607242752713023933837060383300000999999991139417107163129719853531519560724275271302393383706038330000100000962197369454820201372015297586221638290420026717876731017506
 100000037423316075406591689444998856088160572079649607393676319841000010000014015711986828526025982900730161971493395953743865959035959800000999999970911278365084903217581982234722457579740077511087107383930000099999997091127836508490321758198223472245757974007751108710738393000009999999709112783650849032175819822347224575797400775110871073839300000999999970911278365084903217581982234722457579740077511087107383930000099999997091127836508490321758198223472245757974007751108710738393000009999999709112783650849032175819822347224575797400775110871073839300001000008074226234011571600544033561028506062846624179304332845270440000099999996628643542986962249621408452526955550744795852950566890933000009999999662864354298696224962140845252695555074479585295056689093300000999999966286435429869622496214084525269555507447958529505668909330000099999996628643542986962249621408452526955550744795852950566890933000009999999662864354298696224962140845252695555074479585295056689093300000999999966286435429869622496214084525269555507447958529505668909330000099999742042089910561597803980097527714946657070652020927589182563
 100000121858786120251185105514619207932453304500067664786109898477000009999984975403362776495549526970752679718159150541665996353086299500001000000217465576429045706342081854210612283516718266371721167844790000100000021746557642904570634208185421061228351671826637172116784479000010000002174655764290457063420818542106122835167182663717211678447900001000000217465576429045706342081854210612283516718266371721167844790000100000021746557642904570634208185421061228351671826637172116784479000010000002174655764290457063420818542106122835167182663717211678447900001000000217465576429045706342081854210612283516718266371721167844790000100000030554356056057350501113363661360742010483675397750049458542000010000003055435605605735050111336366136074201048367539775004945854200001000000305543560560573505011133636613607420104836753977500494585420000100000030554356056057350501113363661360742010483675397750049458542000010000003055435605605735050111336366136074201048367539775004945854200001000000305543560560573505011133636613607420104836753977500494585420000100000030554356056057350501113363661360742010483675397750049458542
 99999699863823533856718337789286858540785300213441507445502892598000009999475384264671321169948818527661102612980478086966186902103610500001000001074405475266595504150767048096778427742557645069575961700930000100000107440547526659550415076704809677842774255764506957596170093000010000010744054752665955041507670480967784277425576450695759617009300001000001074405475266595504150767048096778427742557645069575961700930000100000107440547526659550415076704809677842774255764506957596170093000010000010744054752665955041507670480967784277425576450695759617009300001000001074405475266595504150767048096778427742557645069575961700930000100000128143652451003666523272235247195167939620148515345911185918000010000012814365245100366652327223524719516793962014851534591118591800001000001281436524510036665232722352471951679396201485153459111859180000100000128143652451003666523272235247195167939620148515345911185918000010000012814365245100366652327223524719516793962014851534591118591800001000001281436524510036665232722352471951679396201485153459111859180000100000128143652451003666523272235247195167939620148515345911185918
def Ghi : Pack := rotationRows 100000004688824886891030067969350523419917968170081598702221595130000010000003341882693631272711059274153264473554762357201825491804419200000999999993668673179191731715263341954164210184437725702965130293640000099999999366867317919173171526334195416421018443772570296513029364000009999999936686731791917317152633419541642101844377257029651302936400000999999993668673179191731715263341954164210184437725702965130293640000099999999366867317919173171526334195416421018443772570296513029364000009999999936686731791917317152633419541642101844377257029651302936400001000002539534209503445376171676452822947290250476503488485222987940000099999999113941710716312971985353151281801136124522689262652294723000009999999911394171071631297198535315128180113612452268926265229472300000999999991139417107163129719853531512818011361245226892626522947230000099999999113941710716312971985353151281801136124522689262652294723000009999999911394171071631297198535315128180113612452268926265229472300000999999991139417107163129719853531512818011361245226892626522947230000100000962197369454820201372015297534630056272532346278672750507226
 100000037423316075406591689444998880858970753794279002741178421426000010000014015711986828526025982900718749823221597474445701911320316300000999999970911278365084903217581982251034074013558349563929882507640000099999997091127836508490321758198225103407401355834956392988250764000009999999709112783650849032175819822510340740135583495639298825076400000999999970911278365084903217581982251034074013558349563929882507640000099999997091127836508490321758198225103407401355834956392988250764000009999999709112783650849032175819822510340740135583495639298825076400001000008074226234011571600544033559563246777338013318786718809016100000099999996628643542986962249621408456369343775385520445217226593402000009999999662864354298696224962140845636934377538552044521722659340200000999999966286435429869622496214084563693437753855204452172265934020000099999996628643542986962249621408456369343775385520445217226593402000009999999662864354298696224962140845636934377538552044521722659340200000999999966286435429869622496214084563693437753855204452172265934020000099999742042089910561597803980097369491035768781642666665217323972
 100000121858786120251185105514619147905218011271411332343967173548000009999984975403362776495549526970647756571093414775655760058647518000001000000217465576429045706342081854425493378570037367201874577427170000100000021746557642904570634208185442549337857003736720187457742717000010000002174655764290457063420818544254933785700373672018745774271700001000000217465576429045706342081854425493378570037367201874577427170000100000021746557642904570634208185442549337857003736720187457742717000010000002174655764290457063420818544254933785700373672018745774271700001000000217465576429045706342081854425493378570037367201874577427170000100000030554356056057350501113363686989472500684408702404496497547000010000003055435605605735050111336368698947250068440870240449649754700001000000305543560560573505011133636869894725006844087024044964975470000100000030554356056057350501113363686989472500684408702404496497547000010000003055435605605735050111336368698947250068440870240449649754700001000000305543560560573505011133636869894725006844087024044964975470000100000030554356056057350501113363686989472500684408702404496497547
 99999699863823533856718337789285892160846479681396333852796661000000009999475384264671321169948818527951082974409367739216882735650369400001000001074405475266595504150767047727027884591619828045406957404250000100000107440547526659550415076704772702788459161982804540695740425000010000010744054752665955041507670477270278845916198280454069574042500001000001074405475266595504150767047727027884591619828045406957404250000100000107440547526659550415076704772702788459161982804540695740425000010000010744054752665955041507670477270278845916198280454069574042500001000001074405475266595504150767047727027884591619828045406957404250000100000128143652451003666523272235142855526597462623503560332071463000010000012814365245100366652327223514285552659746262350356033207146300001000001281436524510036665232722351428555265974626235035603320714630000100000128143652451003666523272235142855526597462623503560332071463000010000012814365245100366652327223514285552659746262350356033207146300001000001281436524510036665232722351428555265974626235035603320714630000100000128143652451003666523272235142855526597462623503560332071463
def Xlo : ℕ := 99999400184517235856050641046804855173125760611029866714869209868000010000003366623629702928619131702715726111580242393490428394100590500001000001553373592505465845927615558576026899196704802145220203294220000100000030540007111990881569950463068487354612739189358199076201889000009999979594830169523034542515492417515182845957942927545993501868100000999998784326126476668196491130088482408023955561318862763339233710000099999927130410469298007522080132233264722128307146103451857526732000010000012071840881027579213072239713125312266252695189349719367179200001000001374147633184967268200305570911599186034110157528980789203180000099999869006508526594852013382694211767470234289559155019227288713000009999978633743290647328197821579936745331163980774541277210754007300000999998851568111557541087564045601280263645659001055734898124496510000100000061573937108258997422782622298128100677331838646825226006669000010000018582078367107611429618934475071632226588937043702355175802300001000001913509535385787514025952143335857460787700299022051032438640000099999999999999999999999999999999800756511974756683482165379759314
def Ylo : ℕ := 99999581438943095719116887509000821686115594179642242555211578302000009999991369837454580629098788237459389423935340503677140699670221000001000001537605282968756237779333866851308979792511917575042960745320000100000060849117336320702872281992051216074508374092157029053578483000009999983860304840869582347937480518146511059874585096339595171391700000999998772142585562117695132089290812190393292760054158961129210520000099999896248373026499354319722088425820793772316722903145965265326000010000006334668349238154897135074959221842600674335842616865800028100001000003008832430373633459636817805517776677314659688285914675256550000099999900584561479958813172876189163054236198574569448970194949642000009999979613582136523272517311900368607755843325401976490346217646400000999998491433692146598092133991912236182858036332939708915510864760000100000037622428646441865551191390425824079219012568437098893943696000010000016860553793371705104337484930582447480159367248097921293517200001000002102718063844226779514450918228857622220637170987299786341110000100000044872851614051439095439883283936854685589883043804974875195
def Vlo : ℕ := 100000599815482764143949358953195144826874239388970133285130790132000009999996633376370297071380868297284273888419757606509571605899409500001000001215673873523331803508869911517591976044438681137236660766290000100000072869589530701992477919867766735277871692853896548142473268000009999987928159118972420786927760286874687733747304810650280632820800000999998625852366815032731799694429088400813965889842471019210796820000099999844662640749453415407238444142397310080329519785477979670578000009999996945999288800911843004953693151264538726081064180092379811100001000002040516983047696545748450758248481715404205707245400649813190000099999938426062891741002577217377701871899322668161353174773993331000009999981417921632892388570381065524928367773411062956297644824197700000999998086490464614212485974047856664142539212299700977948967561360000100000000000000000000000000000000199243488025243316517834620240686000010000013099349147340514798661730578823252976571044084498077271128700001000002136625670935267180217842006325466883601922545872278924599270000100000114843188844245891243595439871973635434099894426510187550349
def dXlo : ℕ := 99999400184517235856050641046804855173125760611029866714869209868000010000003366623629702928619131702715726111580242393490428394100590500001000001553373592505465845927615558576026899196704802145220203294220000100000030540007111990881569950463068487354612739189358199076201889000009999979594830169523034542515492417515182845957942927545993501868100000999998784326126476668196491130088482408023955561318862763339233710000099999927130410469298007522080132233264722128307146103451857526732000010000012071840881027579213072239713125312266252695189349719367179200001000001374147633184967268200305570911599186034110157528980789203180000099999869006508526594852013382694211767470234289559155019227288713000009999978633743290647328197821579936745331163980774541277210754007300000999998851568111557541087564045601280263645659001055734898124496510000100000061573937108258997422782622298128100677331838646825226006669000010000018582078367107611429618934475071632226588937043702355175802300001000001913509535385787514025952143335857460787700299022051032438640000099998999999999999999999999999999800756511974756683482165379759314
def dX0 : ℕ := 99999400184517235856050641046804808597753531463466613874543066928000010000003366623629702928619131702695079461798390109400357058077541800001000001553373592505465845927615558926256849146449359210421046322880000100000030540007111990881569950463207221248891494422740194061987917000009999979594830169523034542515492430310500047211613291394101465049300000999998784326126476668196491130088740204511012160415224117731909560000099999927130410469298007522080132131818945876451905065557971506370000010000012071840881027579213072239697635387997972305331546902449436700001000001374147633184967268200305570061240797132882706933602955983480000099999869006508526594852013382694344269233568276431973153539737725000009999978633743290647328197821579939076090171384452944569656100460200000999998851568111557541087564045600308628526795014984329532782725150000100000061573937108258997422782622162828907010597042445888445516027000010000018582078367107611429618934467659982855285857601453429238061400001000001913509535385787514025952143912144212973135664410267425897030000099998999999999999999999999999999935275100565156000784717821210439
def Xhi : ℕ := 99999400184517235856050641046804762022381302315903361034222110621000010000003366623629702928619131702674432812016537825310285722065207100001000001553373592505465845927615559276486799096193916275621885676360000100000030540007111990881569950463345955143170249656122189047466308000009999979594830169523034542515492443105817248465283655242209414184100000999998784326126476668196491130088998000998068759511585472124701010000099999927130410469298007522080132030373169624596664027664085517967000010000012071840881027579213072239682145463729691915473744085522224300001000001374147633184967268200305569210882408231655256338225120058010000099999869006508526594852013382694476770996902263304791287852220489000009999978633743290647328197821579941406849178788131347862101464510300000999998851568111557541087564045599336993407931028912924167442757250000100000061573937108258997422782622027529713343862246244951665072146000010000018582078367107611429618934460248333483982778159204503287445200001000001913509535385787514025952144488430965158571029798483817262840000100000000000000000000000000000000069793689155555318087270262523266
def Yhi : ℕ := 99999581438943095719116887509003151847638193340146964882226530040000009999991369837454580629098788237446026366010004012163152258435067600001000001537605282968756237779333866266084235023863585889424199758620000100000060849117336320702872281992213727043823532189801508538206241000009999983860304840869582347937480537035703912587605750184488627270000000999998772142585562117695132089291069119101172715656607474572724140000099999896248373026499354319722088207611572213311421651824726211792000010000006334668349238154897135074923183054550152483472978659983462600001000003008832430373633459636817802839548111653165295247297268645180000099999900584561479958813172876189427207887618479060222027813089709000009999979613582136523272517311900377485908925585929834168760513338400000999998491433692146598092133991910720374876590803362435459050085860000100000037622428646441865551191390161176991032206789188014677289064000010000016860553793371705104337484911356193898621368924619646267190000001000002102718063844226779514450918690508062595042876967428469291300000100000044872851614051439095439883507093888716299954607250526630357
def Vhi : ℕ := 100000599815482764143949358953195237977618697684096638965777889379000009999996633376370297071380868297325567187983462174689714277934792900001000001215673873523331803508869911001999001931240488414527875298990000100000072869589530701992477919867969626830375403335972335914482033000009999987928159118972420786927760317854536270308084526255914477775700000999998625852366815032731799694430789117591768344743661774879941990000099999844662640749453415407238444072351320090380608372437811432364000009999996945999288800911843004953665404485682975034387781095253369200001000002040516983047696545748450755689418275153471634475779058581590000099999938426062891741002577217377972470286656137753755048334927854000009999981417921632892388570381065539751666516017221840795496712554800000999998086490464614212485974047855511569034841428970201516182737160000099999999999999999999999999999999930206310844444681912729737476734000010000013099349147340514798661730552322900309773669520871214777951100001000002136625670935267180217842005859315082121186865213789853548970000100000114843188844245891243595440066300659206897108707583255724275
def dXhi : ℕ := 99999400184517235856050641046804762022381302315903361034222110621000010000003366623629702928619131702674432812016537825310285722065207100001000001553373592505465845927615559276486799096193916275621885676360000100000030540007111990881569950463345955143170249656122189047466308000009999979594830169523034542515492443105817248465283655242209414184100000999998784326126476668196491130088998000998068759511585472124701010000099999927130410469298007522080132030373169624596664027664085517967000010000012071840881027579213072239682145463729691915473744085522224300001000001374147633184967268200305569210882408231655256338225120058010000099999869006508526594852013382694476770996902263304791287852220489000009999978633743290647328197821579941406849178788131347862101464510300000999998851568111557541087564045599336993407931028912924167442757250000100000061573937108258997422782622027529713343862246244951665072146000010000018582078367107611429618934460248333483982778159204503287445200001000001913509535385787514025952144488430965158571029798483817262840000099999000000000000000000000000000069793689155555318087270262523266

def ShotTest (g : Pack) (x u y v : ℕ) : Bool :=
  vaddTest u J x && vecTest u (2*D) && vecTest y D &&
  colTest Fp12 u J y && colTest g y Z v && colTest forward x Z v

opaque shot0 : ShotTest Gp12 X0 dX0 Y0 V0=true := by decide +kernel
opaque shotLo : ShotTest Glo Xlo dXlo Ylo Vlo=true := by decide +kernel
opaque shotHi : ShotTest Ghi Xhi dXhi Yhi Vhi=true := by decide +kernel

opaque norm_le {a : Pack} {k : ℕ} (h : normTest a (k*D)=true) : ‖rep a‖≤(k:ℝ) := by
  have hd := Dpos.ne'
  simpa only [Nat.cast_mul,mul_div_cancel_right₀ _ hd] using normTest_ok h

opaque nInv : ‖rep inverse‖≤10 := by
  simpa using norm_le (k:=10) (a:=inverse) (by decide +kernel)
opaque nF : ‖rep Fp12‖≤8 := by
  simpa using norm_le (k:=8) (a:=Fp12) (by decide +kernel)
opaque nG : ‖rep Gp12‖≤8 := by
  simpa using norm_le (k:=8) (a:=Gp12) (by decide +kernel)
opaque nR : ‖signedShift 4‖≤1 := by
  rw [←forward_eq]
  simpa using norm_le (k:=1) (a:=forward) (by decide +kernel)

opaque sLo : ‖(-ε) • (L*rep Gp12)+rep Gp12-rep Glo‖≤(1:ℝ)/10^54 := by
  have h := mulTest_ok (m:=-1) (d:=10^28) (a:=generator) (b:=Gp12) (c:=Gp12) (e:=Glo)
    (by decide) (by decide +kernel)
  rw [generator_eq,show ((-1:ℤ):ℝ)/((10^28:ℕ):ℝ)= -ε by norm_num [ε]] at h
  exact h
opaque sHi : ‖ε • (L*rep Gp12)+rep Gp12-rep Ghi‖≤(1:ℝ)/10^54 := by
  have h := mulTest_ok (m:=1) (d:=10^28) (a:=generator) (b:=Gp12) (c:=Gp12) (e:=Ghi)
    (by decide) (by decide +kernel)
  rw [generator_eq,show ((1:ℤ):ℝ)/((10^28:ℕ):ℝ)=ε by norm_num [ε]] at h
  exact h

opaque mInv : ‖1-rep inverse*rep system‖≤(1:ℝ)/10^54 := by
  rw [norm_sub_rev]
  simpa only [empty_eq,iden_eq,Int.cast_one,Nat.cast_one,div_one,one_smul,add_zero]
    using mulTest_ok (m:=1) (d:=1) (a:=inverse) (b:=system) (c:=empty) (e:=iden)
      (by decide) (by decide +kernel)

opaque mSys : ‖signedShift 4-rep Gp12*rep Fp12-rep system‖≤(1:ℝ)/10^54 := by
  rw [show signedShift 4-rep Gp12*rep Fp12-rep system=
    signedShift 4-(rep Gp12*rep Fp12+rep system) by abel,norm_sub_rev]
  simpa only [forward_eq,Int.cast_one,Nat.cast_one,div_one,one_smul] using
    mulTest_ok (m:=1) (d:=1) (a:=Gp12) (b:=Fp12) (c:=system) (e:=forward)
      (by decide) (by decide +kernel)


end
end Metronome.Certified.HalfStep.Concrete.Rows
end

/- Times16 -/
section
namespace Metronome.Certified.HalfStep.Concrete.Rows
noncomputable section




def tF : ℝ := P/4096
def tG : ℝ := (T-P)/4096
opaque tinyF : Tiny tF := by norm_num [Tiny,tF,P,Real.norm_eq_abs]
opaque tinyG : Tiny tG := by norm_num [Tiny,tG,T,P,Real.norm_eq_abs]

end
end Metronome.Certified.HalfStep.Concrete.Rows
end

/- TF5 -/
section
namespace Metronome.Certified.HalfStep.Concrete.Rows
noncomputable section
def Fh1 : Pack := rotationRows 100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000032552083333333333333333333333333333333333333333333333330000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100001000000000000000000000000000000000000000000000000000000000000
 100000000000130208333333333333333333333333333333333333333333333333000010000000000455729166666666666666666666666666666666666666666666666700000999999999999218750000000000000000000000000000000000000000000000000000099999999999921875000000000000000000000000000000000000000000000000000009999999999992187500000000000000000000000000000000000000000000000000000999999999999218750000000000000000000000000000000000000000000000000000099999999999921875000000000000000000000000000000000000000000000000000009999999999992187500000000000000000000000000000000000000000000000000001000009999979687500000000000000000000000000000000000000000000000000000099999999999869791666666666666666666666666666666666666666666666667000009999999999986979166666666666666666666666666666666666666666666666700000999999999998697916666666666666666666666666666666666666666666666670000099999999999869791666666666666666666666666666666666666666666666667000009999999999986979166666666666666666666666666666666666666666666666700000999999999998697916666666666666666666666666666666666666666666666670000099999999996614583333333333333333333333333333333333333333333333333
 100000000003255208333333333333333333333333333333333333333333333333000010000100000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000
 100000999995833333333333333333333333333333333333333333333333333333000009999999985416666666666666666666666666666666666666666666666666666700001000000000025000000000000000000000000000000000000000000000000000000000100000000002500000000000000000000000000000000000000000000000000000000010000000000250000000000000000000000000000000000000000000000000000000001000000000025000000000000000000000000000000000000000000000000000000000100000000002500000000000000000000000000000000000000000000000000000000010000000000250000000000000000000000000000000000000000000000000000000001000000000025000000000000000000000000000000000000000000000000000000000100000000004166666666666666666666666666666666666666666666666666667000010000000000416666666666666666666666666666666666666666666666666666700001000000000041666666666666666666666666666666666666666666666666666670000100000000004166666666666666666666666666666666666666666666666666667000010000000000416666666666666666666666666666666666666666666666666666700001000000000041666666666666666666666666666666666666666666666666666670000100000000004166666666666666666666666666666666666666666666666666667
opaque symFh1 : symmTest Fh1=true := by decide +kernel
opaque certFh1 : Horner tF 14 1 Fh1 :=
  Horner.lift (m:=1) (d:=307200) tinyF (by decide) (by norm_num [tF,P,T])
    (Horner.init _ _) iden_symm symFh1 (by decide +kernel)
def Fh2 : Pack := rotationRows 100000000000000000454130626860119047619047619047619047619047619048000010000000000000001589457194010416666666666666666666666666666666666700000999999999999999997275216238839285714285714285714285714285714285710000099999999999999999727521623883928571428571428571428571428571428571000009999999999999999972752162388392857142857142857142857142857142857100000999999999999999997275216238839285714285714285714285714285714285710000099999999999999999727521623883928571428571428571428571428571428571000009999999999999999972752162388392857142857142857142857142857142857100001000000000034877161298479352678571428571428571428571428571428571430000099999999999999999545869373139880952380952380952380952380952380952000009999999999999999954586937313988095238095238095238095238095238095200000999999999999999995458693731398809523809523809523809523809523809520000099999999999999999545869373139880952380952380952380952380952380952000009999999999999999954586937313988095238095238095238095238095238095200000999999999999999995458693731398809523809523809523809523809523809520000100000999999999988192603701636904761904761904761904761904761904762
 100000000000139523893083844866071428571428571428571428571428571429000010000000000488277994791666666666666666666666666666666666666666666700000999999999999162949102492559523809523809523809523809523809523809520000099999999999916294910249255952380952380952380952380952380952380952000009999999999991629491024925595238095238095238095238095238095238095200000999999999999162949102492559523809523809523809523809523809523809520000099999999999916294910249255952380952380952380952380952380952380952000009999999999991629491024925595238095238095238095238095238095238095200001000009999978236537155877976190476190476190476190476190476190476190000099999999999860492273966471354166666666666666666666666666666666667000009999999999986049227396647135416666666666666666666666666666666666700000999999999998604922739664713541666666666666666666666666666666666670000099999999999860492273966471354166666666666666666666666666666666667000009999999999986049227396647135416666666666666666666666666666666666700000999999999998604922739664713541666666666666666666666666666666666670000099999999996372775871640159970238095238095238095238095238095238095
 100000000003487708682105654761904761904761904761904761904761904762000010000099999999949137369791666666666666666666666666666666666666666700001000000000000000087193080357142857142857142857142857142857142857140000100000000000000008719308035714285714285714285714285714285714285714000010000000000000000871930803571428571428571428571428571428571428571400001000000000000000087193080357142857142857142857142857142857142857140000100000000000000008719308035714285714285714285714285714285714285714000010000000000000000871930803571428571428571428571428571428571428571400001000000000000000087193080357142857142857142857142857142857142857140000100000000000000014532180059523809523809523809523809523809523809524000010000000000000001453218005952380952380952380952380952380952380952400001000000000000000145321800595238095238095238095238095238095238095240000100000000000000014532180059523809523809523809523809523809523809524000010000000000000001453218005952380952380952380952380952380952380952400001000000000000000145321800595238095238095238095238095238095238095240000100000000000000014532180059523809523809523809523809523809523809524
 100000999995535226702008928571428571428571428571428571428571428571000009999999984375073649088541666666666666666666666666666666666666666700001000000000026785681036086309523809523809523809523809523809523809520000100000000002678568103608630952380952380952380952380952380952380952000010000000000267856810360863095238095238095238095238095238095238095200001000000000026785681036086309523809523809523809523809523809523809520000100000000002678568103608630952380952380952380952380952380952380952000010000000000267856810360863095238095238095238095238095238095238095200001000000000026785681036086309523809523809523809523809523809523809520000100000000004464255952380952380952380952380952380952380952380952381000010000000000446425595238095238095238095238095238095238095238095238100001000000000044642559523809523809523809523809523809523809523809523810000100000000004464255952380952380952380952380952380952380952380952381000010000000000446425595238095238095238095238095238095238095238095238100001000000000044642559523809523809523809523809523809523809523809523810000100000000004464255952380952380952380952380952380952380952380952381
opaque symFh2 : symmTest Fh2=true := by decide +kernel
opaque certFh2 : Horner tF 13 2 Fh2 :=
  Horner.lift (m:=1) (d:=286720) tinyF (by decide) (by norm_num [tF,P,T])
    certFh1 symFh1 symFh2 (by decide +kernel)
def Fh3 : Pack := rotationRows 100000000000000000524053083998816353934151785714285714285714285714000010000000000000001833976843418219150641025641025641025641025641025600000999999999999999996856028780395731384500915750915750915750915750920000099999999999999999685602878039573138450091575091575091575091575092000009999999999999999968560287803957313845009157509157509157509157509200000999999999999999996856028780395731384500915750915750915750915750920000099999999999999999685602878039573138450091575091575091575091575092000009999999999999999968560287803957313845009157509157509157509157509200001000000000037560014410070447258023551968864468864468864468864468860000099999999999999999476007639597623776166866987179487179487179487179000009999999999999999947600763959762377616686698717948717948717948717900000999999999999999994760076395976237761668669871794871794871794871790000099999999999999999476007639597623776166866987179487179487179487179000009999999999999999947600763959762377616686698717948717948717948717900000999999999999999994760076395976237761668669871794871794871794871790000100000999999999986376111296725360465137076465201465201465201465201
 100000000000150257651165459182236220810439560439560439560439560440000010000000000525837589889587500156500400641025641025641025641025641000000999999999999098560778076977738530644567021520146520146520146520150000099999999999909856077807697773853064456702152014652014652014652015000009999999999990985607780769777385306445670215201465201465201465201500000999999999999098560778076977738530644567021520146520146520146520150000099999999999909856077807697773853064456702152014652014652014652015000009999999999990985607780769777385306445670215201465201465201465201500001000009999976562419246688548898522233788347069597069597069597069600000099999999999849761003000096960382147149725274725274725274725274725000009999999999984976100300009696038214714972527472527472527472527472500000999999999998497610030000969603821471497252747252747252747252747250000099999999999849761003000096960382147149725274725274725274725274725000009999999999984976100300009696038214714972527472527472527472527472500000999999999998497610030000969603821471497252747252747252747252747250000099999999996093759247595930274152930402930402930402930402930402930
 100000000003755992845653177617670415521978021978021978021978021978000010000099999999941312626386300111428285256410256410256410256410256400001000000000000000100607275526165525555173992673992673992673992673990000100000000000000010060727552616552555517399267399267399267399267399000010000000000000001006072755261655255551739926739926739926739926739900001000000000000000100607275526165525555173992673992673992673992673990000100000000000000010060727552616552555517399267399267399267399267399000010000000000000001006072755261655255551739926739926739926739926739900001000000000000000100607275526165525555173992673992673992673992673990000100000000000000016767788282680860805860805860805860805860805860806000010000000000000001676778828268086080586080586080586080586080586080600001000000000000000167677882826808608058608058608058608058608058608060000100000000000000016767788282680860805860805860805860805860805860806000010000000000000001676778828268086080586080586080586080586080586080600001000000000000000167677882826808608058608058608058608058608058608060000100000000000000016767788282680860805860805860805860805860805860806
 100000999995191745100831510383130866529304029304029304029304029304000009999999983173161910986765837058042868589743589743589743589743589700001000000000028846115466111626817193223443223443223443223443223443220000100000000002884611546611162681719322344322344322344322344322344322000010000000000288461154661116268171932234432234432234432234432234432200001000000000028846115466111626817193223443223443223443223443223443220000100000000002884611546611162681719322344322344322344322344322344322000010000000000288461154661116268171932234432234432234432234432234432200001000000000028846115466111626817193223443223443223443223443223443220000100000000004807657964704800001430860805860805860805860805860805861000010000000000480765796470480000143086080586080586080586080586080586100001000000000048076579647048000014308608058608058608058608058608058610000100000000004807657964704800001430860805860805860805860805860805861000010000000000480765796470480000143086080586080586080586080586080586100001000000000048076579647048000014308608058608058608058608058608058610000100000000004807657964704800001430860805860805860805860805860805861
opaque symFh3 : symmTest Fh3=true := by decide +kernel
opaque certFh3 : Horner tF 12 3 Fh3 :=
  Horner.lift (m:=1) (d:=266240) tinyF (by decide) (by norm_num [tF,P,T])
    certFh2 symFh2 symFh3 (by decide +kernel)
def Fh4 : Pack := rotationRows 100000000000000000611399947776119719385664104978680173992673992674000010000000000000002139638630735626221339926760420840010683760683760700000999999999999999996332034416003327386599302437424805283692002442000000099999999999999999633203441600332738659930243742480528369200244200000009999999999999999963320344160033273865993024374248052836920024420000000999999999999999996332034416003327386599302437424805283692002442000000099999999999999999633203441600332738659930243742480528369200244200000009999999999999999963320344160033273865993024374248052836920024420000001000000000040690008798906439976191807137995558052854805784493284490000099999999999999999388675956217842449471627399598285828754578754579000009999999999999999938867595621784244947162739959828582875457875457900000999999999999999993886759562178424494716273995982858287545787545790000099999999999999999388675956217842449471627399598285828754578754579000009999999999999999938867595621784244947162739959828582875457875457900000999999999999999993886759562178424494716273995982858287545787545790000100000999999999984105465688460002743135296235882173382173382173382
 100000000000162780560958825946813597092552790566096230158730158730000010000000000569657076003815066929842926498152251936431623931623931600000999999999999023441100103801033119760596981415381798377403846153850000099999999999902344110010380103311976059698141538179837740384615385000009999999999990234411001038010331197605969814153817983774038461538500000999999999999023441100103801033119760596981415381798377403846153850000099999999999902344110010380103311976059698141538179837740384615385000009999999999990234411001038010331197605969814153817983774038461538500001000009999974609280787877909071004044910453905843844198336385836390000099999999999837241202224039809115877646784569899823348309676434676000009999999999983724120222403980911587764678456989982334830967643467600000999999999998372412022240398091158776467845698998233483096764346760000099999999999837241202224039809115877646784569899823348309676434676000009999999999983724120222403980911587764678456989982334830967643467600000999999999998372412022240398091158776467845698998233483096764346760000099999999995768239955536837411829435592915257837018396100427350427
 100000000004068990851827395961549410525986854264442155067155067155000010000099999999931531420536241722969799979120238214476495726495726500001000000000000000117375144311977648181938571953220390720390720390720000100000000000000011737514431197764818193857195322039072039072039072000010000000000000001173751443119776481819385719532203907203907203907200001000000000000000117375144311977648181938571953220390720390720390720000100000000000000011737514431197764818193857195322039072039072039072000010000000000000001173751443119776481819385719532203907203907203907200001000000000000000117375144311977648181938571953220390720390720390720000100000000000000019562410338154296880822187523847680097680097680098000010000000000000001956241033815429688082218752384768009768009768009800001000000000000000195624103381542968808221875238476800976800976800980000100000000000000019562410338154296880822187523847680097680097680098000010000000000000001956241033815429688082218752384768009768009768009800001000000000000000195624103381542968808221875238476800976800976800980000100000000000000019562410338154296880822187523847680097680097680098
 100000999994791010310370336321820601620808043613829746642246642247000009999999981770932486577408666068162673558944310897435897435897435900001000000000031249955222026950928834477332631019154456654456654456650000100000000003124995522202695092883447733263101915445665445665445665000010000000000312499552220269509288344773326310191544566544566544566500001000000000031249955222026950928834477332631019154456654456654456650000100000000003124995522202695092883447733263101915445665445665445665000010000000000312499552220269509288344773326310191544566544566544566500001000000000031249955222026950928834477332631019154456654456654456650000100000000005208293266320594897644278185125963446275946275946275946000010000000000520829326632059489764427818512596344627594627594627594600001000000000052082932663205948976442781851259634462759462759462759460000100000000005208293266320594897644278185125963446275946275946275946000010000000000520829326632059489764427818512596344627594627594627594600001000000000052082932663205948976442781851259634462759462759462759460000100000000005208293266320594897644278185125963446275946275946275946
opaque symFh4 : symmTest Fh4=true := by decide +kernel
opaque certFh4 : Horner tF 11 4 Fh4 :=
  Horner.lift (m:=1) (d:=245760) tinyF (by decide) (by norm_num [tF,P,T])
    certFh3 symFh3 symFh4 (by decide +kernel)
def Fh5 : Pack := rotationRows 100000000000000000722569961642515744023424594073111532742498929022000010000000000000002528662446749889324084885149583417311507597762480600000999999999999999995665132724182355438209164581771197539943081515650000099999999999999999566513272418235543820916458177119753994308151565000009999999999999999956651327241823554382091645817711975399430815156500000999999999999999995665132724182355438209164581771197539943081515650000099999999999999999566513272418235543820916458177119753994308151565000009999999999999999956651327241823554382091645817711975399430815156500001000000000044389091838071679145548077965398217568829207404999717620000099999999999999999277526643395063073135110292900257012710175380311000009999999999999999927752664339506307313511029290025701271017538031100000999999999999999992775266433950630731351102929002570127101753803110000099999999999999999277526643395063073135110292900257012710175380311000009999999999999999927752664339506307313511029290025701271017538031100000999999999999999992775266433950630731351102929002570127101753803110000100000999999999981215553779904285386316741800937756733923988371925
 100000000000177580625050388693431811327749558253374410953832950903000010000000000621443684490724180884996676143218467204535572493641341300000999999999998934663345631272273986045552215805424643827868772937130000099999999999893466334563127227398604555221580542464382786877293713000009999999999989346633456312722739860455522158054246438278687729371300000999999999998934663345631272273986045552215805424643827868772937130000099999999999893466334563127227398604555221580542464382786877293713000009999999999989346633456312722739860455522158054246438278687729371300001000009999972301025022139264388293593514790704321062039529751932100000099999999999822445095060806387225885700185479403678950127836522337000009999999999982244509506080638722588570018547940367895012783652233700000999999999998224450950608063872258857001854794036789501278365223370000099999999999822445095060806387225885700185479403678950127836522337000009999999999982244509506080638722588570018547940367895012783652233700000999999999998224450950608063872258857001854794036789501278365223370000099999999995383535477766910890906621724562115823915783381644702140
 100000000004438897332254573731961655808778501456159507411872524177000010000099999999919082619347378412047532682322260938880048987470862500001000000000000000138716065438684973938363269409761271104654893717390000100000000000000013871606543868497393836326940976127110465489371739000010000000000000001387160654386849739383632694097612711046548937173900001000000000000000138716065438684973938363269409761271104654893717390000100000000000000013871606543868497393836326940976127110465489371739000010000000000000001387160654386849739383632694097612711046548937173900001000000000000000138716065438684973938363269409761271104654893717390000100000000000000023119199513141845248776092796191243990926608114108000010000000000000002311919951314184524877609279619124399092660811410800001000000000000000231191995131418452487760927961912439909266081141080000100000000000000023119199513141845248776092796191243990926608114108000010000000000000002311919951314184524877609279619124399092660811410800001000000000000000231191995131418452487760927961912439909266081141080000100000000000000023119199513141845248776092796191243990926608114108
 100000999994317406124957451690388826165758284218820221933014901765000009999999980113753545673922671939227936272715633009975050990675990700001000000000034090856169772000769858019709355946399088717814303751800000100000000003409085616977200076985801970935594639908871781430375180000010000000000340908561697720007698580197093559463990887178143037518000001000000000034090856169772000769858019709355946399088717814303751800000100000000003409085616977200076985801970935594639908871781430375180000010000000000340908561697720007698580197093559463990887178143037518000001000000000034090856169772000769858019709355946399088717814303751800000100000000005681770829629478225234255324737997414441468091370435120000010000000000568177082962947822523425532473799741444146809137043512000001000000000056817708296294782252342553247379974144414680913704351200000100000000005681770829629478225234255324737997414441468091370435120000010000000000568177082962947822523425532473799741444146809137043512000001000000000056817708296294782252342553247379974144414680913704351200000100000000005681770829629478225234255324737997414441468091370435120
opaque symFh5 : symmTest Fh5=true := by decide +kernel
opaque certFh5 : Horner tF 10 5 Fh5 :=
  Horner.lift (m:=1) (d:=225280) tinyF (by decide) (by norm_num [tF,P,T])
    certFh4 symFh4 symFh5 (by decide +kernel)

end
end Metronome.Certified.HalfStep.Concrete.Rows
end

/- TF10 -/
section
namespace Metronome.Certified.HalfStep.Concrete.Rows
noncomputable section
def Fh6 : Pack := rotationRows 100000000000000000867092895753851042147516248777139909054740985512000010000000000000003034392990677364164477522832730558921897146350066600000999999999999999994798160867340196650322488047928737425018690765490000099999999999999999479816086734019665032248804792873742501869076549000009999999999999999947981608673401966503224880479287374250186907654900000999999999999999994798160867340196650322488047928737425018690765490000099999999999999999479816086734019665032248804792873742501869076549000009999999999999999947981608673401966503224880479287374250186907654900001000000000048827989751098740914376895964812083938985942685739891370000099999999999999999133032690726593687626395020436911150776123671077000009999999999999999913303269072659368762639502043691115077612367107700000999999999999999991330326907265936876263950204369111507761236710770000099999999999999999133032690726593687626395020436911150776123671077000009999999999999999913303269072659368762639502043691115077612367107700000999999999999999991330326907265936876263950204369111507761236710770000100000999999999977458669325033744584504988889463456171463786043187
 100000000000195341068211255988534538018006490356895777352586577147000010000000000683587534984722252125126349723570679572954333930767684700000999999999998828130105742291572461526613788397304029702463283792580000099999999999882813010574229157246152661378839730402970246328379258000009999999999988281301057422915724615266137883973040297024632837925800000999999999998828130105742291572461526613788397304029702463283792580000099999999999882813010574229157246152661378839730402970246328379258000009999999999988281301057422915724615266137883973040297024632837925800001000009999969531116390345910499462348014332665963330798739678038160000099999999999804689795902564051087441724973032155819699117007846969000009999999999980468979590256405108744172497303215581969911700784696900000999999999998046897959025640510874417249730321558196991170078469690000099999999999804689795902564051087441724973032155819699117007846969000009999999999980468979590256405108744172497303215581969911700784696900000999999999998046897959025640510874417249730321558196991170078469690000099999999994921890300608776693669417160740628554794847350302934382
 100000000004882784752959594518807081976690262491622162208114907299000010000099999999902899187234735950546578261407581619301806518803665400001000000000000000166459258641464847509072361862089582026800379952660000100000000000000016645925864146484750907236186208958202680037995266000010000000000000001664592586414648475090723618620895820268003799526600001000000000000000166459258641464847509072361862089582026800379952660000100000000000000016645925864146484750907236186208958202680037995266000010000000000000001664592586414648475090723618620895820268003799526600001000000000000000166459258641464847509072361862089582026800379952660000100000000000000027743021629050186646651637327822253000202480914895000010000000000000002774302162905018664665163732782225300020248091489500001000000000000000277430216290501866466516373278222530002024809148950000100000000000000027743021629050186646651637327822253000202480914895000010000000000000002774302162905018664665163732782225300020248091489500001000000000000000277430216290501866466516373278222530002024809148950000100000000000000027743021629050186646651637327822253000202480914895
 100000999993749069168943308336448131106476671965424947189211593985000009999999978125140619748363419299328633519086522311751934082450659200001000000000037499936492235339761301969129780584073389211200439833370000100000000003749993649223533976130196912978058407338921120043983337000010000000000374999364922353397613019691297805840733892112004398333700001000000000037499936492235339761301969129780584073389211200439833370000100000000003749993649223533976130196912978058407338921120043983337000010000000000374999364922353397613019691297805840733892112004398333700001000000000037499936492235339761301969129780584073389211200439833370000100000000006249943177003174876572583768901217641809868195938447403000010000000000624994317700317487657258376890121764180986819593844740300001000000000062499431770031748765725837689012176418098681959384474030000100000000006249943177003174876572583768901217641809868195938447403000010000000000624994317700317487657258376890121764180986819593844740300001000000000062499431770031748765725837689012176418098681959384474030000100000000006249943177003174876572583768901217641809868195938447403
opaque symFh6 : symmTest Fh6=true := by decide +kernel
opaque certFh6 : Horner tF 9 6 Fh6 :=
  Horner.lift (m:=1) (d:=204800) tinyF (by decide) (by norm_num [tF,P,T])
    certFh5 symFh5 symFh6 (by decide +kernel)
def Fh7 : Pack := rotationRows 100000000000000001059793121805859312795887684497017995311292060474000010000000000000003708699734075099024116353893899580509835906759607000000999999999999999993642198924383092298510886576542954123425035065560000099999999999999999364219892438309229851088657654295412342503506556000009999999999999999936421989243830922985108865765429541234250350655600000999999999999999993642198924383092298510886576542954123425035065560000099999999999999999364219892438309229851088657654295412342503506556000009999999999999999936421989243830922985108865765429541234250350655600001000000000054253306917949166373212345173329070815245026751295245650000099999999999999998940374326728320589667110053022092859264860660850000009999999999999999894037432672832058966711005302209285926486066085000000999999999999999989403743267283205896671100530220928592648606608500000099999999999999998940374326728320589667110053022092859264860660850000009999999999999999894037432672832058966711005302209285926486066085000000999999999999999989403743267283205896671100530220928592648606608500000100000999999999972449491648268102721730778866865389294676906197390
 100000000000217048805546715690177385329757296959913943429819781220000010000000000759541014922812287155004581764252874380957747632648022300000999999999998697922907127663018227652567258436510503048169072458270000099999999999869792290712766301822765256725843651050304816907245827000009999999999986979229071276630182276525672584365105030481690724582700000999999999998697922907127663018227652567258436510503048169072458270000099999999999869792290712766301822765256725843651050304816907245827000009999999999986979229071276630182276525672584365105030481690724582700001000009999966145670032850733221976945206481078380092860293771715620000099999999999782988917230732622503625982692984381595742586744308295000009999999999978298891723073262250362598269298438159574258674430829500000999999999997829889172307326225036259826929843815957425867443082950000099999999999782988917230732622503625982692984381595742586744308295000009999999999978298891723073262250362598269298438159574258674430829500000999999999997829889172307326225036259826929843815957425867443082950000099999999994357657589655708423491621316448734954366652254118290286
 100000000005425313308752001645553040625711298159027590196111052580000010000099999999881321292424850061953663892325949905177472612489596600001000000000000000203450176281658744364702523490563064634273064238500000100000000000000020345017628165874436470252349056306463427306423850000010000000000000002034501762816587443647025234905630646342730642385000001000000000000000203450176281658744364702523490563064634273064238500000100000000000000020345017628165874436470252349056306463427306423850000010000000000000002034501762816587443647025234905630646342730642385000001000000000000000203450176281658744364702523490563064634273064238500000100000000000000033908111854400905363349521315653307518499718944979000010000000000000003390811185440090536334952131565330751849971894497900001000000000000000339081118544009053633495213156533075184997189449790000100000000000000033908111854400905363349521315653307518499718944979000010000000000000003390811185440090536334952131565330751849971894497900001000000000000000339081118544009053633495213156533075184997189449790000100000000000000033908111854400905363349521315653307518499718944979
 100000999993054417874326622280756486849683455591262269034748547341000009999999975694616314908308230479325737660686322736730080182779813200001000000000041666589042598532332985313409137885641973438581608998440000100000000004166658904259853233298531340913788564197343858160899844000010000000000416665890425985323329853134091378856419734385816089984400001000000000041666589042598532332985313409137885641973438581608998440000100000000004166658904259853233298531340913788564197343858160899844000010000000000416665890425985323329853134091378856419734385816089984400001000000000041666589042598532332985313409137885641973438581608998440000100000000006944374993579998053988613318987454851483042264069924775000010000000000694437499357999805398861331898745485148304226406992477500001000000000069443749935799980539886133189874548514830422640699247750000100000000006944374993579998053988613318987454851483042264069924775000010000000000694437499357999805398861331898745485148304226406992477500001000000000069443749935799980539886133189874548514830422640699247750000100000000006944374993579998053988613318987454851483042264069924775
opaque symFh7 : symmTest Fh7=true := by decide +kernel
opaque certFh7 : Horner tF 8 7 Fh7 :=
  Horner.lift (m:=1) (d:=184320) tinyF (by decide) (by norm_num [tF,P,T])
    certFh6 symFh6 symFh7 (by decide +kernel)
def Fh8 : Pack := rotationRows 100000000000000001324760776041965882430330381819439452599752379271000010000000000000004635870452409742963592557261744707485235337815140700000999999999999999992052752118699115101487137251333230654925831110060000099999999999999999205275211869911510148713725133323065492583111006000009999999999999999920527521186991151014871372513332306549258311100600000999999999999999992052752118699115101487137251333230654925831110060000099999999999999999205275211869911510148713725133323065492583111006000009999999999999999920527521186991151014871372513332306549258311100600001000000000061034949619568071598713513042878457526113159746461753980000099999999999999998675469465519608291648107804522609750950577311672000009999999999999999867546946551960829164810780452260975095057731167200000999999999999999986754694655196082916481078045226097509505773116720000099999999999999998675469465519608291648107804522609750950577311672000009999999999999999867546946551960829164810780452260975095057731167200000999999999999999986754694655196082916481078045226097509505773116720000100000999999999965561874936863454733225227761527923305460524011952
 100000000000244184270755053898886922902612536580294341382900899597000010000000000854482692176854305100504419639716966268211603329618666200000999999999998535164050740205167870133726556179626842182373137961540000099999999999853516405074020516787013372655617962684218237313796154000009999999999985351640507402051678701337265561796268421823731379615400000999999999998535164050740205167870133726556179626842182373137961540000099999999999853516405074020516787013372655617962684218237313796154000009999999999985351640507402051678701337265561796268421823731379615400001000009999961913858374705346866575502564311025964248224580226578000000099999999999755862882674258328631202874246355733457445477894140804000009999999999975586288267425832863120287424635573345744547789414080400000999999999997558628826742583286312028742463557334574454778941408040000099999999999755862882674258328631202874246355733457445477894140804000009999999999975586288267425832863120287424635573345744547789414080400000999999999997558628826742583286312028742463557334574454778941408040000099999999993652367125992663038671361718672235114169194995831076412
 100000000006103473232530971231825444070354307149997505262872526541000010000099999999851651710906422779727046665879276649919047424805803100001000000000000000254312677261953932696443563288195102795248038217830000100000000000000025431267726195393269644356328819510279524803821783000010000000000000002543126772619539326964435632881951027952480382178300001000000000000000254312677261953932696443563288195102795248038217830000100000000000000025431267726195393269644356328819510279524803821783000010000000000000002543126772619539326964435632881951027952480382178300001000000000000000254312677261953932696443563288195102795248038217830000100000000000000042385101279174792809989094964523039865008802881286000010000000000000004238510127917479280998909496452303986500880288128600001000000000000000423851012791747928099890949645230398650088028812860000100000000000000042385101279174792809989094964523039865008802881286000010000000000000004238510127917479280998909496452303986500880288128600001000000000000000423851012791747928099890949645230398650088028812860000100000000000000042385101279174792809989094964523039865008802881286
 100000999992186077900224384385770817557025051683965262004716294157000009999999972656464840903620552907414816281906211131250356638826441600001000000000046874902964714513627727199482614118808540543756396465410000100000000004687490296471451362772719948261411880854054375639646541000010000000000468749029647145136277271994826141188085405437563964654100001000000000046874902964714513627727199482614118808540543756396465410000100000000004687490296471451362772719948261411880854054375639646541000010000000000468749029647145136277271994826141188085405437563964654100001000000000046874902964714513627727199482614118808540543756396465410000100000000007812413185616953646633183265277412263023648944727942091000010000000000781241318561695364663318326527741226302364894472794209100001000000000078124131856169536466331832652774122630236489447279420910000100000000007812413185616953646633183265277412263023648944727942091000010000000000781241318561695364663318326527741226302364894472794209100001000000000078124131856169536466331832652774122630236489447279420910000100000000007812413185616953646633183265277412263023648944727942091
opaque symFh8 : symmTest Fh8=true := by decide +kernel
opaque certFh8 : Horner tF 7 8 Fh8 :=
  Horner.lift (m:=1) (d:=163840) tinyF (by decide) (by norm_num [tF,P,T])
    certFh7 symFh7 symFh8 (by decide +kernel)
def Fh9 : Pack := rotationRows 100000000000000001703294299351659450941147479161108958526376833851000010000000000000005960398243421137730890795337888650713366431384832700000999999999999999989782115309292725780344124766714422620271919455480000099999999999999998978211530929272578034412476671442262027191945548000009999999999999999897821153092927257803441247667144226202719194554800000999999999999999989782115309292725780344124766714422620271919455480000099999999999999998978211530929272578034412476671442262027191945548000009999999999999999897821153092927257803441247667144226202719194554800001000000000069754198617873707487073567072423021142759237222548690200000099999999999999998297034616868431421813636120580048363960975710757000009999999999999999829703461686843142181363612058004836396097571075700000999999999999999982970346168684314218136361205800483639609757107570000099999999999999998297034616868431421813636120580048363960975710757000009999999999999999829703461686843142181363612058004836396097571075700000999999999999999982970346168684314218136361205800483639609757107570000100000999999999955722426939122928562160726274220390026291817772259
 100000000000279073973007993294226924699833292046004846585967762690000010000000000976550291589456789973655271579696058241995225788700270200000999999999998325902886923628611581055178606866814843789916681948100000099999999999832590288692362861158105517860686681484378991668194810000009999999999983259028869236286115810551786068668148437899166819481000000999999999998325902886923628611581055178606866814843789916681948100000099999999999832590288692362861158105517860686681484378991668194810000009999999999983259028869236286115810551786068668148437899166819481000001000009999956472951839391812239943786612529450561258443054725022300000099999999999720986652762909987877806173707610169060025051154140089000009999999999972098665276290998787780617370761016906002505115414008900000999999999997209866527629099878778061737076101690600250511541400890000099999999999720986652762909987877806173707610169060025051154140089000009999999999972098665276290998787780617370761016906002505115414008900000999999999997209866527629099878778061737076101690600250511541400890000099999999992745565769187070168443027500877784726226363356091216617
 100000000006975391922976424556252690923671575230550250873758403434000010000099999999809266635329963871044276052010894993102199011974322200001000000000000000326973374474850122961266737462431074278324105443610000100000000000000032697337447485012296126673746243107427832410544361000010000000000000003269733744748501229612667374624310742783241054436100001000000000000000326973374474850122961266737462431074278324105443610000100000000000000032697337447485012296126673746243107427832410544361000010000000000000003269733744748501229612667374624310742783241054436100001000000000000000326973374474850122961266737462431074278324105443610000100000000000000054495069654136116396715843089267663665064515518471000010000000000000005449506965413611639671584308926766366506451551847100001000000000000000544950696541361163967158430892676636650645155184710000100000000000000054495069654136116396715843089267663665064515518471000010000000000000005449506965413611639671584308926766366506451551847100001000000000000000544950696541361163967158430892676636650645155184710000100000000000000054495069654136116396715843089267663665064515518471
 100000999991069600160197961502510441293689141602896780664783939247000009999999968750276228456316523299994866091614285380155361324686090000001000000000053571303803603885268290199199374219300197531602706742380000100000000005357130380360388526829019919937421930019753160270674238000010000000000535713038036038852682901991993742193001975316027067423800001000000000053571303803603885268290199199374219300197531602706742380000100000000005357130380360388526829019919937421930019753160270674238000010000000000535713038036038852682901991993742193001975316027067423800001000000000053571303803603885268290199199374219300197531602706742380000100000000008928459808817890651187705340157221103926813492925259613000010000000000892845980881789065118770534015722110392681349292525961300001000000000089284598088178906511877053401572211039268134929252596130000100000000008928459808817890651187705340157221103926813492925259613000010000000000892845980881789065118770534015722110392681349292525961300001000000000089284598088178906511877053401572211039268134929252596130000100000000008928459808817890651187705340157221103926813492925259613
opaque symFh9 : symmTest Fh9=true := by decide +kernel
opaque certFh9 : Horner tF 6 9 Fh9 :=
  Horner.lift (m:=1) (d:=143360) tinyF (by decide) (by norm_num [tF,P,T])
    certFh8 symFh8 symFh9 (by decide +kernel)
def Fh10 : Pack := rotationRows 100000000000000002271109806380153761612342934841243863971733284243000010000000000000007947186617752740803822064384600391098974570522369000000999999999999999986376162816761300549976034982152236448924071587580000099999999999999998637616281676130054997603498215223644892407158758000009999999999999999863761628167613005499760349821522364489240715875800000999999999999999986376162816761300549976034982152236448924071587580000099999999999999998637616281676130054997603498215223644892407158758000009999999999999999863761628167613005499760349821522364489240715875800001000000000081379854109308588800555338084200948319096364407902463580000099999999999999997729383567406494041974334095927817131022339283481000009999999999999999772938356740649404197433409592781713102233928348100000999999999999999977293835674064940419743340959278171310223392834810000099999999999999997729383567406494041974334095927817131022339283481000009999999999999999772938356740649404197433409592781713102233928348100000999999999999999977293835674064940419743340959278171310223392834810000100000999999999940963263095597901761417867031883013722545274707774
 100000000000325595654310767318284657908606532772048904093695947815000010000000001139306638556064268068168907869403688482700217967534438900000999999999998046888373470445262900371629943849378001954781005537510000099999999999804688837347044526290037162994384937800195478100553751000009999999999980468883734704452629003716299438493780019547810055375100000999999999998046888373470445262900371629943849378001954781005537510000099999999999804688837347044526290037162994384937800195478100553751000009999999999980468883734704452629003716299438493780019547810055375100001000009999949218400072378263953424693200373629229851920720061254830000099999999999674485179939128532993325314433815016638440759602117116000009999999999967448517993912853299332531443381501663844075960211711600000999999999996744851799391285329933253144338150166384407596021171160000099999999999674485179939128532993325314433815016638440759602117116000009999999999967448517993912853299332531443381501663844075960211711600000999999999996744851799391285329933253144338150166384407596021171160000099999999991536498406624551329067846503617218399952449211219029516
 100000000008137948157553387027681498294606882235852888157394732942000010000099999999745689096911265596706542926970146600629721316417030300001000000000000000435964386422557660060955397130324050294576266298070000100000000000000043596438642255766006095539713032405029457626629807000010000000000000004359643864225576600609553971303240502945762662980700001000000000000000435964386422557660060955397130324050294576266298070000100000000000000043596438642255766006095539713032405029457626629807000010000000000000004359643864225576600609553971303240502945762662980700001000000000000000435964386422557660060955397130324050294576266298070000100000000000000072659991933739344492087445802060718619196073347374000010000000000000007265999193373934449208744580206071861919607334737400001000000000000000726599919337393444920874458020607186191960733473740000100000000000000072659991933739344492087445802060718619196073347374000010000000000000007265999193373934449208744580206071861919607334737400001000000000000000726599919337393444920874458020607186191960733473740000100000000000000072659991933739344492087445802060718619196073347374
 100000999989580895456303597092149229318924011853188008619834368483000009999999963542034978670695526637573613790086355135989923345693629700001000000000062499833629280577241755900963293880089665746774952505810000100000000006249983362928057724175590096329388008966574677495250581000010000000000624998336292805772417559009632938800896657467749525058100001000000000062499833629280577241755900963293880089665746774952505810000100000000006249983362928057724175590096329388008966574677495250581000010000000000624998336292805772417559009632938800896657467749525058100001000000000062499833629280577241755900963293880089665746774952505810000100000000010416517838226873308051830014805976580413259135703172013000010000000001041651783822687330805183001480597658041325913570317201300001000000000104165178382268733080518300148059765804132591357031720130000100000000010416517838226873308051830014805976580413259135703172013000010000000001041651783822687330805183001480597658041325913570317201300001000000000104165178382268733080518300148059765804132591357031720130000100000000010416517838226873308051830014805976580413259135703172013
opaque symFh10 : symmTest Fh10=true := by decide +kernel
opaque certFh10 : Horner tF 5 10 Fh10 :=
  Horner.lift (m:=1) (d:=122880) tinyF (by decide) (by norm_num [tF,P,T])
    certFh9 symFh9 symFh10 (by decide +kernel)

end
end Metronome.Certified.HalfStep.Concrete.Rows
end

/- TF15 -/
section
namespace Metronome.Certified.HalfStep.Concrete.Rows
noncomputable section
def Fh11 : Pack := rotationRows 100000000000000003179645061628587092623612388735671602040079039999000010000000000000011126041392149065117853211990912145395338869316089200000999999999999999980926644272172317020511441698670404082050339658260000099999999999999998092664427217231702051144169867040408205033965826000009999999999999999809266442721723170205114416986704040820503396582600000999999999999999980926644272172317020511441698670404082050339658260000099999999999999998092664427217231702051144169867040408205033965826000009999999999999999809266442721723170205114416986704040820503396582600001000000000097655754085938206818983920163019534898722947772663281850000099999999999999996821144335343052080012942523767724771859773042989000009999999999999999682114433534305208001294252376772477185977304298900000999999999999999968211443353430520800129425237677247718597730429890000099999999999999996821144335343052080012942523767724771859773042989000009999999999999999682114433534305208001294252376772477185977304298900000999999999999999968211443353430520800129425237677247718597730429890000100000999999999917348617252192884072928188511886898437035636828311
 100000000000390729749051457965471244146822730447478892537690794618000010000000001367164710231377661870229651459874641087287021491718041800000999999999997656268723631571278210194134343290518855634473540832580000099999999999765626872363157127821019413434329051885563447354083258000009999999999976562687236315712782101941343432905188556344735408325800000999999999997656268723631571278210194134343290518855634473540832580000099999999999765626872363157127821019413434329051885563447354083258000009999999999976562687236315712782101941343432905188556344735408325800001000009999939062010102784378988529983495856469973600966798784511640000099999999999609383418698036307948232334153008806934652645968400448000009999999999960938341869803630794823233415300880693465264596840044800000999999999996093834186980363079482323341530088069346526459684004480000099999999999609383418698036307948232334153008806934652645968400448000009999999999960938341869803630794823233415300880693465264596840044800000999999999996093834186980363079482323341530088069346526459684004480000099999999989843806102768642843281542368995225184102766073736038089
 100000000009765523250932190464815353019817567617303253789146678070000010000099999999643965185338581011002320054822168812061874901595172800001000000000000000610349937785943137126522470344666797750642058349150000100000000000000061034993778594313712652247034466679775064205834915000010000000000000006103499377859431371265224703446667977506420583491500001000000000000000610349937785943137126522470344666797750642058349150000100000000000000061034993778594313712652247034466679775064205834915000010000000000000006103499377859431371265224703446667977506420583491500001000000000000000610349937785943137126522470344666797750642058349150000100000000000000101723807013934309648943652488339615043098233747101000010000000000000010172380701393430964894365248833961504309823374710100001000000000000001017238070139343096489436524883396150430982337471010000100000000000000101723807013934309648943652488339615043098233747101000010000000000000010172380701393430964894365248833961504309823374710100001000000000000001017238070139343096489436524883396150430982337471010000100000000000000101723807013934309648943652488339615043098233747101
 100000999987496586980458440021554210877810904788642790916885837574000009999999956250515650117689740054656870419390851827602587544600462600001000000000074999767056477142508549087459466577992938747589883146450000100000000007499976705647714250854908745946657799293874758988314645000010000000000749997670564771425085490874594665779929387475898831464500001000000000074999767056477142508549087459466577992938747589883146450000100000000007499976705647714250854908745946657799293874758988314645000010000000000749997670564771425085490874594665779929387475898831464500001000000000074999767056477142508549087459466577992938747589883146450000100000000012499791636401167194242099670490282432798052767924279239000010000000001249979163640116719424209967049028243279805276792427923900001000000000124997916364011671942420996704902824327980527679242792390000100000000012499791636401167194242099670490282432798052767924279239000010000000001249979163640116719424209967049028243279805276792427923900001000000000124997916364011671942420996704902824327980527679242792390000100000000012499791636401167194242099670490282432798052767924279239
opaque symFh11 : symmTest Fh11=true := by decide +kernel
opaque certFh11 : Horner tF 4 11 Fh11 :=
  Horner.lift (m:=1) (d:=102400) tinyF (by decide) (by norm_num [tF,P,T])
    certFh10 symFh10 symFh11 (by decide +kernel)
def Fh12 : Pack := rotationRows 100000000000000004769650256975805242568898276644658782701324922983000010000000000000016689022341691621849001826800047297864835046649068800000999999999999999971389999067768204079714283866495245591499444257090000099999999999999997138999906776820407971428386649524559149944425709000009999999999999999713899990677682040797142838664952455914994442570900000999999999999999971389999067768204079714283866495245591499444257090000099999999999999997138999906776820407971428386649524559149944425709000009999999999999999713899990677682040797142838664952455914994442570900001000000000122069568628053012504626324828900095904174482433676742970000099999999999999995231731185278763524758695485266220787776521557231000009999999999999999523173118527876352475869548526622078777652155723100000999999999999999952317311852787635247586954852662207877765215572310000099999999999999995231731185278763524758695485266220787776521557231000009999999999999999523173118527876352475869548526622078777652155723100000999999999999999952317311852787635247586954852662207877765215572310000100000999999999876023023715437534708026640246523744923129468673536
 100000000000488438372943277663643182742536619547317998618491958412000010000000001708950189519512615986424534940166760187725938089137031900000999999999997070340586993247642164643412772818319024421257396211720000099999999999707034058699324764216464341277281831902442125739621172000009999999999970703405869932476421646434127728183190244212573962117200000999999999997070340586993247642164643412772818319024421257396211720000099999999999707034058699324764216464341277281831902442125739621172000009999999999970703405869932476421646434127728183190244212573962117200001000009999923827390157086182388023129023450693248908440226327883230000099999999999511731378280232475754899304302994276136090582030106568000009999999999951173137828023247575489930430299427613609058203010656800000999999999995117313782802324757548993043029942761360905820301065680000099999999999511731378280232475754899304302994276136090582030106568000009999999999951173137828023247575489930430299427613609058203010656800000999999999995117313782802324757548993043029942761360905820301065680000099999999987304771654474838002112674792841371335243201488606857979
 100000000012206878620446538799316669362925754527646345737193809642000010000099999999465948677369600704834651573125236704734223664398737800001000000000000000915524500201136993512562102776691625890365571165570000100000000000000091552450020113699351256210277669162589036557116557000010000000000000009155245002011369935125621027766916258903655711655700001000000000000000915524500201136993512562102776691625890365571165570000100000000000000091552450020113699351256210277669162589036557116557000010000000000000009155245002011369935125621027766916258903655711655700001000000000000000915524500201136993512562102776691625890365571165570000100000000000000152585347124037685476588130743289580478491855077201000010000000000000015258534712403768547658813074328958047849185507720100001000000000000001525853471240376854765881307432895804784918550772010000100000000000000152585347124037685476588130743289580478491855077201000010000000000000015258534712403768547658813074328958047849185507720100001000000000000001525853471240376854765881307432895804784918550772010000100000000000000152585347124037685476588130743289580478491855077201
 100000999984369880487288131975758828082925164319025544623271903673000009999999945313273501800525890486685485178691831923708353197707031200001000000000093749650535684503882395768940882295168960036379440574900000100000000009374965053568450388239576894088229516896003637944057490000010000000000937496505356845038823957689408822951689600363794405749000001000000000093749650535684503882395768940882295168960036379440574900000100000000009374965053568450388239576894088229516896003637944057490000010000000000937496505356845038823957689408822951689600363794405749000001000000000093749650535684503882395768940882295168960036379440574900000100000000015624687447035543917590167176595810378859208576814967149000010000000001562468744703554391759016717659581037885920857681496714900001000000000156246874470355439175901671765958103788592085768149671490000100000000015624687447035543917590167176595810378859208576814967149000010000000001562468744703554391759016717659581037885920857681496714900001000000000156246874470355439175901671765958103788592085768149671490000100000000015624687447035543917590167176595810378859208576814967149
opaque symFh12 : symmTest Fh12=true := by decide +kernel
opaque certFh12 : Horner tF 3 12 Fh12 :=
  Horner.lift (m:=1) (d:=81920) tinyF (by decide) (by norm_num [tF,P,T])
    certFh11 symFh11 symFh12 (by decide +kernel)
def Fh13 : Pack := rotationRows 100000000000000007949843309623659890025760783473625444628883764518000010000000000000027814944490877483984154045165041776695763768523586200000999999999999999952316741324759890009190159713099256494538106402930000099999999999999995231674132475989000919015971309925649453810640293000009999999999999999523167413247598900091901597130992564945381064029300000999999999999999952316741324759890009190159713099256494538106402930000099999999999999995231674132475989000919015971309925649453810640293000009999999999999999523167413247598900091901597130992564945381064029300001000000000162759176878095004657916471730615616059460431452477642060000099999999999999992052919568363158785073230864306547463152515983563000009999999999999999205291956836315878507323086430654746315251598356300000999999999999999920529195683631587850732308643065474631525159835630000099999999999999992052919568363158785073230864306547463152515983563000009999999999999999205291956836315878507323086430654746315251598356300000999999999999999920529195683631587850732308643065474631525159835630000100000999999999793371934480384733107302649623069194909557315895294
 100000000000651303536759644269424208414964143150146386107438481518000010000000002278588855601574231045284060793724563327999644136359796500000999999999996093796815262475808147643971137858811644163983776519930000099999999999609379681526247580814764397113785881164416398377651993000009999999999960937968152624758081476439711378588116441639837765199300000999999999996093796815262475808147643971137858811644163983776519930000099999999999609379681526247580814764397113785881164416398377651993000009999999999960937968152624758081476439711378588116441639837765199300001000009999898436275268599388085074988741051904661996265883152893770000099999999999348979381011132029426632206471535957694922076436114051000009999999999934897938101113202942663220647153595769492207643611405100000999999999993489793810111320294266322064715359576949220764361140510000099999999999348979381011132029426632206471535957694922076436114051000009999999999934897938101113202942663220647153595769492207643611405100000999999999993489793810111320294266322064715359576949220764361140510000099999999983073056924875764039623985952425945661674528384998990138
 100000000016275787270190222788606376283009162193429671639723686066000010000099999999109916560901701267748806729901996937368549940644493900001000000000000001525873218354239972044201968438839439598958925446620000100000000000000152587321835423997204420196843883943959895892544662000010000000000000015258732183542399720442019684388394395989589254466200001000000000000001525873218354239972044201968438839439598958925446620000100000000000000152587321835423997204420196843883943959895892544662000010000000000000015258732183542399720442019684388394395989589254466200001000000000000001525873218354239972044201968438839439598958925446620000100000000000000254308063916594139283694127223239101218411597929931000010000000000000025430806391659413928369412722323910121841159792993100001000000000000002543080639165941392836941272232391012184115979299310000100000000000000254308063916594139283694127223239101218411597929931000010000000000000025430806391659413928369412722323910121841159792993100001000000000000002543080639165941392836941272232391012184115979299310000100000000000000254308063916594139283694127223239101218411597929931
 100000999979158134184215645761980543662702408649288014571410039280000009999999927084622565123200622560694583911860379700151752012580192800001000000000124999417445068380901591276847670837007862450308602465290000100000000012499941744506838090159127684767083700786245030860246529000010000000001249994174450683809015912768476708370078624503086024652900001000000000124999417445068380901591276847670837007862450308602465290000100000000012499941744506838090159127684767083700786245030860246529000010000000001249994174450683809015912768476708370078624503086024652900001000000000124999417445068380901591276847670837007862450308602465290000100000000020832812394071535826699739984399767436141711032103860997000010000000002083281239407153582669973998439976743614171103210386099700001000000000208328123940715358266997399843997674361417110321038609970000100000000020832812394071535826699739984399767436141711032103860997000010000000002083281239407153582669973998439976743614171103210386099700001000000000208328123940715358266997399843997674361417110321038609970000100000000020832812394071535826699739984399767436141711032103860997
opaque symFh13 : symmTest Fh13=true := by decide +kernel
opaque certFh13 : Horner tF 2 13 Fh13 :=
  Horner.lift (m:=1) (d:=61440) tinyF (by decide) (by norm_num [tF,P,T])
    certFh12 symFh12 symFh13 (by decide +kernel)
def Fh14 : Pack := rotationRows 100000000000000015900965252921002671489463255960526126620754576135000010000000000000055629610732460308375129005390471791096874991311922800000999999999999999904633711310119038284854589139107881143656347260170000099999999999999990463371131011903828485458913910788114365634726017000009999999999999999046337113101190382848545891391078811436563472601700000999999999999999904633711310119038284854589139107881143656347260170000099999999999999990463371131011903828485458913910788114365634726017000009999999999999999046337113101190382848545891391078811436563472601700001000000000244138145416876674789748170776092310837516162018210037910000099999999999999984105941919217090562173637853308983342161183506741000009999999999999998410594191921709056217363785330898334216118350674100000999999999999999841059419192170905621736378533089833421611835067410000099999999999999984105941919217090562173637853308983342161183506741000009999999999999998410594191921709056217363785330898334216118350674100000999999999999999841059419192170905621736378533089833421611835067410000100000999999999586744553829974707998632469541649064005725790649389
 100000000000977086235748379006216243303155445670376738771172436172000010000000003417854788743690410963722045855393333630195074407609301000000999999999994140718641346079680687698745015803910310115290470809650000099999999999414071864134607968068769874501580391031011529047080965000009999999999941407186413460796806876987450158039103101152904708096500000999999999994140718641346079680687698745015803910310115290470809650000099999999999414071864134607968068769874501580391031011529047080965000009999999999941407186413460796806876987450158039103101152904708096500001000009999847653800557565968454436131780430784273335739919424569490000099999999999023479596987814584963679501439545136746115613105957040000009999999999902347959698781458496367950143954513674611561310595704000000999999999990234795969878145849636795014395451367461156131059570400000099999999999023479596987814584963679501439545136746115613105957040000009999999999902347959698781458496367950143954513674611561310595704000000999999999990234795969878145849636795014395451367461156131059570400000099999999974609655518671278117892690909289227963782613776919679266
 100000000024413553665385356827289110853116765195523664258168247315000010000099999998219839418093828140199235707615035653801273236133119600001000000000000003051743589967489768105255782413838794137266853237360000100000000000000305174358996748976810525578241383879413726685323736000010000000000000030517435899674897681052557824138387941372668532373600001000000000000003051743589967489768105255782413838794137266853237360000100000000000000305174358996748976810525578241383879413726685323736000010000000000000030517435899674897681052557824138387941372668532373600001000000000000003051743589967489768105255782413838794137266853237360000100000000000000508613583839637105144036620712884947171428491994723000010000000000000050861358383963710514403662071288494717142849199472300001000000000000005086135838396371051440366207128849471714284919947230000100000000000000508613583839637105144036620712884947171428491994723000010000000000000050861358383963710514403662071288494717142849199472300001000000000000005086135838396371051440366207128849471714284919947230000100000000000000508613583839637105144036620712884947171428491994723
 100000999968732935151308200632185437412248598493753958325377865279000009999999890627578649945418227742057693103568480255809575557869288700001000000000187498834546920841772489906881702991722899558366708800320000100000000018749883454692084177248990688170299172289955836670880032000010000000001874988345469208417724899068817029917228995583667088003200001000000000187498834546920841772489906881702991722899558366708800320000100000000018749883454692084177248990688170299172289955836670880032000010000000001874988345469208417724899068817029917228995583667088003200001000000000187498834546920841772489906881702991722899558366708800320000100000000031248958068513740900239744419249310478904640680298142181000010000000003124895806851374090023974441924931047890464068029814218100001000000000312489580685137409002397444192493104789046406802981421810000100000000031248958068513740900239744419249310478904640680298142181000010000000003124895806851374090023974441924931047890464068029814218100001000000000312489580685137409002397444192493104789046406802981421810000100000000031248958068513740900239744419249310478904640680298142181
opaque symFh14 : symmTest Fh14=true := by decide +kernel
opaque certFh14 : Horner tF 1 14 Fh14 :=
  Horner.lift (m:=1) (d:=40960) tinyF (by decide) (by norm_num [tF,P,T])
    certFh13 symFh13 symFh14 (by decide +kernel)
def Fh15 : Pack := rotationRows 100000000000000047709288854901318662902505036886995623864197811154000010000000000000166887440856625508347837990520282877618661868867559000000999999999999999713902277409476546908579040283974800308111098167520000099999999999999971390227740947654690857904028397480030811109816752000009999999999999997139022774094765469085790402839748003081110981675200000999999999999999713902277409476546908579040283974800308111098167520000099999999999999971390227740947654690857904028397480030811109816752000009999999999999997139022774094765469085790402839748003081110981675200001000000000488273811220730349900803439264247091346888346471675753150000099999999999999952318339696670634031429663156227789880181426421189000009999999999999995231833969667063403142966315622778988018142642118900000999999999999999523183396966706340314296631562277898801814264211890000099999999999999952318339696670634031429663156227789880181426421189000009999999999999995231833969667063403142966315622778988018142642118900000999999999999999523183396966706340314296631562277898801814264211890000100000999999998760237085872621001850229048305138084169072938326156
 100000000001954696185056411208435929427652710794204548853068536346000010000000006835595587267457336733578667116277878999267820329512645400000999999999988281530978143451300297462862722344100448443541326146850000099999999998828153097814345130029746286272234410044844354132614685000009999999999882815309781434513002974628627223441004484435413261468500000999999999988281530978143451300297462862722344100448443541326146850000099999999998828153097814345130029746286272234410044844354132614685000009999999999882815309781434513002974628627223441004484435413261468500001000009999695305151774533446549421732445449748780138509440098645140000099999999998047001299124414098992858094348463637091606954510322492000009999999999804700129912441409899285809434846363709160695451032249200000999999999980470012991244140989928580943484636370916069545103224920000099999999998047001299124414098992858094348463637091606954510322492000009999999999804700129912441409899285809434846363709160695451032249200000999999999980470012991244140989928580943484636370916069545103224920000099999999949219591567279120056567205025827782899882803118452563929
 100000000048826598287849184970733993429561144951098327829996356341000010000099999994659549738766866124401467660796072679699990701931536600001000000000000009155216530611369227172358734458153892719704998374450000100000000000000915521653061136922717235873445815389271970499837445000010000000000000091552165306113692271723587344581538927197049983744500001000000000000009155216530611369227172358734458153892719704998374450000100000000000000915521653061136922717235873445815389271970499837445000010000000000000091552165306113692271723587344581538927197049983744500001000000000000009155216530611369227172358734458153892719704998374450000100000000000001525828030689147504894518770471157738227765658217683000010000000000000152582803068914750489451877047115773822776565821768300001000000000000015258280306891475048945187704711577382277656582176830000100000000000001525828030689147504894518770471157738227765658217683000010000000000000152582803068914750489451877047115773822776565821768300001000000000000015258280306891475048945187704711577382277656582176830000100000000000001525828030689147504894518770471157738227765658217683
 100000999937448806035003569017042863912814260017700136436363933734000009999999781257736881655651245295972326722047518160977852706164288400001000000000374996501924693122518719546355226240939627826657515441950000100000000037499650192469312251871954635522624093962782665751544195000010000000003749965019246931225187195463552262409396278266575154419500001000000000374996501924693122518719546355226240939627826657515441950000100000000037499650192469312251871954635522624093962782665751544195000010000000003749965019246931225187195463552262409396278266575154419500001000000000374996501924693122518719546355226240939627826657515441950000100000000062496873940731038507278433527920254893707591500155544187000010000000006249687394073103850727843352792025489370759150015554418700001000000000624968739407310385072784335279202548937075915001555441870000100000000062496873940731038507278433527920254893707591500155544187000010000000006249687394073103850727843352792025489370759150015554418700001000000000624968739407310385072784335279202548937075915001555441870000100000000062496873940731038507278433527920254893707591500155544187
opaque symFh15 : symmTest Fh15=true := by decide +kernel
opaque certFh15 : Horner tF 0 15 Fh15 :=
  Horner.lift (m:=1) (d:=20480) tinyF (by decide) (by norm_num [tF,P,T])
    certFh14 symFh14 symFh15 (by decide +kernel)

end
end Metronome.Certified.HalfStep.Concrete.Rows
end

/- SF4 -/
section
namespace Metronome.Certified.HalfStep.Concrete.Rows
noncomputable section
opaque Fzero : Approx Fh15 (U tF) (10^12) := Horner.finish tinyF certFh15
def Fp1 : Pack := rotationRows 100000000000000190939438889499574920114032678391836449983154396827000010000000000000667527494055119423348065473356361990669607301102191800000999999999999998855627420097659176795060566124547985965575760456250000099999999999999885562742009765917679506056612454798596557576045625000009999999999999988556274200976591767950605661245479859655757604562500000999999999999998855627420097659176795060566124547985965575760456250000099999999999999885562742009765917679506056612454798596557576045625000009999999999999988556274200976591767950605661245479859655757604562500001000000000976532744404554453222138230773211895912904027836236431450000099999999999999809281584042358606996978669208327666819533304193458000009999999999999980928158404235860699697866920832766681953330419345800000999999999999998092815840423586069969786692083276668195333041934580000099999999999999809281584042358606996978669208327666819533304193458000009999999999999980928158404235860699697866920832766681953330419345800000999999999999998092815840423586069969786692083276668195333041934580000100000999999995041003136693816528886199844332721861112196118303825
 100000000003912534385135072791486378913318169851159319379736590656000010000000013670506885680825590385143905046121809384181573539490580600000999999999976563624778221235407046503198844771160360876147232248410000099999999997656362477822123540704650319884477116036087614723224841000009999999999765636247782212354070465031988447711603608761472322484100000999999999976563624778221235407046503198844771160360876147232248410000099999999997656362477822123540704650319884477116036087614723224841000009999999999765636247782212354070465031988447711603608761472322484100001000009999390595608727467136648488533983008552283352965419087766960000099999999996094255327063468636829422235358781313948780135698385638000009999999999609425532706346863682942223535878131394878013569838563800000999999999960942553270634686368294222353587813139487801356983856380000099999999996094255327063468636829422235358781313948780135698385638000009999999999609425532706346863682942223535878131394878013569838563800000999999999960942553270634686368294222353587813139487801356983856380000099999999898440866449350033080533278664094204177456973909650788118
 100000000097650139818645496260982324339509915385884651621494302901000010000099999978638702961616306810578540446642521321453503170579147400001000000000000036620637824563296598678748947596045690689533550844690000100000000000003662063782456329659867874894759604569068953355084469000010000000000000366206378245632965986787489475960456906895335508446900001000000000000036620637824563296598678748947596045690689533550844690000100000000000003662063782456329659867874894759604569068953355084469000010000000000000366206378245632965986787489475960456906895335508446900001000000000000036620637824563296598678748947596045690689533550844690000100000000000006103108517075377584896598613543881057550695324362897000010000000000000610310851707537758489659861354388105755069532436289700001000000000000061031085170753775848965986135438810575506953243628970000100000000000006103108517075377584896598613543881057550695324362897000010000000000000610310851707537758489659861354388105755069532436289700001000000000000061031085170753775848965986135438810575506953243628970000100000000000006103108517075377584896598613543881057550695324362897
 100000999874795233439609015626353173254864266208561520263132507412000009999999562530962434974983953865857476392443483714448309993505781600001000000000749985980242518900448405431634379835211079181844552826530000100000000074998598024251890044840543163437983521107918184455282653000010000000007499859802425189004484054316343798352110791818445528265300001000000000749985980242518900448405431634379835211079181844552826530000100000000074998598024251890044840543163437983521107918184455282653000010000000007499859802425189004484054316343798352110791818445528265300001000000000749985980242518900448405431634379835211079181844552826530000100000000124987491526224691112092744274707399400083945815218199594000010000000012498749152622469111209274427470739940008394581521819959400001000000001249874915262246911120927442747073994000839458152181995940000100000000124987491526224691112092744274707399400083945815218199594000010000000012498749152622469111209274427470739940008394581521819959400001000000001249874915262246911120927442747073994000839458152181995940000100000000124987491526224691112092744274707399400083945815218199594
opaque symFp1 : symmTest Fp1=true := by decide +kernel
opaque certFp1 : Approx Fp1 (U (2*tF)) 4000001000001 := by
  have he := symm_sqr (k:=4000001000001) (m:=2*D) Fzero symFh15 symFp1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact he
def Fp2 : Pack := rotationRows 100000000000000764575919248109361193230772021343711790904067315950000010000000000002669931685506603899047313082199418336202272666290135300000999999999999995422656417656728824865277310306288377187760241752870000099999999999999542265641765672882486527731030628837718776024175287000009999999999999954226564176567288248652773103062883771877602417528700000999999999999995422656417656728824865277310306288377187760241752870000099999999999999542265641765672882486527731030628837718776024175287000009999999999999954226564176567288248652773103062883771877602417528700001000000001953005973791759566375086977666880551165267397004501692770000099999999999999237192176461259718280607456313320234714085625123225000009999999999999923719217646125971828060745631332023471408562512322500000999999999999992371921764612597182806074563133202347140856251232250000099999999999999237192176461259718280607456313320234714085625123225000009999999999999923719217646125971828060745631332023471408562512322500000999999999999992371921764612597182806074563133202347140856251232250000100000999999980164450945198728792742831715366790286217344178569576
 100000000007837634698599490486000290472756776418993052463720545778000010000000027338273836105485564534360696771737824708604079701755485200000999999999953129506037447471877828982856568256015534649777760313980000099999999995312950603744747187782898285656825601553464977776031398000009999999999531295060374474718778289828565682560155346497777603139800000999999999953129506037447471877828982856568256015534649777760313980000099999999995312950603744747187782898285656825601553464977776031398000009999999999531295060374474718778289828565682560155346497777603139800001000009998781132447943929700780816337665416643789915556816738813550000099999999992189522352613809880107696130334187135531251486918180289000009999999999218952235261380988010769613033418713553125148691818028900000999999999921895223526138098801076961303341871355312514869181802890000099999999992189522352613809880107696130334187135531251486918180289000009999999999218952235261380988010769613033418713553125148691818028900000999999999921895223526138098801076961303341871355312514869181802890000099999999796888467239079618915481484891377162647842230562492186299
 100000000195288032615297794969072730872606894815109539636742866306000010000099999914558848266124779771953473174407093682246337844612203100001000000000000146480716871837938272973242373389243337962103017556980000100000000000014648071687183793827297324237338924333796210301755698000010000000000001464807168718379382729732423733892433379621030175569800001000000000000146480716871837938272973242373389243337962103017556980000100000000000014648071687183793827297324237338924333796210301755698000010000000000001464807168718379382729732423733892433379621030175569800001000000000000146480716871837938272973242373389243337962103017556980000100000000000024410803981774664219861148180108967645277921520366952000010000000000002441080398177466421986114818010896764527792152036695200001000000000000244108039817746642198611481801089676452779215203669520000100000000000024410803981774664219861148180108967645277921520366952000010000000000002441080398177466421986114818010896764527792152036695200001000000000000244108039817746642198611481801089676452779215203669520000100000000000024410803981774664219861148180108967645277921520366952
 100000999749181008195152481699578082465593700472295715582299744754000009999999125123968993719318656504917068473703374156382713487679532500001000000001499943701334747240468083541133279278917610488730271398990000100000000149994370133474724046808354113327927891761048873027139899000010000000014999437013347472404680835411332792789176104887302713989900001000000001499943701334747240468083541133279278917610488730271398990000100000000149994370133474724046808354113327927891761048873027139899000010000000014999437013347472404680835411332792789176104887302713989900001000000001499943701334747240468083541133279278917610488730271398990000100000000249949932215821582304314154941913031540192951585844621579000010000000024994993221582158230431415494191303154019295158584462157900001000000002499499322158215823043141549419130315401929515858446215790000100000000249949932215821582304314154941913031540192951585844621579000010000000024994993221582158230431415494191303154019295158584462157900001000000002499499322158215823043141549419130315401929515858446215790000100000000249949932215821582304314154941913031540192951585844621579
opaque symFp2 : symmTest Fp2=true := by decide +kernel
opaque certFp2 : Approx Fp2 (U (4*tF)) 16000005000005 := by
  have he := symm_sqr (k:=16000005000005) (m:=2*D) certFp1 symFp1 symFp2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show 2*(2*tF)=(4*tF) by unfold tF; ring] at he
def Fp3 : Pack := rotationRows 100000000000003064847320078768003381645556068673042479579668329175000010000000000010678298244971280836268740096493217576356665704931087100000999999999999981691803625489378023015659079806604594890199445418910000099999999999998169180362548937802301565907980660459489019944541891000009999999999999816918036254893780230156590798066045948901994454189100000999999999999981691803625489378023015659079806604594890199445418910000099999999999998169180362548937802301565907980660459489019944541891000009999999999999816918036254893780230156590798066045948901994454189100001000000003905773864563008822893592006827999241219235059763132619380000099999999999996949296039940044137976882205810999125256916653775702000009999999999999694929603994004413797688220581099912525691665377570200000999999999999969492960399400441379768822058109991252569166537757020000099999999999996949296039940044137976882205810999125256916653775702000009999999999999694929603994004413797688220581099912525691665377570200000999999999999969492960399400441379768822058109991252569166537757020000100000999999920661311812724720800787148911586174173607575895344568
 100000000015725516039419059021965279297783076597656410398913070057000010000000054665565699392711747609071638863505476624953096523157153400000999999999906268079536408029532950408045701359497138572595687950560000099999999990626807953640802953295040804570135949713857259568795056000009999999999062680795364080295329504080457013594971385725956879505600000999999999906268079536408029532950408045701359497138572595687950560000099999999990626807953640802953295040804570135949713857259568795056000009999999999062680795364080295329504080457013594971385725956879505600001000009997562029896038505876190237116011407450478837977449891318930000099999999984383097762668104848595106537273874917647667238191698923000009999999998438309776266810484859510653727387491764766723819169892300000999999999843830977626681048485951065372738749176476672381916989230000099999999984383097762668104848595106537273874917647667238191698923000009999999998438309776266810484859510653727387491764766723819169892300000999999999843830977626681048485951065372738749176476672381916989230000099999999593803880486729771497038207420381931456183650281822978875
 100000000390526917230573495680894109567098797083073142354545071613000010000099999658267754283847768083292178697665711852557501500430691800001000000000000585908063398403408293121466451865357520488079510919460000100000000000058590806339840340829312146645186535752048807951091946000010000000000005859080633984034082931214664518653575204880795109194600001000000000000585908063398403408293121466451865357520488079510919460000100000000000058590806339840340829312146645186535752048807951091946000010000000000005859080633984034082931214664518653575204880795109194600001000000000000585908063398403408293121466451865357520488079510919460000100000000000097630155382594567645885623739366560698118086445084225000010000000000009763015538259456764588562373936656069811808644508422500001000000000000976301553825945676458856237393665606981180864450842250000100000000000097630155382594567645885623739366560698118086445084225000010000000000009763015538259456764588562373936656069811808644508422500001000000000000976301553825945676458856237393665606981180864450842250000100000000000097630155382594567645885623739366560698118086445084225
 100000999496724628913479558504720668942150849082202526467412920998000009999998250496829797243782883607115043109671872869330083430149279900001000000002999773048491940418688156500426477394610407179302292606090000100000000299977304849194041868815650042647739461040717930229260609000010000000029997730484919404186881565004264773946104071793022926060900001000000002999773048491940418688156500426477394610407179302292606090000100000000299977304849194041868815650042647739461040717930229260609000010000000029997730484919404186881565004264773946104071793022926060900001000000002999773048491940418688156500426477394610407179302292606090000100000000499799457823019078835282940698180621500570999739640293974000010000000049979945782301907883528294069818062150057099973964029397400001000000004997994578230190788352829406981806215005709997396402939740000100000000499799457823019078835282940698180621500570999739640293974000010000000049979945782301907883528294069818062150057099973964029397400001000000004997994578230190788352829406981806215005709997396402939740000100000000499799457823019078835282940698180621500570999739640293974
opaque symFp3 : symmTest Fp3=true := by decide +kernel
opaque certFp3 : Approx Fp3 (U (8*tF)) 64000021000021 := by
  have he := symm_sqr (k:=64000021000021) (m:=2*D) certFp2 symFp2 symFp3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show 2*(4*tF)=(8*tF) by unfold tF; ring] at he
def Fp4 : Pack := rotationRows 100000000000012311711719524847360065956641505729243607596058878047000010000000000042701730279268328438269507324777408360881701238348867200000999999999999926776703026940157424591208228990611786038898185424020000099999999999992677670302694015742459120822899061178603889818542402000009999999999999267767030269401574245912082289906117860388981854240200000999999999999926776703026940157424591208228990611786038898185424020000099999999999992677670302694015742459120822899061178603889818542402000009999999999999267767030269401574245912082289906117860388981854240200001000000007810595213541962958818130851829539786139434244225915576040000099999999999987801412614847889621800024363686171750670517985981943000009999999999998780141261484788962180002436368617175067051798598194300000999999999999878014126148478896218000243636861717506705179859819430000099999999999987801412614847889621800024363686171750670517985981943000009999999999998780141261484788962180002436368617175067051798598194300000999999999999878014126148478896218000243636861717506705179859819430000100000999999682673325012389134961660389417871406080136058067338313
 100000000031651881806832189878812524245062301669417601199888237253000010000000109287025764138273080504402101350846550330744656266620033500000999999999812572761080095275235184270487812301835582376715920073530000099999999981257276108009527523518427048781230183558237671592007353000009999999998125727610800952752351842704878123018355823767159200735300000999999999812572761080095275235184270487812301835582376715920073530000099999999981257276108009527523518427048781230183558237671592007353000009999999998125727610800952752351842704878123018355823767159200735300001000009995123120418100709076492159117765567676862288108920095546020000099999999968782457825657799389827711707362573353012611922676709017000009999999996878245782565779938982771170736257335301261192267670901700000999999999687824578256577993898277117073625733530126119226767090170000099999999968782457825657799389827711707362573353012611922676709017000009999999996878245782565779938982771170736257335301261192267670901700000999999999687824578256577993898277117073625733530126119226767090170000099999999187715614141764197523757085645231493800247791389903693815
 100000000780855963777243326192213646616438342159719591132934123637000010000099998633331024227256320889361892648456800770993949630430416600001000000000002343511762556613314679173210751525144999864453154091120000100000000000234351176255661331467917321075152514499986445315409112000010000000000023435117625566133146791732107515251449998644531540911200001000000000002343511762556613314679173210751525144999864453154091120000100000000000234351176255661331467917321075152514499986445315409112000010000000000023435117625566133146791732107515251449998644531540911200001000000000002343511762556613314679173210751525144999864453154091120000100000000000390415819696167574292749781255107733585204125607761071000010000000000039041581969616757429274978125510773358520412560776107100001000000000003904158196961675742927497812551077335852041256077610710000100000000000390415819696167574292749781255107733585204125607761071000010000000000039041581969616757429274978125510773358520412560776107100001000000000003904158196961675742927497812551077335852041256077610710000100000000000390415819696167574292749781255107733585204125607761071
 100000998986903294936752690855671168107344532747328859050836940462000009999996501994946430680446763721422133009876588666218440864227035900001000000005999078142972546941873454698800940373811138605256989338260000100000000599907814297254694187345469880094037381113860525698933826000010000000059990781429725469418734546988009403738111386052569893382600001000000005999078142972546941873454698800940373811138605256989338260000100000000599907814297254694187345469880094037381113860525698933826000010000000059990781429725469418734546988009403738111386052569893382600001000000005999078142972546941873454698800940373811138605256989338260000100000000999195664129264211021754533498064882745881094000151954592000010000000099919566412926421102175453349806488274588109400015195459200001000000009991956641292642110217545334980648827458810940001519545920000100000000999195664129264211021754533498064882745881094000151954592000010000000099919566412926421102175453349806488274588109400015195459200001000000009991956641292642110217545334980648827458810940001519545920000100000000999195664129264211021754533498064882745881094000151954592
opaque symFp4 : symmTest Fp4=true := by decide +kernel
opaque certFp4 : Approx Fp4 (U (16*tF)) 256000085000085 := by
  have he := symm_sqr (k:=256000085000085) (m:=2*D) certFp3 symFp3 symFp4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show 2*(8*tF)=(16*tF) by unfold tF; ring] at he

end
end Metronome.Certified.HalfStep.Concrete.Rows
end

/- SF8 -/
section
namespace Metronome.Certified.HalfStep.Concrete.Rows
noncomputable section
def Fp5 : Pack := rotationRows 100000000000049664997744966369513002581863223479047153007874492378000010000000000170714664481376870136569379587940343606141697653179324700000999999999999707183757789059743906379375560059203191320414764648780000099999999999970718375778905974390637937556005920319132041476464878000009999999999997071837577890597439063793755600592031913204147646487800000999999999999707183757789059743906379375560059203191320414764648780000099999999999970718375778905974390637937556005920319132041476464878000009999999999997071837577890597439063793755600592031913204147646487800001000000015617378898441201118668915448388568102194521013631213757860000099999999999951239634430092024738531033655364379714818113587297592000009999999999995123963443009202473853103365536437971481811358729759200000999999999999512396344300920247385310336553643797148181135872975920000099999999999951239634430092024738531033655364379714818113587297592000009999999999995123963443009202473853103365536437971481811358729759200000999999999999512396344300920247385310336553643797148181135872975920000100000999998730918138026004476769423894321657834386777093905738003
 100000000064106063451651953656918465389662191212535736870931649605000010000000218396208823933647344434700578239757217660119630399497255400000999999999625294585248598374667724853148520881616387469520615048500000099999999962529458524859837466772485314852088161638746952061504850000009999999996252945852485983746677248531485208816163874695206150485000000999999999625294585248598374667724853148520881616387469520615048500000099999999962529458524859837466772485314852088161638746952061504850000009999999996252945852485983746677248531485208816163874695206150485000001000009990242488341474510263833028340347378990368309243393929987160000099999999937630364817382909070056590468661206303206548064123678763000009999999993763036481738290907005659046866120630320654806412367876300000999999999376303648173829090700565904686612063032065480641236787630000099999999937630364817382909070056590468661206303206548064123678763000009999999993763036481738290907005659046866120630320654806412367876300000999999999376303648173829090700565904686612063032065480641236787630000099999998375863193349041703177555683567360402004073578742478767856
 100000001560910225191489460054312030188283676857255644897792147041000010000099994535422016394145715073299087057133751937309069156097791400001000000000009373050205348361654927403437139824453976475377957380740000100000000000937305020534836165492740343713982445397647537795738074000010000000000093730502053483616549274034371398244539764753779573807400001000000000009373050205348361654927403437139824453976475377957380740000100000000000937305020534836165492740343713982445397647537795738074000010000000000093730502053483616549274034371398244539764753779573807400001000000000009373050205348361654927403437139824453976475377957380740000100000000001560819789544017098391491470518311712970438378543353825000010000000000156081978954401709839149147051831171297043837854335382500001000000000015608197895440170983914914705183117129704383785433538250000100000000001560819789544017098391491470518311712970438378543353825000010000000000156081978954401709839149147051831171297043837854335382500001000000000015608197895440170983914914705183117129704383785433538250000100000000001560819789544017098391491470518311712970438378543353825
 100000997947651577324584702407551559525808146226797206532969836362000009999993008040750062251358398864990293328830475984405444931004568200001000000011996200224808371682450047060711478370212773803510205959120000100000001199620022480837168245004706071147837021277380351020595912000010000000119962002248083716824500470607114783702127738035102059591200001000000011996200224808371682450047060711478370212773803510205959120000100000001199620022480837168245004706071147837021277380351020595912000010000000119962002248083716824500470607114783702127738035102059591200001000000011996200224808371682450047060711478370212773803510205959120000100000001996765337818821918577688691001049208847178236620795403478000010000000199676533781882191857768869100104920884717823662079540347800001000000019967653378188219185776886910010492088471782366207954034780000100000001996765337818821918577688691001049208847178236620795403478000010000000199676533781882191857768869100104920884717823662079540347800001000000019967653378188219185776886910010492088471782366207954034780000100000001996765337818821918577688691001049208847178236620795403478
opaque symFp5 : symmTest Fp5=true := by decide +kernel
opaque certFp5 : Approx Fp5 (U (32*tF)) 1024000341000341 := by
  have he := symm_sqr (k:=1024000341000341) (m:=2*D) certFp4 symFp4 symFp5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show 2*(16*tF)=(32*tF) by unfold tF; ring] at he
def Fp6 : Pack := rotationRows 100000000000201998296188125828885468509598922478931599150241135485000010000000000682111742235199068764402836437847800781073378218063351800000999999999998829367173857467563958437370114720701800438982643702360000099999999999882936717385746756395843737011472070180043898264370236000009999999999988293671738574675639584373701147207018004389826437023600000999999999998829367173857467563958437370114720701800438982643702360000099999999999882936717385746756395843737011472070180043898264370236000009999999999988293671738574675639584373701147207018004389826437023600001000000031219499979192389826417910389010999882861825541740559029140000099999999999805232904748417348905083511788588745909706663589391758000009999999999980523290474841734890508351178858874590970666358939175800000999999999998052329047484173489050835117885887459097066635893917580000099999999999805232904748417348905083511788588745909706663589391758000009999999999980523290474841734890508351178858874590970666358939175800000999999999998052329047484173489050835117885887459097066635893917580000100000999994925474703248573757280064673563894398016900221071875539
 100000000131412464332173328153877272725018610063068799572417665070000010000000436069714184374681131816355262240462193403230265829610433800000999999999251206627284241668153276306531976262706468408504885506840000099999999925120662728424166815327630653197626270646840850488550684000009999999992512066272842416681532763065319762627064684085048855068400000999999999251206627284241668153276306531976262706468408504885506840000099999999925120662728424166815327630653197626270646840850488550684000009999999992512066272842416681532763065319762627064684085048855068400001000009980470006678058123816924654947165198221931525282424961148590000099999999875525716372792915777370911902348395874561890311498598211000009999999987552571637279291577737091190234839587456189031149859821100000999999998755257163727929157773709119023483958745618903114985982110000099999999875525716372792915777370911902348395874561890311498598211000009999999987552571637279291577737091190234839587456189031149859821100000999999998755257163727929157773709119023483958745618903114985982110000099999996753458655170939679891975716738259879658559380035707065533
 100000003118532042739032191732111846064128214933616755506020219176000010000099978158756753788393506505593996687005533020845141057201892900001000000000037483699934987550762807370481249135521651107500944303630000100000000003748369993498755076280737048124913552165110750094430363000010000000000374836999349875507628073704812491355216511075009443036300001000000000037483699934987550762807370481249135521651107500944303630000100000000003748369993498755076280737048124913552165110750094430363000010000000000374836999349875507628073704812491355216511075009443036300001000000000037483699934987550762807370481249135521651107500944303630000100000000006236450214721820057274540218860322749998385172279436359000010000000000623645021472182005727454021886032274999838517227943635900001000000000062364502147218200572745402188603227499983851722794363590000100000000006236450214721820057274540218860322749998385172279436359000010000000000623645021472182005727454021886032274999838517227943635900001000000000062364502147218200572745402188603227499983851722794363590000100000000006236450214721820057274540218860322749998385172279436359
 100000995790916096430102381069311383378260916009785235372892578885000009999986032649851122764561014894051939868012378518743868121959847600001000000023983903108832914994089528319431508582109532483448304421670000100000002398390310883291499408952831943150858210953248344830442167000010000000239839031088329149940895283194315085821095324834483044216700001000000023983903108832914994089528319431508582109532483448304421670000100000002398390310883291499408952831943150858210953248344830442167000010000000239839031088329149940895283194315085821095324834483044216700001000000023983903108832914994089528319431508582109532483448304421670000100000003986923101114282798919463819540484225768258105287585009681000010000000398692310111428279891946381954048422576825810528758500968100001000000039869231011142827989194638195404842257682581052875850096810000100000003986923101114282798919463819540484225768258105287585009681000010000000398692310111428279891946381954048422576825810528758500968100001000000039869231011142827989194638195404842257682581052875850096810000100000003986923101114282798919463819540484225768258105287585009681
opaque symFp6 : symmTest Fp6=true := by decide +kernel
opaque certFp6 : Approx Fp6 (U (64*tF)) 4096001365001365 := by
  have he := symm_sqr (k:=4096001365001365) (m:=2*D) certFp5 symFp5 symFp6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show 2*(32*tF)=(64*tF) by unfold tF; ring] at he
def Fp7 : Pack := rotationRows 100000000000834587818048599227514973969691518390585165285156159400000010000000002722330420119807373108183083443567752632205337781315362700000999999999995322790342867901139167992229726016845485476978612991270000099999999999532279034286790113916799222972601684548547697861299127000009999999999953227903428679011391679922297260168454854769786129912700000999999999995322790342867901139167992229726016845485476978612991270000099999999999532279034286790113916799222972601684548547697861299127000009999999999953227903428679011391679922297260168454854769786129912700001000000062377875499325132515304711252090509107229431375245418079660000099999999999223166285218939708085869150305753491537125682235980860000009999999999922316628521893970808586915030575349153712568223598086000000999999999992231662852189397080858691503057534915371256822359808600000099999999999223166285218939708085869150305753491537125682235980860000009999999999922316628521893970808586915030575349153712568223598086000000999999999992231662852189397080858691503057534915371256822359808600000100000999979716370959617781230955107874244826609527893472027205514
 100000000275554280759625226408421540975105994819582418761281653704000010000000869158417954495034370688985492346110526411278842139750268000000999999998505052129295905740333319635321200021048517778334381013380000099999999850505212929590574033331963532120002104851777833438101338000009999999985050521292959057403333196353212000210485177783343810133800000999999998505052129295905740333319635321200021048517778334381013380000099999999850505212929590574033331963532120002104851777833438101338000009999999985050521292959057403333196353212000210485177783343810133800001000009960880452550650535387062686066644120897998057917272210206880000099999999752136744407286057208743490636357081022191086918670200797000009999999975213674440728605720874349063635708102219108691867020079700000999999997521367444072860572087434906363570810221910869186702007970000099999999752136744407286057208743490636357081022191086918670200797000009999999975213674440728605720874349063635708102219108691867020079700000999999997521367444072860572087434906363570810221910869186702007970000099999993513881473509059595792189164650278771983796497091989691958
 100000006223260253181071631890806339296425960261551174816243372812000010000099912776126547326243728515263839864116099988911217538395404200001000000000149858392203928149573135857796680279300420402295308708980000100000000014985839220392814957313585779668027930042040229530870898000010000000001498583922039281495731358577966802793004204022953087089800001000000000149858392203928149573135857796680279300420402295308708980000100000000014985839220392814957313585779668027930042040229530870898000010000000001498583922039281495731358577966802793004204022953087089800001000000000149858392203928149573135857796680279300420402295308708980000100000000024889878126809667411274816762912619452637305945429169031000010000000002488987812680966741127481676291261945263730594542916903100001000000000248898781268096674112748167629126194526373059454291690310000100000000024889878126809667411274816762912619452637305945429169031000010000000002488987812680966741127481676291261945263730594542916903100001000000000248898781268096674112748167629126194526373059454291690310000100000000024889878126809667411274816762912619452637305945429169031
 100000991166184176383200736652968328117522979685515379674861080694000009999972134480188184784047787354914016086365399691936248169943281200001000000047928446280486109988161972514637827114832363213080243705010000100000004792844628048610998816197251463782711483236321308024370501000010000000479284462804861099881619725146378271148323632130802437050100001000000047928446280486109988161972514637827114832363213080243705010000100000004792844628048610998816197251463782711483236321308024370501000010000000479284462804861099881619725146378271148323632130802437050100001000000047928446280486109988161972514637827114832363213080243705010000100000007946591249869668885674870724501450153384331692270992002450000010000000794659124986966888567487072450145015338433169227099200245000001000000079465912498696688856748707245014501533843316922709920024500000100000007946591249869668885674870724501450153384331692270992002450000010000000794659124986966888567487072450145015338433169227099200245000001000000079465912498696688856748707245014501533843316922709920024500000100000007946591249869668885674870724501450153384331692270992002450
opaque symFp7 : symmTest Fp7=true := by decide +kernel
opaque certFp7 : Approx Fp7 (U (128*tF)) 16384005461005461 := by
  have he := symm_sqr (k:=16384005461005461) (m:=2*D) certFp6 symFp6 symFp7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show 2*(64*tF)=(128*tF) by unfold tF; ring] at he
def Fp8 : Pack := rotationRows 100000000003549275696301241934545453255575925440217937933530079155000010000000010838148604039755395881551013991818338800907139516167498800000999999999981337942533993701460153509991235720867884112607086756100000099999999998133794253399370146015350999123572086788411260708675610000009999999999813379425339937014601535099912357208678841126070867561000000999999999981337942533993701460153509991235720867884112607086756100000099999999998133794253399370146015350999123572086788411260708675610000009999999999813379425339937014601535099912357208678841126070867561000001000000124510514620174020614656836747639682731823578836580992025490000099999999996911171832786027073079406577147307961167107962129506532000009999999999691117183278602707307940657714730796116710796212950653200000999999999969111718327860270730794065771473079611671079621295065320000099999999996911171832786027073079406577147307961167107962129506532000009999999999691117183278602707307940657714730796116710796212950653200000999999999969111718327860270730794065771473079611671079621295065320000100000999918982132871758080200046897788687109262724650201830049122
 100000000601432582250643895576268361203129387052653644889137223919000010000001725678836735862195661084978721239212826256007228914421257000000999999997022002375545986000149984853397464425103073171093189718070000099999999702200237554598600014998485339746442510307317109318971807000009999999970220023755459860001499848533974644251030731710931897180700000999999997022002375545986000149984853397464425103073171093189718070000099999999702200237554598600014998485339746442510307317109318971807000009999999970220023755459860001499848533974644251030731710931897180700001000009921525205979351690383501649822923794231545231759105851982340000099999999508815109536354288236531797937665224248567015245315775459000009999999950881510953635428823653179793766522424856701524531577545900000999999995088151095363542882365317979376652242485670152453157754590000099999999508815109536354288236531797937665224248567015245315775459000009999999950881510953635428823653179793766522424856701524531577545900000999999995088151095363542882365317979376652242485670152453157754590000099999987055897441772351596916863474172820523152997542847925248520
 100000012386146254109800846967205222813580233543763232188945589098000010000099652305601044020302667781243719978522975793836512078922330900001000000000598688488536423065308839462333001419276488948395568658330000100000000059868848853642306530883946233300141927648894839556865833000010000000005986884885364230653088394623330014192764889483955686583300001000000000598688488536423065308839462333001419276488948395568658330000100000000059868848853642306530883946233300141927648894839556865833000010000000005986884885364230653088394623330014192764889483955686583300001000000000598688488536423065308839462333001419276488948395568658330000100000000099091644379792049333774180699353767669036865275576388561000010000000009909164437979204933377418069935376766903686527557638856100001000000000990916443797920493337741806993537676690368652755763885610000100000000099091644379792049333774180699353767669036865275576388561000010000000009909164437979204933377418069935376766903686527557638856100001000000000990916443797920493337741806993537676690368652755763885610000100000000099091644379792049333774180699353767669036865275576388561
 100000980685552082858677788388437256943726570561663118474014791698000009999944568736253464661665987186869103794692813036636736289489359000001000000095656726916165218083888689211130088780302126763599069280280000100000009565672691616521808388868921113008878030212676359906928028000010000000956567269161652180838886892111300887803021267635990692802800001000000095656726916165218083888689211130088780302126763599069280280000100000009565672691616521808388868921113008878030212676359906928028000010000000956567269161652180838886892111300887803021267635990692802800001000000095656726916165218083888689211130088780302126763599069280280000100000015777635078727882931758491234022758517268626351807217565778000010000001577763507872788293175849123402275851726862635180721756577800001000000157776350787278829317584912340227585172686263518072175657780000100000015777635078727882931758491234022758517268626351807217565778000010000001577763507872788293175849123402275851726862635180721756577800001000000157776350787278829317584912340227585172686263518072175657780000100000015777635078727882931758491234022758517268626351807217565778
opaque symFp8 : symmTest Fp8=true := by decide +kernel
opaque certFp8 : Approx Fp8 (U (256*tF)) 65536021845021845 := by
  have he := symm_sqr (k:=65536021845021845) (m:=2*D) certFp7 symFp7 symFp8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show 2*(128*tF)=(256*tF) by unfold tF; ring] at he

end
end Metronome.Certified.HalfStep.Concrete.Rows
end

/- SF12 -/
section
namespace Metronome.Certified.HalfStep.Concrete.Rows
noncomputable section
def Fp9 : Pack := rotationRows 100000000015853808346883240820931737836892478938889457617166547006000010000000042907986960987372303781760805411222291870934387156436711900000999999999925792528724067074552917758340427530253814070754034140620000099999999992579252872406707455291775834042753025381407075403414062000009999999999257925287240670745529177583404275302538140707540341406200000999999999925792528724067074552917758340427530253814070754034140620000099999999992579252872406707455291775834042753025381407075403414062000009999999999257925287240670745529177583404275302538140707540341406200001000000248034286055241274727468456998893128692886435027725529287220000099999999987802602017188113128390314636522466251732882939844878146000009999999998780260201718811312839031463652246625173288293984487814600000999999999878026020171881131283903146365224662517328829398448781460000099999999987802602017188113128390314636522466251732882939844878146000009999999998780260201718811312839031463652246625173288293984487814600000999999999878026020171881131283903146365224662517328829398448781460000100000999676875438590136760679706542297851570082767780113452996059
 100000001399143159836205883486168837818632625374568115930590123475000010000003395221515792162561569229304175821408595505702206590147246100000999999994102170761579447923862045112773845729629887754591873758950000099999999410217076157944792386204511277384572962988775459187375895000009999999941021707615794479238620451127738457296298877545918737589500000999999994102170761579447923862045112773845729629887754591873758950000099999999410217076157944792386204511277384572962988775459187375895000009999999941021707615794479238620451127738457296298877545918737589500001000009842127803011398609807625883845055516070360664152145057850120000099999999037357456901261132096356994401436844518759820865570829582000009999999903735745690126113209635699440143684451875982086557082958200000999999990373574569012611320963569944014368445187598208655708295820000099999999037357456901261132096356994401436844518759820865570829582000009999999903735745690126113209635699440143684451875982086557082958200000999999990373574569012611320963569944014368445187598208655708295820000099999974226508104249540366804803070346166728255497725168421314922
 100000024490249506187959858117880185363582632073636789319748176332000010000098619971094851868847216452828881710624162777594699668507484200001000000002386672505296558469090994412505725706771674878441042674310000100000000238667250529655846909099441250572570677167487844104267431000010000000023866725052965584690909944125057257067716748784410426743100001000000002386672505296558469090994412505725706771674878441042674310000100000000238667250529655846909099441250572570677167487844104267431000010000000023866725052965584690909944125057257067716748784410426743100001000000002386672505296558469090994412505725706771674878441042674310000100000000392301595071884546777433241649474032382819971539715992794000010000000039230159507188454677743324164947403238281997153971599279400001000000003923015950718845467774332416494740323828199715397159927940000100000000392301595071884546777433241649474032382819971539715992794000010000000039230159507188454677743324164947403238281997153971599279400001000000003923015950718845467774332416494740323828199715397159927940000100000000392301595071884546777433241649474032382819971539715992794
 100000954919018410746403490908189495101880792363127753263756604018000009999890517576117797002565602814221996710927573731321934750352116300001000000190175167674174620273857768531282657595353083950730105148300000100000019017516767417462027385776853128265759535308395073010514830000010000001901751676741746202738577685312826575953530839507301051483000001000000190175167674174620273857768531282657595353083950730105148300000100000019017516767417462027385776853128265759535308395073010514830000010000001901751676741746202738577685312826575953530839507301051483000001000000190175167674174620273857768531282657595353083950730105148300000100000031042025287242629134347239352464652878587480705888824203393000010000003104202528724262913434723935246465287858748070588882420339300001000000310420252872426291343472393524646528785874807058888242033930000100000031042025287242629134347239352464652878587480705888824203393000010000003104202528724262913434723935246465287858748070588882420339300001000000310420252872426291343472393524646528785874807058888242033930000100000031042025287242629134347239352464652878587480705888824203393
opaque symFp9 : symmTest Fp9=true := by decide +kernel
opaque certFp9 : Approx Fp9 (U (512*tF)) 262144087381087381 := by
  have he := symm_sqr (k:=262144087381087381) (m:=2*D) certFp8 symFp8 symFp9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show 2*(256*tF)=(512*tF) by unfold tF; ring] at he
def Fp10 : Pack := rotationRows 100000000076136152858659111307329539684042575167346906377890889422000010000000167533077099511039957565474111282375465714471065431295173000000999999999707731236989157584859863921049621130010484473756825208340000099999999970773123698915758485986392104962113001048447375682520834000009999999997077312369891575848598639210496211300104844737568252083400000999999999707731236989157584859863921049621130010484473756825208340000099999999970773123698915758485986392104962113001048447375682520834000009999999997077312369891575848598639210496211300104844737568252083400001000000492076961476194985165816352038209183129050131648217255043890000099999999952624434121571976775985979368275328918064904583438914668000009999999995262443412157197677598597936827532891806490458343891466800000999999999526244341215719767759859793682753289180649045834389146680000099999999952624434121571976775985979368275328918064904583438914668000009999999995262443412157197677598597936827532891806490458343891466800000999999999526244341215719767759859793682753289180649045834389146680000100000998715288537368447752819882642754044867870920612218129795212
 100000003539169890928546459802175072575276898079392824453645438445000010000006523436919767026210792821160118586001977868398297663703502400000999999988518570879421608855484819452278261750640869678784299101390000099999998851857087942160885548481945227826175064086967878429910139000009999999885185708794216088554848194522782617506408696787842991013900000999999988518570879421608855484819452278261750640869678784299101390000099999998851857087942160885548481945227826175064086967878429910139000009999999885185708794216088554848194522782617506408696787842991013900001000009680723673768366870067349893215840219940745638450454950005500000099999998165387756367648181287493276432584743576703438824984992451000009999999816538775636764818128749327643258474357670343882498499245100000999999981653877563676481812874932764325847435767034388249849924510000099999998165387756367648181287493276432584743576703438824984992451000009999999816538775636764818128749327643258474357670343882498499245100000999999981653877563676481812874932764325847435767034388249849924510000099999948928464732447065423191844464716628543672738721378942008896
 100000047540863047020447514146786342690581554672938477605351421148000010000094583525237467673883519278203228069679394088663583122627437300001000000009448850486845460084837780561292529691167356326220392532740000100000000944885048684546008483778056129252969116735632622039253274000010000000094488504868454600848377805612925296911673563262203925327400001000000009448850486845460084837780561292529691167356326220392532740000100000000944885048684546008483778056129252969116735632622039253274000010000000094488504868454600848377805612925296911673563262203925327400001000000009448850486845460084837780561292529691167356326220392532740000100000001531730990624100936754884334731724575686532306883943270153000010000000153173099062410093675488433473172457568653230688394327015300001000000015317309906241009367548843347317245756865323068839432701530000100000001531730990624100936754884334731724575686532306883943270153000010000000153173099062410093675488433473172457568653230688394327015300001000000015317309906241009367548843347317245756865323068839432701530000100000001531730990624100936754884334731724575686532306883943270153
 100000885247515488122238899460353369352943235312211361630547446220000009999787942920897059250224936499679752862544799636540297624101463800001000000373174420933460732931040746988108249293936960918311270150810000100000037317442093346073293104074698810824929393696091831127015081000010000003731744209334607329310407469881082492939369609183112701508100001000000373174420933460732931040746988108249293936960918311270150810000100000037317442093346073293104074698810824929393696091831127015081000010000003731744209334607329310407469881082492939369609183112701508100001000000373174420933460732931040746988108249293936960918311270150810000100000059642851837869953927248650606798500589511939641578639574879000010000005964285183786995392724865060679850058951193964157863957487900001000000596428518378699539272486506067985005895119396415786395748790000100000059642851837869953927248650606798500589511939641578639574879000010000005964285183786995392724865060679850058951193964157863957487900001000000596428518378699539272486506067985005895119396415786395748790000100000059642851837869953927248650606798500589511939641578639574879
opaque symFp10 : symmTest Fp10=true := by decide +kernel
opaque certFp10 : Approx Fp10 (U (1024*tF)) 1572864524287524287 := by
  have he := symm_sqr (k:=1572864524287524287) (m:=3*D) certFp9 symFp9 symFp10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show 2*(512*tF)=(1024*tF) by unfold tF; ring] at he
def Fp11 : Pack := rotationRows 100000000396596472133649018544931003233525745210925122172645193543000010000000629443047341772599527870768927511473818579361520850816628800000999999998882871382949228197492105282510295698975682169298717451260000099999999888287138294922819749210528251029569897568216929871745126000009999999988828713829492281974921052825102956989756821692987174512600000999999998882871382949228197492105282510295698975682169298717451260000099999999888287138294922819749210528251029569897568216929871745126000009999999988828713829492281974921052825102956989756821692987174512600001000000967857232082116652196621978462431354767707837436321599860760000099999999823972671211288083258382839002816183101933332531319643406000009999999982397267121128808325838283900281618310193333253131964340600000999999998239726712112880832583828390028161831019333325313196434060000099999999823972671211288083258382839002816183101933332531319643406000009999999982397267121128808325838283900281618310193333253131964340600000999999998239726712112880832583828390028161831019333325313196434060000100000994926557288962952710112478967602518157041480838078684841172
 100000009631404830605903337067494445766174300162057180635977936826000010000011679410250158620696260753647718708466916922478996144196885200000999999978888157739214279863355844681575627039776342631169147340070000099999997888815773921427986335584468157562703977634263116914734007000009999999788881577392142798633558446815756270397763426311691473400700000999999978888157739214279863355844681575627039776342631169147340070000099999997888815773921427986335584468157562703977634263116914734007000009999999788881577392142798633558446815756270397763426311691473400700001000009348529387497230471732418882059620011337932524526429069872040000099999996774738504516899838462002715257910868126168217642658484336000009999999677473850451689983846200271525791086812616821764265848433600000999999967747385045168998384620027152579108681261682176426584843360000099999996774738504516899838462002715257910868126168217642658484336000009999999677473850451689983846200271525791086812616821764265848433600000999999967747385045168998384620027152579108681261682176426584843360000099999899877302434600157438549015397265804961252952690940370243386
 100000087075480196461193983698195969221486818447523054516791482398000010000079423999503006464098220051448415715199818301088218595120677700001000000036511212667567604389785270569449977690409339188300472189320000100000003651121266756760438978527056944997769040933918830047218932000010000000365112126675676043897852705694499776904093391883004721893200001000000036511212667567604389785270569449977690409339188300472189320000100000003651121266756760438978527056944997769040933918830047218932000010000000365112126675676043897852705694499776904093391883004721893200001000000036511212667567604389785270569449977690409339188300472189320000100000005754907861410492338540532744480104903484154162476350323463000010000000575490786141049233854053274448010490348415416247635032346300001000000057549078614104923385405327444801049034841541624763503234630000100000005754907861410492338540532744480104903484154162476350323463000010000000575490786141049233854053274448010490348415416247635032346300001000000057549078614104923385405327444801049034841541624763503234630000100000005754907861410492338540532744480104903484154162476350323463
 100000683805694333286205605980811219498248245901642869676871330608000009999613479947561275476183231038573693836867015211956218220433410100001000000698248155194234973008852384691084484934284146186837699178050000100000069824815519423497300885238469108448493428414618683769917805000010000006982481551942349730088523846910844849342841461868376991780500001000000698248155194234973008852384691084484934284146186837699178050000100000069824815519423497300885238469108448493428414618683769917805000010000006982481551942349730088523846910844849342841461868376991780500001000000698248155194234973008852384691084484934284146186837699178050000100000106783179430021674937241176207713905983240434093679032657236000010000010678317943002167493724117620771390598324043409367903265723600001000001067831794300216749372411762077139059832404340936790326572360000100000106783179430021674937241176207713905983240434093679032657236000010000010678317943002167493724117620771390598324043409367903265723600001000001067831794300216749372411762077139059832404340936790326572360000100000106783179430021674937241176207713905983240434093679032657236
opaque symFp11 : symmTest Fp11=true := by decide +kernel
opaque certFp11 : Approx Fp11 (U (2048*tF)) 12582916194301194297 := by
  have he := symm_sqr (k:=12582916194301194297) (m:=4*D) certFp10 symFp10 symFp11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show 2*(1024*tF)=(2048*tF) by unfold tF; ring] at he
opaque symFp12 : symmTest Fp12=true := by decide +kernel
opaque certFp12 : Approx Fp12 (U P) 150994994331615331565 := by
  have he := symm_sqr (k:=150994994331615331565) (m:=6*D) certFp11 symFp11 symFp12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show 2*(2048*tF)=P by unfold tF; ring] at he

end
end Metronome.Certified.HalfStep.Concrete.Rows
end

/- TG5 -/
section
namespace Metronome.Certified.HalfStep.Concrete.Rows
noncomputable section
def Gh1 : Pack := rotationRows 100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000045612288823790466549364008504231770833333333333333333330000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100001000000000000000000000000000000000000000000000000000000000000
 100000000000182449155295161866197456034016927083333333333333333333000010000000000638572043533066531691096119059244791666666666666666666700000999999999998905305068229028802815263795898437500000000000000000000000099999999999890530506822902880281526379589843750000000000000000000000009999999999989053050682290288028152637958984375000000000000000000000000999999999998905305068229028802815263795898437500000000000000000000000099999999999890530506822902880281526379589843750000000000000000000000009999999999989053050682290288028152637958984375000000000000000000000001000009999971537931773954748873196858693359375000000000000000000000000099999999999817550844704838133802543965983072916666666666666666667000009999999999981755084470483813380254396598307291666666666666666666700000999999999998175508447048381338025439659830729166666666666666666670000099999999999817550844704838133802543965983072916666666666666666667000009999999999981755084470483813380254396598307291666666666666666666700000999999999998175508447048381338025439659830729166666666666666666670000099999999995256321962325791478866143115559895833333333333333333333
 100000000004561228882379046654936400850423177083333333333333333333000010000100000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000
 100000999994161627030554820281681406911458333333333333333333333333000009999999979565694606941870985884924190104166666666666666666666666700001000000000035030237816671078309911558531250000000000000000000000000000100000000003503023781667107830991155853125000000000000000000000000000010000000000350302378166710783099115585312500000000000000000000000000001000000000035030237816671078309911558531250000000000000000000000000000100000000003503023781667107830991155853125000000000000000000000000000010000000000350302378166710783099115585312500000000000000000000000000001000000000035030237816671078309911558531250000000000000000000000000000100000000005838372969445179718318593088541666666666666666666666667000010000000000583837296944517971831859308854166666666666666666666666700001000000000058383729694451797183185930885416666666666666666666666670000100000000005838372969445179718318593088541666666666666666666666667000010000000000583837296944517971831859308854166666666666666666666666700001000000000058383729694451797183185930885416666666666666666666666670000100000000005838372969445179718318593088541666666666666666666666667
opaque symGh1 : symmTest Gh1=true := by decide +kernel
opaque certGh1 : Horner tG 14 1 Gh1 :=
  Horner.lift (m:=1120967610133474505917169873) (d:=245760000000000000000000000000000) tinyG (by decide) (by norm_num [tG,P,T])
    (Horner.init _ _) iden_symm symGh1 (by decide +kernel)
def Gh2 : Pack := rotationRows 100000000000000000891634667890663158187991795604753831625251760042000010000000000000003120721337617321053657971284616638410688381160147100000999999999999999994650191992656021050872049226371477010248489439750000099999999999999999465019199265602105087204922637147701024848943975000009999999999999999946501919926560210508720492263714770102484894397500000999999999999999994650191992656021050872049226371477010248489439750000099999999999999999465019199265602105087204922637147701024848943975000009999999999999999946501919926560210508720492263714770102484894397500001000000000048870170359053023216580188927813925836973695032154004870000099999999999999999108365332109336841812008204395246168374748239958000009999999999999999910836533210933684181200820439524616837474823995800000999999999999999991083653321093368418120082043952461683747482399580000099999999999999999108365332109336841812008204395246168374748239958000009999999999999999910836533210933684181200820439524616837474823995800000999999999999999991083653321093368418120082043952461683747482399580000100000999999999976817498634842757887112213314276400377743454238907
 100000000000195510618961821189772520075723784928562545429581711190000010000000000684177941119557557966942236038285667624534910195384018800000999999999998827117823047455400383886620786875556504846323768077410000099999999999882711782304745540038388662078687555650484632376807741000009999999999988271178230474554003838866207868755565048463237680774100000999999999998827117823047455400383886620786875556504846323768077410000099999999999882711782304745540038388662078687555650484632376807741000009999999999988271178230474554003838866207868755565048463237680774100001000009999969504789489063864398258856789379154688748929140629327830000099999999999804521123232355717835911416784138600673860429380946306000009999999999980452112323235571783591141678413860067386042938094630600000999999999998045211232323557178359114167841386006738604293809463060000099999999999804521123232355717835911416784138600673860429380946306000009999999999980452112323235571783591141678413860067386042938094630600000999999999998045211232323557178359114167841386006738604293809463060000099999999994917503552346252661779997611207668654124191951014489793
 100000000004887002413096748914782224609715944665734530849086535798000010000099999999900136917196245726282944918892267570857971802875293400001000000000000000171193856235007326372094424756112735672048337928070000100000000000000017119385623500732637209442475611273567204833792807000010000000000000001711938562350073263720944247561127356720483379280700001000000000000000171193856235007326372094424756112735672048337928070000100000000000000017119385623500732637209442475611273567204833792807000010000000000000001711938562350073263720944247561127356720483379280700001000000000000000171193856235007326372094424756112735672048337928070000100000000000000028532309372501221062015737459352122612008056321345000010000000000000002853230937250122106201573745935212261200805632134500001000000000000000285323093725012210620157374593521226120080563213450000100000000000000028532309372501221062015737459352122612008056321345000010000000000000002853230937250122106201573745935212261200805632134500001000000000000000285323093725012210620157374593521226120080563213450000100000000000000028532309372501221062015737459352122612008056321345
 100000999993743643073836098426546720367396406674724979048551449098000009999999978106245966324475892493618213726193996557397656829436575200001000000000037532332378795168192111451391474835859486320868424279620000100000000003753233237879516819211145139147483585948632086842427962000010000000000375323323787951681921114513914748358594863208684242796200001000000000037532332378795168192111451391474835859486320868424279620000100000000003753233237879516819211145139147483585948632086842427962000010000000000375323323787951681921114513914748358594863208684242796200001000000000037532332378795168192111451391474835859486320868424279620000100000000006255341175950240529983471872350040389710033464643511029000010000000000625534117595024052998347187235004038971003346464351102900001000000000062553411759502405299834718723500403897100334646435110290000100000000006255341175950240529983471872350040389710033464643511029000010000000000625534117595024052998347187235004038971003346464351102900001000000000062553411759502405299834718723500403897100334646435110290000100000000006255341175950240529983471872350040389710033464643511029
opaque symGh2 : symmTest Gh2=true := by decide +kernel
opaque certGh2 : Horner tG 13 2 Gh2 :=
  Horner.lift (m:=1120967610133474505917169873) (d:=229376000000000000000000000000000) tinyG (by decide) (by norm_num [tG,P,T])
    certGh1 symGh1 symGh2 (by decide +kernel)
def Gh3 : Pack := rotationRows 100000000000000001028963863869765360267744421048083137896931023337000010000000000000003600798675832103894334055662065079711490868976316600000999999999999999993827172237142048188110928915690389456747492420400000099999999999999999382717223714204818811092891569038945674749242040000009999999999999999938271722371420481881109289156903894567474924204000000999999999999999993827172237142048188110928915690389456747492420400000099999999999999999382717223714204818811092891569038945674749242040000009999999999999999938271722371420481881109289156903894567474924204000001000000000052629403532487126736589894564268700438455839354295094980000099999999999999998971203193914315172394039850732115402942927506875000009999999999999999897120319391431517239403985073211540294292750687500000999999999999999989712031939143151723940398507321154029429275068750000099999999999999998971203193914315172394039850732115402942927506875000009999999999999999897120319391431517239403985073211540294292750687500000999999999999999989712031939143151723940398507321154029429275068750000100000999999999973251042778891719109428087952879209316656543360008
 100000000000210552156895094766094798290763130487573868719975051765000010000000000736806521179177557695492325722784428718638339498510095400000999999999998736896522278578187587681372602098886259832513067884910000099999999999873689652227857818758768137260209888625983251306788491000009999999999987368965222785781875876813726020988862598325130678849100000999999999998736896522278578187587681372602098886259832513067884910000099999999999873689652227857818758768137260209888625983251306788491000009999999999987368965222785781875876813726020988862598325130678849100001000009999967158993497485494204902027841079249508359140085144811500000099999999999789484468374439840739326238700598594184300513965469361000009999999999978948446837443984073932623870059859418430051396546936100000999999999997894844683744398407393262387005985941843005139654693610000099999999999789484468374439840739326238700598594184300513965469361000009999999999978948446837443984073932623870059859418430051396546936100000999999999997894844683744398407393262387005985941843005139654693610000099999999994526543497842950881285155593366620119377662253285201903
 100000000005262923475811311419949130684003553095225594658560128896000010000099999999884774127028342051454487974345837973334976504745783400001000000000000000197531029002935527569288408071758067493764279139290000100000000000000019753102900293552756928840807175806749376427913929000010000000000000001975310290029355275692884080717580674937642791392900001000000000000000197531029002935527569288408071758067493764279139290000100000000000000019753102900293552756928840807175806749376427913929000010000000000000001975310290029355275692884080717580674937642791392900001000000000000000197531029002935527569288408071758067493764279139290000100000000000000032921587893322092748197080338880728790773659212038000010000000000000003292158789332209274819708033888072879077365921203800001000000000000000329215878933220927481970803388807287907736592120380000100000000000000032921587893322092748197080338880728790773659212038000010000000000000003292158789332209274819708033888072879077365921203800001000000000000000329215878933220927481970803388807287907736592120380000100000000000000032921587893322092748197080338880728790773659212038
 100000999993262311223100616885174429544294336427070478427490308747000009999999976422122186406167126309596325928073165679950318549978195400001000000000040419429806279530671651632410453277468424639503367531320000100000000004041942980627953067165163241045327746842463950336753132000010000000000404194298062795306716516324104532774684246395033675313200001000000000040419429806279530671651632410453277468424639503367531320000100000000004041942980627953067165163241045327746842463950336753132000010000000000404194298062795306716516324104532774684246395033675313200001000000000040419429806279530671651632410453277468424639503367531320000100000000006736516765066766241787358406608314776856121961129235158000010000000000673651676506676624178735840660831477685612196112923515800001000000000067365167650667662417873584066083147768561219611292351580000100000000006736516765066766241787358406608314776856121961129235158000010000000000673651676506676624178735840660831477685612196112923515800001000000000067365167650667662417873584066083147768561219611292351580000100000000006736516765066766241787358406608314776856121961129235158
opaque symGh3 : symmTest Gh3=true := by decide +kernel
opaque certGh3 : Horner tG 12 3 Gh3 :=
  Horner.lift (m:=1120967610133474505917169873) (d:=212992000000000000000000000000000) tinyG (by decide) (by norm_num [tG,P,T])
    certGh2 symGh2 symGh3 (by decide +kernel)
def Gh4 : Pack := rotationRows 100000000000000001200470724096388477499197790836464358776855905474000010000000000000004200928981409616775443993247552510850774737903760700000999999999999999992798369919979540163814133164122224994661946120470000099999999999999999279836991997954016381413316412222499466194612047000009999999999999999927983699199795401638141331641222249946619461204700000999999999999999992798369919979540163814133164122224994661946120470000099999999999999999279836991997954016381413316412222499466194612047000009999999999999999927983699199795401638141331641222249946619461204700001000000000057015173785553851102651115530343392661180729245608669250000099999999999999998799738096200144230096085488870836489935493772780000009999999999999999879973809620014423009608548887083648993549377278000000999999999999999987997380962001442300960854888708364899354937727800000099999999999999998799738096200144230096085488870836489935493772780000009999999999999999879973809620014423009608548887083648993549377278000000999999999999999987997380962001442300960854888708364899354937727800000100000999999999968792890144894846102178352994988794705214578652764
 100000000000228100994990380736710071634619872764012251301872620169000010000000000798206449951983241898110181405890336163102440727538966800000999999999998631638404155610170464299504250606801607441230808560150000099999999999863163840415561017046429950425060680160744123080856015000009999999999986316384041556101704642995042506068016074412308085601500000999999999998631638404155610170464299504250606801607441230808560150000099999999999863163840415561017046429950425060680160744123080856015000009999999999986316384041556101704642995042506068016074412308085601500001000009999964422229743365738443616449297199530857816153271459830710000099999999999771941734462441361503666423899286348873756979311805391000009999999999977194173446244136150366642389928634887375697931180539100000999999999997719417344624413615036664238992863488737569793118053910000099999999999771941734462441361503666423899286348873756979311805391000009999999999977194173446244136150366642389928634887375697931180539100000999999999997719417344624413615036664238992863488737569793118053910000099999999994070423635744048249192571252278263494978183520945550513
 100000000005701497687797996225396670798334571848438100526340542170000010000099999999865569878414289601954625437417442045514142881194200300001000000000000000230452838302118387409311496408758445116640009781220000100000000000000023045283830211838740931149640875844511664000978122000010000000000000002304528383021183874093114964087584451166400097812200001000000000000000230452838302118387409311496408758445116640009781220000100000000000000023045283830211838740931149640875844511664000978122000010000000000000002304528383021183874093114964087584451166400097812200001000000000000000230452838302118387409311496408758445116640009781220000100000000000000038408493544316496232630795406194384921369032262955000010000000000000003840849354431649623263079540619438492136903226295500001000000000000000384084935443164962326307954061943849213690322629550000100000000000000038408493544316496232630795406194384921369032262955000010000000000000003840849354431649623263079540619438492136903226295500001000000000000000384084935443164962326307954061943849213690322629550000100000000000000038408493544316496232630795406194384921369032262955
 100000999992700745111082180186826655093227821899690836021016321900000009999999974457312943043130517824880935987766177324931072715329637600001000000000043787709339444238149087227687934331813367976153090481440000100000000004378770933944423814908722768793433181336797615309048144000010000000000437877093394442381490872276879343318133679761530904814400001000000000043787709339444238149087227687934331813367976153090481440000100000000004378770933944423814908722768793433181336797615309048144000010000000000437877093394442381490872276879343318133679761530904814400001000000000043787709339444238149087227687934331813367976153090481440000100000000007297887542418132497354150229996711644919793743794641982000010000000000729788754241813249735415022999671164491979374379464198200001000000000072978875424181324973541502299967116449197937437946419820000100000000007297887542418132497354150229996711644919793743794641982000010000000000729788754241813249735415022999671164491979374379464198200001000000000072978875424181324973541502299967116449197937437946419820000100000000007297887542418132497354150229996711644919793743794641982
opaque symGh4 : symmTest Gh4=true := by decide +kernel
opaque certGh4 : Horner tG 11 4 Gh4 :=
  Horner.lift (m:=1120967610133474505917169873) (d:=196608000000000000000000000000000) tinyG (by decide) (by norm_num [tG,P,T])
    certGh3 symGh3 symGh4 (by decide +kernel)
def Gh5 : Pack := rotationRows 100000000000000001418755699703894792177979472151574192307120982024000010000000000000004964730427666678583084470319591808932324656671093800000999999999999999991488985773858570517554256841491694758919359357560000099999999999999999148898577385857051755425684149169475891935935756000009999999999999999914889857738585705175542568414916947589193593575600000999999999999999991488985773858570517554256841491694758919359357560000099999999999999999148898577385857051755425684149169475891935935756000009999999999999999914889857738585705175542568414916947589193593575600001000000000062198354380141638194977201244067772265018529672212814080000099999999999999998581510071406569399508159783459333371903763045606000009999999999999999858151007140656939950815978345933337190376304560600000999999999999999985815100714065693995081597834593333719037630456060000099999999999999998581510071406569399508159783459333371903763045606000009999999999999999858151007140656939950815978345933337190376304560600000999999999999999985815100714065693995081597834593333719037630456060000100000999999999963118879582386746837851170611182385119123067149009
 100000000000248841044553206171186098083167906848935105426205329786000010000000000870769890371253265400935334626488257960237628735165965100000999999999998507242538215672724150081118255464113242170608183128440000099999999999850724253821567272415008111825546411324217060818312844000009999999999985072425382156727241500811182554641132421706081831284400000999999999998507242538215672724150081118255464113242170608183128440000099999999999850724253821567272415008111825546411324217060818312844000009999999999985072425382156727241500811182554641132421706081831284400001000009999961187870177217263924080454334477182879765380349512088560000099999999999751209453852493109742681006109604919984741928425445397000009999999999975120945385249310974268100610960491998474192842544539700000999999999997512094538524931097426810061096049199847419284254453970000099999999999751209453852493109742681006109604919984741928425445397000009999999999975120945385249310974268100610960491998474192842544539700000999999999997512094538524931097426810061096049199847419284254453970000099999999993531373164736906676102012637128511842652364853140099745
 100000000006219812166554764740704720945248021595503952255682364949000010000099999999841128124630325742458052263720469877215052036570438200001000000000000000272353315271306980399836302483243593977647168937690000100000000000000027235331527130698039983630248324359397764716893769000010000000000000002723533152713069803998363024832435939776471689376900001000000000000000272353315271306980399836302483243593977647168937690000100000000000000027235331527130698039983630248324359397764716893769000010000000000000002723533152713069803998363024832435939776471689376900001000000000000000272353315271306980399836302483243593977647168937690000100000000000000045391821052952489902486585779125110238396860992858000010000000000000004539182105295248990248658577912511023839686099285800001000000000000000453918210529524899024865857791251102383968609928580000100000000000000045391821052952489902486585779125110238396860992858000010000000000000004539182105295248990248658577912511023839686099285800001000000000000000453918210529524899024865857791251102383968609928580000100000000000000045391821052952489902486585779125110238396860992858
 100000999992037059333949031985917988908136206587347723007213007503000009999999972135268184459550549726929349246506610014503703965560923200001000000000047768402190004994369750334651082289973492562459224747240000100000000004776840219000499436975033465108228997349256245922474724000010000000000477684021900049943697503346510822899734925624592247472400001000000000047768402190004994369750334651082289973492562459224747240000100000000004776840219000499436975033465108228997349256245922474724000010000000000477684021900049943697503346510822899734925624592247472400001000000000047768402190004994369750334651082289973492562459224747240000100000000007961324711965744140808551630870749787065029748435803110000010000000000796132471196574414080855163087074978706502974843580311000001000000000079613247119657441408085516308707497870650297484358031100000100000000007961324711965744140808551630870749787065029748435803110000010000000000796132471196574414080855163087074978706502974843580311000001000000000079613247119657441408085516308707497870650297484358031100000100000000007961324711965744140808551630870749787065029748435803110
opaque symGh5 : symmTest Gh5=true := by decide +kernel
opaque certGh5 : Horner tG 10 5 Gh5 :=
  Horner.lift (m:=1120967610133474505917169873) (d:=180224000000000000000000000000000) tinyG (by decide) (by norm_num [tG,P,T])
    certGh4 symGh4 symGh5 (by decide +kernel)

end
end Metronome.Certified.HalfStep.Concrete.Rows
end

/- TG10 -/
section
namespace Metronome.Certified.HalfStep.Concrete.Rows
noncomputable section
def Gh6 : Pack := rotationRows 100000000000000001702531439306182708895159195595525631440864328392000010000000000000005957671160801094766272176388024014500876721708834700000999999999999999989786787326383735677898401128481169424128013953230000099999999999999998978678732638373567789840112848116942412801395323000009999999999999999897867873263837356778984011284811694241280139532300000999999999999999989786787326383735677898401128481169424128013953230000099999999999999998978678732638373567789840112848116942412801395323000009999999999999999897867873263837356778984011284811694241280139532300001000000000068418167689174398341397941630302382402770760432825522090000099999999999999998297814062873701773350949155494291479852225887863000009999999999999999829781406287370177335094915549429147985222588786300000999999999999999982978140628737017733509491554942914798522258878630000099999999999999998297814062873701773350949155494291479852225887863000009999999999999999829781406287370177335094915549429147985222588786300000999999999999999982978140628737017733509491554942914798522258878630000100000999999999955742668674498716947655210222613607323562776460551
 100000000000273729823110959125609043372042946491031349743714384970000010000000000957845862397728901314832275976731878102193417740538183300000999999999998357967627672126218808042868776480348895098186466726950000099999999999835796762767212621880804286877648034889509818646672695000009999999999983579676276721262188080428687764803488950981864667269500000999999999998357967627672126218808042868776480348895098186466726950000099999999999835796762767212621880804286877648034889509818646672695000009999999999983579676276721262188080428687764803488950981864667269500001000009999957306635334785999294362427672246399189092733509085512510000099999999999726330774921916246965051559880820900996716610701308053000009999999999972633077492191624696505155988082090099671661070130805300000999999999997263307749219162469650515598808209009967166107013080530000099999999999726330774921916246965051559880820900996716610701308053000009999999999972633077492191624696505155988082090099671661070130805300000999999999997263307749219162469650515598808209009967166107013080530000099999999992884512984683209051198825186690695508836582980220151167
 100000000006841788842376137988927282056574356207408738963278933424000010000099999999809353870664815858214159404339432972087817003485410900001000000000000000326823923601223927657995976999352502145508465178300000100000000000000032682392360122392765799597699935250214550846517830000010000000000000003268239236012239276579959769993525021455084651783000001000000000000000326823923601223927657995976999352502145508465178300000100000000000000032682392360122392765799597699935250214550846517830000010000000000000003268239236012239276579959769993525021455084651783000001000000000000000326823923601223927657995976999352502145508465178300000100000000000000054470136327324295005917041261933846865158598480774000010000000000000005447013632732429500591704126193384686515859848077400001000000000000000544701363273242950059170412619338468651585984807740000100000000000000054470136327324295005917041261933846865158598480774000010000000000000005447013632732429500591704126193384686515859848077400001000000000000000544701363273242950059170412619338468651585984807740000100000000000000054470136327324295005917041261933846865158598480774
 100000999991240612971535052367025194985515574366107752371274844318000009999999969348818014899414729550686870152630127354059704339965731800001000000000052545232010038687257935144023993339508646119073465759510000100000000005254523201003868725793514402399333950864611907346575951000010000000000525452320100386872579351440239933395086461190734657595100001000000000052545232010038687257935144023993339508646119073465759510000100000000005254523201003868725793514402399333950864611907346575951000010000000000525452320100386872579351440239933395086461190734657595100001000000000052545232010038687257935144023993339508646119073465759510000100000000008757447884779235669164180808930120028362911247913491961000010000000000875744788477923566916418080893012002836291124791349196100001000000000087574478847792356691641808089301200283629112479134919610000100000000008757447884779235669164180808930120028362911247913491961000010000000000875744788477923566916418080893012002836291124791349196100001000000000087574478847792356691641808089301200283629112479134919610000100000000008757447884779235669164180808930120028362911247913491961
opaque symGh6 : symmTest Gh6=true := by decide +kernel
opaque certGh6 : Horner tG 9 6 Gh6 :=
  Horner.lift (m:=1120967610133474505917169873) (d:=163840000000000000000000000000000) tinyG (by decide) (by norm_num [tG,P,T])
    certGh5 symGh5 symGh6 (by decide +kernel)
def Gh7 : Pack := rotationRows 100000000000000002080907291903690380426627058988534065479187256576000010000000000000007281590354059645176616453315894837294571933470076700000999999999999999987517190862561196095914222482320117883204263742030000099999999999999998751719086256119609591422248232011788320426374203000009999999999999999875171908625611960959142224823201178832042637420300000999999999999999987517190862561196095914222482320117883204263742030000099999999999999998751719086256119609591422248232011788320426374203000009999999999999999875171908625611960959142224823201178832042637420300001000000000076020156815970782723710358087427506268115297058697672320000099999999999999997919553377259253793528588981883539555043398982162000009999999999999999791955337725925379352858898188353955504339898216200000999999999999999979195533772592537935285889818835395550433989821620000099999999999999997919553377259253793528588981883539555043398982162000009999999999999999791955337725925379352858898188353955504339898216200000999999999999999979195533772592537935285889818835395550433989821620000100000999999999945907725189239958655621122857540591043252417462009
 100000000000304150480018670792091626952741573043804632291112132848000010000000001064271824402955684739512758729449334010903001221012283000000999999999998175520700528473881981113008105844870734701080766983920000099999999999817552070052847388198111300810584487073470108076698392000009999999999981755207005284738819811130081058448707347010807669839200000999999999998175520700528473881981113008105844870734701080766983920000099999999999817552070052847388198111300810584487073470108076698392000009999999999981755207005284738819811130081058448707347010807669839200001000009999952562899002978641591521176629521587072451134858291424220000099999999999695923584165783548240529620369337672556525107796193717000009999999999969592358416578354824052962036933767255652510779619371700000999999999996959235841657835482405296203693376725565251077961937170000099999999999695923584165783548240529620369337672556525107796193717000009999999999969592358416578354824052962036933767255652510779619371700000999999999996959235841657835482405296203693376725565251077961937170000099999999992093906654287791531989103403048835277756783722352800688
 100000000007601981548016567473741300458780579156499787638977790475000010000099999999766988239084171481313372607095915183151272449646190100001000000000000000399451383125827447807535702267707076233445419884540000100000000000000039945138312582744780753570226770707623344541988454000010000000000000003994513831258274478075357022677070762334454198845400001000000000000000399451383125827447807535702267707076233445419884540000100000000000000039945138312582744780753570226770707623344541988454000010000000000000003994513831258274478075357022677070762334454198845400001000000000000000399451383125827447807535702267707076233445419884540000100000000000000066574540379973898757636144602467083836086248869273000010000000000000006657454037997389875763614460246708383608624886927300001000000000000000665745403799738987576361446024670838360862488692730000100000000000000066574540379973898757636144602467083836086248869273000010000000000000006657454037997389875763614460246708383608624886927300001000000000000000665745403799738987576361446024670838360862488692730000100000000000000066574540379973898757636144602467083836086248869273
 100000999990267144685568362871592807749831481327309919083076646860000009999999965943161811121324048728859083161827614174422255030647357000001000000000058383577255508797301840847697461530993722182643755652250000100000000005838357725550879730184084769746153099372218264375565225000010000000000583835772555087973018408476974615309937221826437556522500001000000000058383577255508797301840847697461530993722182643755652250000100000000005838357725550879730184084769746153099372218264375565225000010000000000583835772555087973018408476974615309937221826437556522500001000000000058383577255508797301840847697461530993722182643755652250000100000000009730485251684166260475545222669251053813970296877826587000010000000000973048525168416626047554522266925105381397029687782658700001000000000097304852516841662604755452226692510538139702968778265870000100000000009730485251684166260475545222669251053813970296877826587000010000000000973048525168416626047554522266925105381397029687782658700001000000000097304852516841662604755452226692510538139702968778265870000100000000009730485251684166260475545222669251053813970296877826587
opaque symGh7 : symmTest Gh7=true := by decide +kernel
opaque certGh7 : Horner tG 8 7 Gh7 :=
  Horner.lift (m:=1120967610133474505917169873) (d:=147456000000000000000000000000000) tinyG (by decide) (by norm_num [tG,P,T])
    certGh6 symGh6 symGh7 (by decide +kernel)
def Gh8 : Pack := rotationRows 100000000000000002601187413844898134099732193682138311213918440623000010000000000000009101976345316879781968037218476388108612505226181000000999999999999999984396498107402096797017853975309360146367338961360000099999999999999998439649810740209679701785397530936014636733896136000009999999999999999843964981074020967970178539753093601463673389613600000999999999999999984396498107402096797017853975309360146367338961360000099999999999999998439649810740209679701785397530936014636733896136000009999999999999999843964981074020967970178539753093601463673389613600001000000000085522635848091192381888022642345015389385085017419062080000099999999999999997399446005587507465240251640512150482105573489231000009999999999999999739944600558750746524025164051215048210557348923100000999999999999999973994460055875074652402516405121504821055734892310000099999999999999997399446005587507465240251640512150482105573489231000009999999999999999739944600558750746524025164051215048210557348923100000999999999999999973994460055875074652402516405121504821055734892310000100000999999999932384685033911285573868578035132946026240449490479
 100000000000342177859151882794506083251712852319726231624122469134000010000000001197303937859503689978922499692336445458009246745725632600000999999999997947462320230613679566992763760014600817860240910271560000099999999999794746232023061367956699276376001460081786024091027156000009999999999979474623202306136795669927637600146008178602409102715600000999999999997947462320230613679566992763760014600817860240910271560000099999999999794746232023061367956699276376001460081786024091027156000009999999999979474623202306136795669927637600146008178602409102715600001000009999946633221301665045929473343672329336760758338399622223600000099999999999657914720961759634082056726873934913218839864195896541000009999999999965791472096175963408205672687393491321883986419589654100000999999999996579147209617596340820567268739349132188398641958965410000099999999999657914720961759634082056726873934913218839864195896541000009999999999965791472096175963408205672687393491321883986419589654100000999999999996579147209617596340820567268739349132188398641958965410000099999999991105649575802451136102934164424830905216345999187886468
 100000000008552220916121772099291499313833631894397048643793632932000010000099999999708735561269456652744884711993041841542033207022004800001000000000000000499314110314565849100303169429982684111670384498420000100000000000000049931411031456584910030316942998268411167038449842000010000000000000004993141103145658491003031694299826841116703844984200001000000000000000499314110314565849100303169429982684111670384498420000100000000000000049931411031456584910030316942998268411167038449842000010000000000000004993141103145658491003031694299826841116703844984200001000000000000000499314110314565849100303169429982684111670384498420000100000000000000083218069442897186577993483140355548421600047782226000010000000000000008321806944289718657799348314035554842160004778222600001000000000000000832180694428971865779934831403555484216000477822260000100000000000000083218069442897186577993483140355548421600047782226000010000000000000008321806944289718657799348314035554842160004778222600001000000000000000832180694428971865779934831403555484216000477822260000100000000000000083218069442897186577993483140355548421600047782226
 100000999989050258563771915087278104533901625633102353194785135851000009999999961686099228557271822627294903735933251404265019502205311400001000000000065681505343272917107852385632239574277752151821957628390000100000000006568150534327291710785238563223957427775215182195762839000010000000000656815053432729171078523856322395742777521518219576283900001000000000065681505343272917107852385632239574277752151821957628390000100000000006568150534327291710785238563223957427775215182195762839000010000000000656815053432729171078523856322395742777521518219576283900001000000000065681505343272917107852385632239574277752151821957628390000100000000010946778860429748022664434282901361787044655970246634355000010000000001094677886042974802266443428290136178704465597024663435500001000000000109467788604297480226644342829013617870446559702466343550000100000000010946778860429748022664434282901361787044655970246634355000010000000001094677886042974802266443428290136178704465597024663435500001000000000109467788604297480226644342829013617870446559702466343550000100000000010946778860429748022664434282901361787044655970246634355
opaque symGh8 : symmTest Gh8=true := by decide +kernel
opaque certGh8 : Horner tG 7 8 Gh8 :=
  Horner.lift (m:=1120967610133474505917169873) (d:=131072000000000000000000000000000) tinyG (by decide) (by norm_num [tG,P,T])
    certGh7 symGh7 symGh8 (by decide +kernel)
def Gh9 : Pack := rotationRows 100000000000000003344467573016136856896081303798521928934697241328000010000000000000011702522790752004731796986781964592222741323955017800000999999999999999979938369684709858158952328377197164771605330769860000099999999999999997993836968470985815895232837719716477160533076986000009999999999999999799383696847098581589523283771971647716053307698600000999999999999999979938369684709858158952328377197164771605330769860000099999999999999997993836968470985815895232837719716477160533076986000009999999999999999799383696847098581589523283771971647716053307698600001000000000097740097297924517513801231870454233637207751688846063690000099999999999999996656437310744462670987996583476115752436745162966000009999999999999999665643731074446267098799658347611575243674516296600000999999999999999966564373107444626709879965834761157524367451629660000099999999999999996656437310744462670987996583476115752436745162966000009999999999999999665643731074446267098799658347611575243674516296600000999999999999999966564373107444626709879965834761157524367451629660000100000999999999913066068475321031440561808720022273234400553370344
 100000000000391072652021984562483941885221448771094943902110404010000010000000001368344693779269648528183703737701938104507711047988409700000999999999997654244840586834364092071016447033691822362471028044760000099999999999765424484058683436409207101644703369182236247102804476000009999999999976542448405868343640920710164470336918223624710280447600000999999999997654244840586834364092071016447033691822362471028044760000099999999999765424484058683436409207101644703369182236247102804476000009999999999976542448405868343640920710164470336918223624710280447600001000009999939009338521165580447413923003692885289371394059000942240000099999999999609046379368954486577560189413533155110806350596069183000009999999999960904637936895448657756018941353315511080635059606918300000999999999996090463793689544865775601894135331551108063505960691830000099999999999609046379368954486577560189413533155110806350596069183000009999999999960904637936895448657756018941353315511080635059606918300000999999999996090463793689544865775601894135331551108063505960691830000099999999989835034643413471206183252897600947511106508342244539800
 100000000009773954867361756747367486230229679009101410957554384479000010000099999999625517562581479838936096809648811960497147905947921700001000000000000000641975098306864518883463889508797834987357830386950000100000000000000064197509830686451888346388950879783498735783038695000010000000000000006419750983068645188834638895087978349873578303869500001000000000000000641975098306864518883463889508797834987357830386950000100000000000000064197509830686451888346388950879783498735783038695000010000000000000006419750983068645188834638895087978349873578303869500001000000000000000641975098306864518883463889508797834987357830386950000100000000000000106994494086875471833572450577961986036492104731592000010000000000000010699449408687547183357245057796198603649210473159200001000000000000001069944940868754718335724505779619860364921047315920000100000000000000106994494086875471833572450577961986036492104731592000010000000000000010699449408687547183357245057796198603649210473159200001000000000000001069944940868754718335724505779619860364921047315920000100000000000000106994494086875471833572450577961986036492104731592
 100000999987485610920705518753965507330391405234294545099409117919000009999999956212745107778963844516512268032209901413507671223735457200001000000000075064550289403660902550127472402571653021930784251251530000100000000007506455028940366090255012747240257165302193078425125153000010000000000750645502894036609025501274724025716530219307842512515300001000000000075064550289403660902550127472402571653021930784251251530000100000000007506455028940366090255012747240257165302193078425125153000010000000000750645502894036609025501274724025716530219307842512515300001000000000075064550289403660902550127472402571653021930784251251530000100000000012510580057410465357971965291316132005526927643867322603000010000000001251058005741046535797196529131613200552692764386732260300001000000000125105800574104653579719652913161320055269276438673226030000100000000012510580057410465357971965291316132005526927643867322603000010000000001251058005741046535797196529131613200552692764386732260300001000000000125105800574104653579719652913161320055269276438673226030000100000000012510580057410465357971965291316132005526927643867322603
opaque symGh9 : symmTest Gh9=true := by decide +kernel
opaque certGh9 : Horner tG 6 9 Gh9 :=
  Horner.lift (m:=1120967610133474505917169873) (d:=114688000000000000000000000000000) tinyG (by decide) (by norm_num [tG,P,T])
    certGh8 symGh8 symGh9 (by decide +kernel)
def Gh10 : Pack := rotationRows 100000000000000004459429688778116164864824337153566870440608546402000010000000000000015603333345790292331774365525638628544394767655271900000999999999999999973251184539737510209928734658538951839630792428570000099999999999999997325118453973751020992873465853895183963079242857000009999999999999999732511845397375102099287346585389518396307924285700000999999999999999973251184539737510209928734658538951839630792428570000099999999999999997325118453973751020992873465853895183963079242857000009999999999999999732511845397375102099287346585389518396307924285700001000000000114030026578559434716679084081284390272317818021056889200000099999999999999995541927634767536190463940989567447504955226051374000009999999999999999554192763476753619046394098956744750495522605137400000999999999999999955419276347675361904639409895674475049552260513740000099999999999999995541927634767536190463940989567447504955226051374000009999999999999999554192763476753619046394098956744750495522605137400000999999999999999955419276347675361904639409895674475049552260513740000100000999999999884088166067887749543899768240117443417580812004053
 100000000000456269789606122959501588091294874195743965206920859168000010000000001596398146954327698023946216738662333104824407355072569300000999999999997263288930929633493386156596331393694352818218319217910000099999999999726328893092963349338615659633139369435281821831921791000009999999999972632889309296334933861565963313936943528182183192179100000999999999997263288930929633493386156596331393694352818218319217910000099999999999726328893092963349338615659633139369435281821831921791000009999999999972632889309296334933861565963313936943528182183192179100001000009999928844142396889027708018366463074060154292357440020068320000099999999999543888918608880969670708659486916336646294777676450695000009999999999954388891860888096967070865948691633664629477767645069500000999999999995438889186088809696707086594869163366462947776764506950000099999999999543888918608880969670708659486916336646294777676450695000009999999999954388891860888096967070865948691633664629477767645069500000999999999995438889186088809696707086594869163366462947776764506950000099999999988140883585871391471753821244231943163309696938650004632
 100000000011402929503465332120057597878372177235824320477021592401000010000099999999500690770763770500659746339952336504688056062417090300001000000000000000855966487057056008391873817319993612889959139311920000100000000000000085596648705705600839187381731999361288995913931192000010000000000000008559664870570560083918738173199936128899591393119200001000000000000000855966487057056008391873817319993612889959139311920000100000000000000085596648705705600839187381731999361288995913931192000010000000000000008559664870570560083918738173199936128899591393119200001000000000000000855966487057056008391873817319993612889959139311920000100000000000000142659047732939815604794199091553175263037875705343000010000000000000014265904773293981560479419909155317526303787570534300001000000000000001426590477329398156047941990915531752630378757053430000100000000000000142659047732939815604794199091553175263037875705343000010000000000000014265904773293981560479419909155317526303787570534300001000000000000001426590477329398156047941990915531752630378757053430000100000000000000142659047732939815604794199091553175263037875705343
 100000999985399281110333650188901107151550021463012911268892433364000009999999948914959709191043693630783908526743342881107478938918612100001000000000087575267794829020261183954688797534947788712153663891520000100000000008757526779482902026118395468879753494778871215366389152000010000000000875752677948290202611839546887975349477887121536638915200001000000000087575267794829020261183954688797534947788712153663891520000100000000008757526779482902026118395468879753494778871215366389152000010000000000875752677948290202611839546887975349477887121536638915200001000000000087575267794829020261183954688797534947788712153663891520000100000000014595640200725281810504651124467769902672680295817806347000010000000001459564020072528181050465112446776990267268029581780634700001000000000145956402007252818105046511244677699026726802958178063470000100000000014595640200725281810504651124467769902672680295817806347000010000000001459564020072528181050465112446776990267268029581780634700001000000000145956402007252818105046511244677699026726802958178063470000100000000014595640200725281810504651124467769902672680295817806347
opaque symGh10 : symmTest Gh10=true := by decide +kernel
opaque certGh10 : Horner tG 5 10 Gh10 :=
  Horner.lift (m:=1120967610133474505917169873) (d:=98304000000000000000000000000000) tinyG (by decide) (by norm_num [tG,P,T])
    certGh9 symGh9 symGh10 (by decide +kernel)

end
end Metronome.Certified.HalfStep.Concrete.Rows
end

/- TG15 -/
section
namespace Metronome.Certified.HalfStep.Concrete.Rows
noncomputable section
def Gh11 : Pack := rotationRows 100000000000000006243452827525376953262088694807995171407698794320000010000000000000021844612006993407626007313795741602553227046719004200000999999999999999962551703287089418670346848676507725905042655147500000099999999999999996255170328708941867034684867650772590504265514750000009999999999999999625517032870894186703468486765077259050426551475000000999999999999999962551703287089418670346848676507725905042655147500000099999999999999996255170328708941867034684867650772590504265514750000009999999999999999625517032870894186703468486765077259050426551475000001000000000136835892796912850366743006877364775682905234099516221250000099999999999999993758718885957063282644422686385314686396275602287000009999999999999999375871888595706328264442268638531468639627560228700000999999999999999937587188859570632826444226863853146863962756022870000099999999999999993758718885957063282644422686385314686396275602287000009999999999999999375871888595706328264442268638531468639627560228700000999999999999999937587188859570632826444226863853146863962756022870000100000999999999837723567077143478533645607707872547562807479295540
 100000000000547553126928980993206780013498255400708755526034521738000010000000001915671382831188706956819791261042946391281394485660935400000999999999996715951971313420962198504593955870040411981403758944200000099999999999671595197131342096219850459395587004041198140375894420000009999999999967159519713134209621985045939558700404119814037589442000000999999999996715951971313420962198504593955870040411981403758944200000099999999999671595197131342096219850459395587004041198140375894420000009999999999967159519713134209621985045939558700404119814037589442000001000009999914612833472669594859956412687496425407633148081679232480000099999999999452669064020760231927613024954834364544186240167153554000009999999999945266906402076023192761302495483436454418624016715355400000999999999994526690640207602319276130249548343645441862401671535540000099999999999452669064020760231927613024954834364544186240167153554000009999999999945266906402076023192761302495483436454418624016715355400000999999999994526690640207602319276130249548343645441862401671535540000099999999985769076039499803904195179371903224447026253334481046180
 100000000013683486855475030834369932468474903438477261086915252612000010000099999999300968316304194687134770881983487415995241881079666800001000000000000001198352522543561069339594674538213966796977319602160000100000000000000119835252254356106933959467453821396679697731960216000010000000000000011983525225435610693395946745382139667969773196021600001000000000000001198352522543561069339594674538213966796977319602160000100000000000000119835252254356106933959467453821396679697731960216000010000000000000011983525225435610693395946745382139667969773196021600001000000000000001198352522543561069339594674538213966796977319602160000100000000000000199722166921082584009209726132494651915218712859467000010000000000000019972216692108258400920972613249465191521871285946700001000000000000001997221669210825840092097261324946519152187128594670000100000000000000199722166921082584009209726132494651915218712859467000010000000000000019972216692108258400920972613249465191521871285946700001000000000000001997221669210825840092097261324946519152187128594670000100000000000000199722166921082584009209726132494651915218712859467
 100000999982478180062025633698587775657822845542900128542924222185000009999999938698096326019071131007497821510537340590616434396989310500001000000000105090255936980134178899920646438538005698017256056280270000100000000010509025593698013417889992064643853800569801725605628027000010000000001050902559369801341788999206464385380056980172560562802700001000000000105090255936980134178899920646438538005698017256056280270000100000000010509025593698013417889992064643853800569801725605628027000010000000001050902559369801341788999206464385380056980172560562802700001000000000105090255936980134178899920646438538005698017256056280270000100000000017514709785885153892176638091529535509863144178154614267000010000000001751470978588515389217663809152953550986314417815461426700001000000000175147097858851538921766380915295355098631441781546142670000100000000017514709785885153892176638091529535509863144178154614267000010000000001751470978588515389217663809152953550986314417815461426700001000000000175147097858851538921766380915295355098631441781546142670000100000000017514709785885153892176638091529535509863144178154614267
opaque symGh11 : symmTest Gh11=true := by decide +kernel
opaque certGh11 : Horner tG 4 11 Gh11 :=
  Horner.lift (m:=1120967610133474505917169873) (d:=81920000000000000000000000000000) tinyG (by decide) (by norm_num [tG,P,T])
    certGh10 symGh10 symGh11 (by decide +kernel)
def Gh12 : Pack := rotationRows 100000000000000009365681764445355938273278314755200167946399441307000010000000000000032766808651937346338187120738742942848739387315401500000999999999999999943827644801630514051549700769812486941297122409860000099999999999999994382764480163051405154970076981248694129712240986000009999999999999999438276448016305140515497007698124869412971224098600000999999999999999943827644801630514051549700769812486941297122409860000099999999999999994382764480163051405154970076981248694129712240986000009999999999999999438276448016305140515497007698124869412971224098600001000000000171044622575176190927092051103106037266428626171671181880000099999999999999990638118724719754963896650729792234972944087776040000009999999999999999063811872471975496389665072979223497294408777604000000999999999999999906381187247197549638966507297922349729440877760400000099999999999999990638118724719754963896650729792234972944087776040000009999999999999999063811872471975496389665072979223497294408777604000000999999999999999906381187247197549638966507297922349729440877760400000100000999999999756585619781599353539760761203438656311999228367907
 100000000000684492822178040886248486323016387167337673518299491706000010000000002394578039320325294747865581331499082682151435492181917800000999999999995894949160051237142530581325832837607402447916046288340000099999999999589494916005123714253058132583283760740244791604628834000009999999999958949491600512371425305813258328376074024479160462883400000999999999995894949160051237142530581325832837607402447916046288340000099999999999589494916005123714253058132583283760740244791604628834000009999999999958949491600512371425305813258328376074024479160462883400001000009999893265801386542972360569540234894413599250827542722943800000099999999999315840463143998324163490393220923280842119745861421323000009999999999931584046314399832416349039322092328084211974586142132300000999999999993158404631439983241634903932209232808421197458614213230000099999999999315840463143998324163490393220923280842119745861421323000009999999999931584046314399832416349039322092328084211974586142132300000999999999993158404631439983241634903932209232808421197458614213230000099999999982211372588390859394505690437880396535447951258406544121
 100000000017104308605054526454578807428812291799287547014369620094000010000099999998951454949065324976737654520530800897526800991145548400001000000000000001797527664886349511961335872983515578939037111778240000100000000000000179752766488634951196133587298351557893903711177824000010000000000000017975276648863495119613358729835155789390371117782400001000000000000001797527664886349511961335872983515578939037111778240000100000000000000179752766488634951196133587298351557893903711177824000010000000000000017975276648863495119613358729835155789390371117782400001000000000000001797527664886349511961335872983515578939037111778240000100000000000000299582250531998595091996532468506906045617255455100000010000000000000029958225053199859509199653246850690604561725545510000001000000000000002995822505319985950919965324685069060456172554551000000100000000000000299582250531998595091996532468506906045617255455100000010000000000000029958225053199859509199653246850690604561725545510000001000000000000002995822505319985950919965324685069060456172554551000000100000000000000299582250531998595091996532468506906045617255455100
 100000999978096049865795476205692837953730018044323418124557471555000009999999923372873607066880345739114929836485123718525401261056246800001000000000131362705408077450440690974712652634747624192062411387630000100000000013136270540807745044069097471265263474762419206241138763000010000000001313627054080774504406909747126526347476241920624113876300001000000000131362705408077450440690974712652634747624192062411387630000100000000013136270540807745044069097471265263474762419206241138763000010000000001313627054080774504406909747126526347476241920624113876300001000000000131362705408077450440690974712652634747624192062411387630000100000000021893284930928688409123342457887991613093955981642806106000010000000002189328493092868840912334245788799161309395598164280610600001000000000218932849309286884091233424578879916130939559816428061060000100000000021893284930928688409123342457887991613093955981642806106000010000000002189328493092868840912334245788799161309395598164280610600001000000000218932849309286884091233424578879916130939559816428061060000100000000021893284930928688409123342457887991613093955981642806106
opaque symGh12 : symmTest Gh12=true := by decide +kernel
opaque certGh12 : Horner tG 3 12 Gh12 :=
  Horner.lift (m:=1120967610133474505917169873) (d:=65536000000000000000000000000000) tinyG (by decide) (by norm_num [tG,P,T])
    certGh11 symGh11 symGh12 (by decide +kernel)
def Gh13 : Pack := rotationRows 100000000000000015610642151498124755540177481640439367643147341724000010000000000000054611092570292280899138310235064562166519169261099800000999999999999999906379617725956688325575984607584653027821415898100000099999999999999990637961772595668832557598460758465302782141589810000009999999999999999063796177259566883255759846075846530278214158981000000999999999999999906379617725956688325575984607584653027821415898100000099999999999999990637961772595668832557598460758465302782141589810000009999999999999999063796177259566883255759846075846530278214158981000001000000000228059009923405066337873609567083046528568209226256274820000099999999999999984396958801686666486230030921537518617993350516614000009999999999999998439695880168666648623003092153751861799335051661400000999999999999999843969588016866664862300309215375186179933505166140000099999999999999984396958801686666486230030921537518617993350516614000009999999999999998439695880168666648623003092153751861799335051661400000999999999999999843969588016866664862300309215375186179933505166140000100000999999999594309994361443830293699880000956504441168830871443
 100000000000912759922108194693521318543767136914005220113083020245000010000000003192748339138721197493145062326751939342442224866432366600000999999999994526617274722430668377903990729733214093033712313171790000099999999999452661727472243066837790399072973321409303371231317179000009999999999945266172747224306683779039907297332140930337123131717900000999999999994526617274722430668377903990729733214093033712313171790000099999999999452661727472243066837790399072973321409303371231317179000009999999999945266172747224306683779039907297332140930337123131717900001000009999857687254278805624011304808294561464037602156624212494050000099999999999087795550855735633618840281736752973151142296468000942000009999999999908779555085573563361884028173675297315114229646800094200000999999999990877955508557356336188402817367529731511422964680009420000099999999999087795550855735633618840281736752973151142296468000942000009999999999908779555085573563361884028173675297315114229646800094200000999999999990877955508557356336188402817367529731511422964680009420000099999999976281885196477001595500311882626909078759624155983963270
 100000000022805644867245281654336734682076214954886797510685368961000010000099999998252430689614218590009966510422657515330832609984021500001000000000000002995876829873865285556654565582452979244759251377710000100000000000000299587682987386528555665456558245297924475925137771000010000000000000029958768298738652855566545655824529792447592513777100001000000000000002995876829873865285556654565582452979244759251377710000100000000000000299587682987386528555665456558245297924475925137771000010000000000000029958768298738652855566545655824529792447592513777100001000000000000002995876829873865285556654565582452979244759251377710000100000000000000499301417785529425363550265006304568379603833244341000010000000000000049930141778552942536355026500630456837960383324434100001000000000000004993014177855294253635502650063045683796038332443410000100000000000000499301417785529425363550265006304568379603833244341000010000000000000049930141778552942536355026500630456837960383324434100001000000000000004993014177855294253635502650063045683796038332443410000100000000000000499301417785529425363550265006304568379603833244341
 100000999970791382761373418136577074858374507741581626365681606521000009999999897831004590670465827369413176445984082499113138536182072100001000000000175150044761216275271020450350289026575326340945291018950000100000000017515004476121627527102045035028902657532634094529101895000010000000001751500447612162752710204503502890265753263409452910189500001000000000175150044761216275271020450350289026575326340945291018950000100000000017515004476121627527102045035028902657532634094529101895000010000000001751500447612162752710204503502890265753263409452910189500001000000000175150044761216275271020450350289026575326340945291018950000100000000029190841957839736662794469141273160588273757484493095923000010000000002919084195783973666279446914127316058827375748449309592300001000000000291908419578397366627944691412731605882737574844930959230000100000000029190841957839736662794469141273160588273757484493095923000010000000002919084195783973666279446914127316058827375748449309592300001000000000291908419578397366627944691412731605882737574844930959230000100000000029190841957839736662794469141273160588273757484493095923
opaque symGh13 : symmTest Gh13=true := by decide +kernel
opaque certGh13 : Horner tG 2 13 Gh13 :=
  Horner.lift (m:=1120967610133474505917169873) (d:=49152000000000000000000000000000) tinyG (by decide) (by norm_num [tG,P,T])
    certGh12 symGh12 symGh13 (by decide +kernel)
def Gh14 : Pack := rotationRows 100000000000000031224801895484599201527730623052227231691534549870000010000000000000109221419539854500314167307702543542135071275967954500000999999999999999812759864718620589134835367435702787213352336635070000099999999999999981275986471862058913483536743570278721335233663507000009999999999999998127598647186205891348353674357027872133523366350700000999999999999999812759864718620589134835367435702787213352336635070000099999999999999981275986471862058913483536743570278721335233663507000009999999999999998127598647186205891348353674357027872133523366350700001000000000342087297770882642793648693503224859577172781448572820910000099999999999999968794200399463848567644416593219933690193788569582000009999999999999996879420039946384856764441659321993369019378856958200000999999999999999687942003994638485676444165932199336901937885695820000099999999999999968794200399463848567644416593219933690193788569582000009999999999999996879420039946384856764441659321993369019378856958200000999999999999999687942003994638485676444165932199336901937885695820000100000999999999188621872919416541863623857269894187876878078138683
 100000000001369396943769256142784897727643545823746078393845826238000010000000004789066553508501592236146190982821359136546883801513423000000999999999991789971908642017879441659215546348447716207839966834620000099999999999178997190864201787944165921554634844771620783996683462000009999999999917899719086420178794416592155463484477162078399668346200000999999999991789971908642017879441659215546348447716207839966834620000099999999999178997190864201787944165921554634844771620783996683462000009999999999917899719086420178794416592155463484477162078399668346200001000009999786529679178756462902538883809238660865626733825120814130000099999999998631713994439670540159330461896736041396550983680189801000009999999999863171399443967054015933046189673604139655098368018980100000999999999986317139944396705401593304618967360413965509836801898010000099999999998631713994439670540159330461896736041396550983680189801000009999999999863171399443967054015933046189673604139655098368018980100000999999999986317139944396705401593304618967360413965509836801898010000099999999964422965493337878122853374595110993653957994174056571216
 100000000034208217413928626076423996369736555909884856476692353644000010000099999996504878704414854253960544042230784883870328481256086500001000000000000005991745821861318800950055735462017666644495386863370000100000000000000599174582186131880095005573546201766664449538686337000010000000000000059917458218613188009500557354620176666444953868633700001000000000000005991745821861318800950055735462017666644495386863370000100000000000000599174582186131880095005573546201766664449538686337000010000000000000059917458218613188009500557354620176666444953868633700001000000000000005991745821861318800950055735462017666644495386863370000100000000000000998595835792955431443815384708969528092080237421299000010000000000000099859583579295543144381538470896952809208023742129900001000000000000009985958357929554314438153847089695280920802374212990000100000000000000998595835792955431443815384708969528092080237421299000010000000000000099859583579295543144381538470896952809208023742129900001000000000000009985958357929554314438153847089695280920802374212990000100000000000000998595835792955431443815384708969528092080237421299
 100000999956178698266098519281643316688720109220680753040517180374000009999999846747773176690297586862989369042304801447174144966168284400001000000000262724494036538588328411600630619004253628635570914377900000100000000026272449403653858832841160063061900425362863557091437790000010000000002627244940365385883284116006306190042536286355709143779000001000000000262724494036538588328411600630619004253628635570914377900000100000000026272449403653858832841160063061900425362863557091437790000010000000002627244940365385883284116006306190042536286355709143779000001000000000262724494036538588328411600630619004253628635570914377900000100000000043785751346363443129016193746128652426391285794756694153000010000000004378575134636344312901619374612865242639128579475669415300001000000000437857513463634431290161937461286524263912857947566941530000100000000043785751346363443129016193746128652426391285794756694153000010000000004378575134636344312901619374612865242639128579475669415300001000000000437857513463634431290161937461286524263912857947566941530000100000000043785751346363443129016193746128652426391285794756694153
opaque symGh14 : symmTest Gh14=true := by decide +kernel
opaque certGh14 : Horner tG 1 14 Gh14 :=
  Horner.lift (m:=1120967610133474505917169873) (d:=32768000000000000000000000000000) tinyG (by decide) (by norm_num [tG,P,T])
    certGh13 symGh13 symGh14 (by decide +kernel)
def Gh15 : Pack := rotationRows 100000000000000093691993370428895894133878706718556971769064604012000010000000000000327660430252476833286385386798217063948293344506546400000999999999999999438282741168319804982598449833243246141883576530720000099999999999999943828274116831980498259844983324324614188357653072000009999999999999994382827411683198049825984498332432461418835765307200000999999999999999438282741168319804982598449833243246141883576530720000099999999999999943828274116831980498259844983324324614188357653072000009999999999999994382827411683198049825984498332432461418835765307200001000000000684169727051964089582586123501823748047346684788518971890000099999999999999906384015281247526614030197927001028878052706430851000009999999999999990638401528124752661403019792700102887805270643085100000999999999999999063840152812475266140301979270010288780527064308510000099999999999999906384015281247526614030197927001028878052706430851000009999999999999990638401528124752661403019792700102887805270643085100000999999999999999063840152812475266140301979270010288780527064308510000100000999999997565875039882251285343713596211093483074425234541362
 100000000002739822105544655017351783438873328560913853213402284953000010000000009577909254347455871566218547518712365960295979850268211000000999999999983580127863055329989269633232877291722694873717175073140000099999999998358012786305532998926963323287729172269487371717507314000009999999999835801278630553299892696332328772917226948737171750731400000999999999983580127863055329989269633232877291722694873717175073140000099999999998358012786305532998926963323287729172269487371717507314000009999999999835801278630553299892696332328772917226948737171750731400001000009999573054549511767587269188245524835783764776511699490713560000099999999997263510670483752919000582155149670285401015531685127440000009999999999726351067048375291900058215514967028540101553168512744000000999999999972635106704837529190005821551496702854010155316851274400000099999999997263510670483752919000582155149670285401015531685127440000009999999999726351067048375291900058215514967028540101553168512744000000999999999972635106704837529190005821551496702854010155316851274400000099999999928846481793561460792722468064812278804990961241190883322
 100000000068415435050878718047592527826292565972363810026487383867000010000099999989514722750869223958751663951823598584539690046873393900001000000000000017975198254618221195382011589062155045530275568966460000100000000000001797519825461822119538201158906215504553027556896646000010000000000000179751982546182211953820115890621550455302755689664600001000000000000017975198254618221195382011589062155045530275568966460000100000000000001797519825461822119538201158906215504553027556896646000010000000000000179751982546182211953820115890621550455302755689664600001000000000000017975198254618221195382011589062155045530275568966460000100000000000002995752505165502475761237822155127441812967721202710000010000000000000299575250516550247576123782215512744181296772120271000001000000000000029957525051655024757612378221551274418129677212027100000100000000000002995752505165502475761237822155127441812967721202710000010000000000000299575250516550247576123782215512744181296772120271000001000000000000029957525051655024757612378221551274418129677212027100000100000000000002995752505165502475761237822155127441812967721202710
 100000999912323893667935062448862551718188245281560994914280813649000009999999693500612541492295732462622775345032535004593048342278987800001000000000525446693763540662836390172699248058207097223428998168960000100000000052544669376354066283639017269924805820709722342899816896000010000000005254466937635406628363901726992480582070972234289981689600001000000000525446693763540662836390172699248058207097223428998168960000100000000052544669376354066283639017269924805820709722342899816896000010000000005254466937635406628363901726992480582070972234289981689600001000000000525446693763540662836390172699248058207097223428998168960000100000000087569456039748167968605426720171084488779848958631023644000010000000008756945603974816796860542672017108448877984895863102364400001000000000875694560397481679686054267201710844887798489586310236440000100000000087569456039748167968605426720171084488779848958631023644000010000000008756945603974816796860542672017108448877984895863102364400001000000000875694560397481679686054267201710844887798489586310236440000100000000087569456039748167968605426720171084488779848958631023644
opaque symGh15 : symmTest Gh15=true := by decide +kernel
opaque certGh15 : Horner tG 0 15 Gh15 :=
  Horner.lift (m:=1120967610133474505917169873) (d:=16384000000000000000000000000000) tinyG (by decide) (by norm_num [tG,P,T])
    certGh14 symGh14 symGh15 (by decide +kernel)

end
end Metronome.Certified.HalfStep.Concrete.Rows
end

/- SG4 -/
section
namespace Metronome.Certified.HalfStep.Concrete.Rows
noncomputable section
opaque Gzero : Approx Gh15 (U tG) (10^12) := Horner.finish tinyG certGh15
def Gp1 : Pack := rotationRows 100000000000000375049353028771696342230927734484599846718481343648000010000000000001310580436610038324924409749935748715352603787504963200000999999999999997753181373899342935438195314220633885851733133863010000099999999999999775318137389934293543819531422063388585173313386301000009999999999999977531813738993429354381953142206338858517331338630100000999999999999997753181373899342935438195314220633885851733133863010000099999999999999775318137389934293543819531422063388585173313386301000009999999999999977531813738993429354381953142206338858517331338630100001000000001368310242178164265024334381574274661294907701256916666810000099999999999999625558695051839617878549303885355855111485989545527000009999999999999962555869505183961787854930388535585511148598954552700000999999999999996255586950518396178785493038853558551114859895455270000099999999999999625558695051839617878549303885355855111485989545527000009999999999999962555869505183961787854930388535585511148598954552700000999999999999996255586950518396178785493038853558551114859895455270000100000999999990263650909386210601812970329964555403124400614650219
 100000000005485812786259854199805714084896497287258613484841809142000010000000019154474436628138357947644955889989300367806064383658285700000999999999967161361786763655891078702651467482377589079138214580410000099999999996716136178676365589107870265146748237758907913821458041000009999999999671613617867636558910787026514674823775890791382145804100000999999999967161361786763655891078702651467482377589079138214580410000099999999996716136178676365589107870265146748237758907913821458041000009999999999671613617867636558910787026514674823775890791382145804100001000009999146080249310832780192078680834352009976456098570195945050000099999999994527517699968856249149986193071438136506327379719854189000009999999999452751769996885624914998619307143813650632737971985418900000999999999945275176999688562491499861930714381365063273797198541890000099999999994527517699968856249149986193071438136506327379719854189000009999999999452751769996885624914998619307143813650632737971985418900000999999999945275176999688562491499861930714381365063273797198541890000099999999857696268800289819681010091855175394070404142427341573809
 100000000136824864563727271103364337049041679830815010654935629918000010000099999958060278187590717904396999418821809946066568224665324500001000000000000071900163834256894525873641131848281878244807666421630000100000000000007190016383425689452587364113184828187824480766642163000010000000000000719001638342568945258736411318482818782448076664216300001000000000000071900163834256894525873641131848281878244807666421630000100000000000007190016383425689452587364113184828187824480766642163000010000000000000719001638342568945258736411318482818782448076664216300001000000000000071900163834256894525873641131848281878244807666421630000100000000000011982449706148921827880317713698273968938091771473949000010000000000001198244970614892182788031771369827396893809177147394900001000000000000119824497061489218278803177136982739689380917714739490000100000000000011982449706148921827880317713698273968938091771473949000010000000000001198244970614892182788031771369827396893809177147394900001000000000000119824497061489218278803177136982739689380917714739490000100000000000011982449706148921827880317713698273968938091771473949
 100000999824446789344892359359784343033366559667910042898543706756000009999999387031652970557582632591305637124195489572820257039687287900001000000001050879565020662221997121040757387824359866170735332565450000100000000105087956502066222199712104075738782435986617073533256545000010000000010508795650206622219971210407573878243598661707353325654500001000000001050879565020662221997121040757387824359866170735332565450000100000000105087956502066222199712104075738782435986617073533256545000010000000010508795650206622219971210407573878243598661707353325654500001000000001050879565020662221997121040757387824359866170735332565450000100000000175126623420600122129807039596708473603362798302936304326000010000000017512662342060012212980703959670847360336279830293630432600001000000001751266234206001221298070395967084736033627983029363043260000100000000175126623420600122129807039596708473603362798302936304326000010000000017512662342060012212980703959670847360336279830293630432600001000000001751266234206001221298070395967084736033627983029363043260000100000000175126623420600122129807039596708473603362798302936304326
opaque symGp1 : symmTest Gp1=true := by decide +kernel
opaque certGp1 : Approx Gp1 (U (2*tG)) 4000001000001 := by
  have he := symm_sqr (k:=4000001000001) (m:=2*D) Gzero symGh15 symGp1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact he
def Gp2 : Pack := rotationRows 100000000000001502448047187960855012790014308096592621044817028606000010000000000005241830948019473585098481038606761889197268635709403400000999999999999991013129746895449842999241523212673473894373850845310000099999999999999101312974689544984299924152321267347389437385084531000009999999999999910131297468954498429992415232126734738943738508453100000999999999999991013129746895449842999241523212673473894373850845310000099999999999999101312974689544984299924152321267347389437385084531000009999999999999910131297468954498429992415232126734738943738508453100001000000002736503628759244263394173556747307876178362693408858632540000099999999999998502415999040377393753481832167692871990163702825827000009999999999999850241599904037739375348183216769287199016370282582700000999999999999985024159990403773937534818321676928719901637028258270000099999999999998502415999040377393753481832167692871990163702825827000009999999999999850241599904037739375348183216769287199016370282582700000999999999999985024159990403773937534818321676928719901637028258270000100000999999961055809839908521193394238642760321655448536343974892
 100000000010996294006130696690329494647953541864130241987599152236000010000000038303564938276756840674784431486159858333942554347203706100000999999999934327162102239254777160676248002903853205949205265401880000099999999993432716210223925477716067624800290385320594920526540188000009999999999343271621022392547771606762480029038532059492052654018800000999999999934327162102239254777160676248002903853205949205265401880000099999999993432716210223925477716067624800290385320594920526540188000009999999999343271621022392547771606762480029038532059492052654018800001000009998292045126662949515448558749312638032038107253510672220180000099999999989057022990374808500537190238280204487414341261372857268000009999999998905702299037480850053719023828020448741434126137285726800000999999999890570229903748085005371902382802044874143412613728572680000099999999989057022990374808500537190238280204487414341261372857268000009999999998905702299037480850053719023828020448741434126137285726800000999999999890570229903748085005371902382802044874143412613728572680000099999999715405761427425071706104134487701738136925461357872078544
 100000000273625651975348406124903353778748577228323751379593179305000010000099999832252227057251712562680672377872728297704765642946747200001000000000000287595590858572629406078395617210973670188485417242620000100000000000028759559085857262940607839561721097367018848541724262000010000000000002875955908585726294060783956172109736701884854172426200001000000000000287595590858572629406078395617210973670188485417242620000100000000000028759559085857262940607839561721097367018848541724262000010000000000002875955908585726294060783956172109736701884854172426200001000000000000287595590858572629406078395617210973670188485417242620000100000000000047925311524749472778043255210118965844089313240771688000010000000000004792531152474947277804325521011896584408931324077168800001000000000000479253115247494727780432552101189658440893132407716880000100000000000047925311524749472778043255210118965844089313240771688000010000000000004792531152474947277804325521011896584408931324077168800001000000000000479253115247494727780432552101189658440893132407716880000100000000000047925311524749472778043255210118965844089313240771688
 100000999648089740418670597319373884082057830337985411168141880754000009999998774185263518343280678114770753976860692529272290993446488500001000000002101703386872143869987654321365056244744188598970882891620000100000000210170338687214386998765432136505624474418859897088289162000010000000021017033868721438699876543213650562447441885989708828916200001000000002101703386872143869987654321365056244744188598970882891620000100000000210170338687214386998765432136505624474418859897088289162000010000000021017033868721438699876543213650562447441885989708828916200001000000002101703386872143869987654321365056244744188598970882891620000100000000350204022292816062543312314802159175847624617639745862456000010000000035020402229281606254331231480215917584762461763974586245600001000000003502040222928160625433123148021591758476246176397458624560000100000000350204022292816062543312314802159175847624617639745862456000010000000035020402229281606254331231480215917584762461763974586245600001000000003502040222928160625433123148021591758476246176397458624560000100000000350204022292816062543312314802159175847624617639745862456
opaque symGp2 : symmTest Gp2=true := by decide +kernel
opaque certGp2 : Approx Gp2 (U (4*tG)) 16000005000005 := by
  have he := symm_sqr (k:=16000005000005) (m:=2*D) certGp1 symGp1 symGp2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show 2*(2*tG)=(4*tG) by unfold tG; ring] at he
def Gp3 : Pack := rotationRows 100000000000006027790841296235837391779506282168003985830097678708000010000000000020963389036087846462413161233705768709371094037629698200000999999999999964055768634148476820181805352357295864563234745655230000099999999999996405576863414847682018180535235729586456323474565523000009999999999999640557686341484768201818053523572958645632347456552300000999999999999964055768634148476820181805352357295864563234745655230000099999999999996405576863414847682018180535235729586456323474565523000009999999999999640557686341484768201818053523572958645632347456552300001000000005472539772003678586826214933397150457257428297422304851750000099999999999994011116104532294252364588623905566536308637529989857000009999999999999401111610453229425236458862390556653630863752998985700000999999999999940111161045322942523645886239055665363086375299898570000099999999999994011116104532294252364588623905566536308637529989857000009999999999999401111610453229425236458862390556653630863752998985700000999999999999940111161045322942523645886239055665363086375299898570000100000999999844232892233522962665036156805678105986318861878845363
 100000000022091214744545953193500814231486074916179071785174383368000010000000076585532989647761551068389167021560301798762956793302350200000999999999868672192574754385483171441088133537913332183365663987120000099999999986867219257475438548317144108813353791333218336566398712000009999999998686721925747543854831714410881335379133321833656639871200000999999999868672192574754385483171441088133537913332183365663987120000099999999986867219257475438548317144108813353791333218336566398712000009999999998686721925747543854831714410881335379133321833656639871200001000009996583628980595017629157661305814872403330894045096617024260000099999999978122013568951510423441299200315747041328182831727348091000009999999997812201356895151042344129920031574704132818283172734809100000999999999781220135689515104234412992003157470413281828317273480910000099999999978122013568951510423441299200315747041328182831727348091000009999999997812201356895151042344129920031574704132818283172734809100000999999999781220135689515104234412992003157470413281828317273480910000099999999430864441945447066588501824041135937045171809412971428439
 100000000547154555489788675570078145499086861705015195921217653703000010000099999329098091950861436223223313602653161289574603246567261500001000000000001150341351618073481610800203614309778811748012654940590000100000000000115034135161807348161080020361430977881174801265494059000010000000000011503413516180734816108002036143097788117480126549405900001000000000001150341351618073481610800203614309778811748012654940590000100000000000115034135161807348161080020361430977881174801265494059000010000000000011503413516180734816108002036143097788117480126549405900001000000000001150341351618073481610800203614309778811748012654940590000100000000000191665271187088881942063188422452742485678574058328669000010000000000019166527118708888194206318842245274248567857405832866900001000000000001916652711870888819420631884224527424856785740583286690000100000000000191665271187088881942063188422452742485678574058328669000010000000000019166527118708888194206318842245274248567857405832866900001000000000001916652711870888819420631884224527424856785740583286690000100000000000191665271187088881942063188422452742485678574058328669
 100000999292965359450424415690017309302896549304283024197661414212000009999997548860324858205304647247766584045061919855473578185095589700001000000004203180176715405236763743694760835835409246067941815872760000100000000420318017671540523676374369476083583540924606794181587276000010000000042031801767154052367637436947608358354092460679418158727600001000000004203180176715405236763743694760835835409246067941815872760000100000000420318017671540523676374369476083583540924606794181587276000010000000042031801767154052367637436947608358354092460679418158727600001000000004203180176715405236763743694760835835409246067941815872760000100000000700210587333922391324053843812768551330731547033538764344000010000000070021058733392239132405384381276855133073154703353876434400001000000007002105873339223913240538438127685513307315470335387643440000100000000700210587333922391324053843812768551330731547033538764344000010000000070021058733392239132405384381276855133073154703353876434400001000000007002105873339223913240538438127685513307315470335387643440000100000000700210587333922391324053843812768551330731547033538764344
opaque symGp3 : symmTest Gp3=true := by decide +kernel
opaque certGp3 : Approx Gp3 (U (8*tG)) 64000021000021 := by
  have he := symm_sqr (k:=64000021000021) (m:=2*D) certGp2 symGp2 symGp3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show 2*(4*tG)=(8*tG) by unfold tG; ring] at he
def Gp4 : Pack := rotationRows 100000000000024255049507327529716296421255089369867019983138261409000010000000000083821944292148285832893245261452424597850040135943536000000999999999999856249321770866578035118145337970102061896786002314660000099999999999985624932177086657803511814533797010206189678600231466000009999999999998562493217708665780351181453379701020618967860023146600000999999999999856249321770866578035118145337970102061896786002314660000099999999999985624932177086657803511814533797010206189678600231466000009999999999998562493217708665780351181453379701020618967860023146600001000000010943209097348322658095756373881536248354952165056292431630000099999999999976056118976836047838547158608784548192131819539028248000009999999999997605611897683604783854715860878454819213181953902824800000999999999999760561189768360478385471586087845481921318195390282480000099999999999976056118976836047838547158608784548192131819539028248000009999999999997605611897683604783854715860878454819213181953902824800000999999999999760561189768360478385471586087845481921318195390282480000100000999999377008843969078634347692261068056652684065138475676726
 100000000044576559352667895050547941364422266128418009006031686036000010000000153084189684112442672766531191327096588538280116352877362800000999999999737416772138227367378250347228038612126047128495755389630000099999999973741677213822736737825034722803861212604712849575538963000009999999997374167721382273673782503472280386121260471284957553896300000999999999737416772138227367378250347228038612126047128495755389630000099999999973741677213822736737825034722803861212604712849575538963000009999999997374167721382273673782503472280386121260471284957553896300001000009993165414590572218718332709044810912366219232300722947804230000099999999956276035158076501149977479273658461107354301716727517859000009999999995627603515807650114997747927365846110735430171672751785900000999999999562760351580765011499774792736584611073543017167275178590000099999999956276035158076501149977479273658461107354301716727517859000009999999995627603515807650114997747927365846110735430171672751785900000999999999562760351580765011499774792736584611073543017167275178590000099999998861940750355421321998205353700038633282065274889698506162
 100000001093918600681552513672914217702523339397050819311079647619000010000099997317110143379380522221140716210705810146436409718387441500001000000000004601029378922088674389949073297923360631041942733807420000100000000000460102937892208867438994907329792336063104194273380742000010000000000046010293789220886743899490732979233606310419427338074200001000000000004601029378922088674389949073297923360631041942733807420000100000000000460102937892208867438994907329792336063104194273380742000010000000000046010293789220886743899490732979233606310419427338074200001000000000004601029378922088674389949073297923360631041942733807420000100000000000766372062099641470472166813818993596323200366957198044000010000000000076637206209964147047216681381899359632320036695719804400001000000000007663720620996414704721668138189935963232003669571980440000100000000000766372062099641470472166813818993596323200366957198044000010000000000076637206209964147047216681381899359632320036695719804400001000000000007663720620996414704721668138189935963232003669571980440000100000000000766372062099641470472166813818993596323200366957198044
 100000998573084121384016406203764127076929525527336984553398472071000009999995099695569825779103435434519701878635990554171596751091795500001000000008405424983292307555610771379205276377391617655766644110050000100000000840542498329230755561077137920527637739161765576664411005000010000000084054249832923075556107713792052763773916176557666441100500001000000008405424983292307555610771379205276377391617655766644110050000100000000840542498329230755561077137920527637739161765576664411005000010000000084054249832923075556107713792052763773916176557666441100500001000000008405424983292307555610771379205276377391617655766644110050000100000001399626877111885190151008285177847740238064275349512021602000010000000139962687711188519015100828517784774023806427534951202160200001000000013996268771118851901510082851778477402380642753495120216020000100000001399626877111885190151008285177847740238064275349512021602000010000000139962687711188519015100828517784774023806427534951202160200001000000013996268771118851901510082851778477402380642753495120216020000100000001399626877111885190151008285177847740238064275349512021602
opaque symGp4 : symmTest Gp4=true := by decide +kernel
opaque certGp4 : Approx Gp4 (U (16*tG)) 256000085000085 := by
  have he := symm_sqr (k:=256000085000085) (m:=2*D) certGp3 symGp3 symGp4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show 2*(8*tG)=(16*tG) by unfold tG; ring] at he

end
end Metronome.Certified.HalfStep.Concrete.Rows
end

/- SG8 -/
section
namespace Metronome.Certified.HalfStep.Concrete.Rows
noncomputable section
def Gp5 : Pack := rotationRows 100000000000098169630581475962413136900073439276282422968918758401000010000000000335032744492316344396359650126079581868667259895305127200000999999999999425211262174170882056807679675653241091767162501276930000099999999999942521126217417088205680767967565324109176716250127693000009999999999994252112621741708820568076796756532410917671625012769300000999999999999425211262174170882056807679675653241091767162501276930000099999999999942521126217417088205680767967565324109176716250127693000009999999999994252112621741708820568076796756532410917671625012769300001000000021878932377850486986002277534943501256010112912369361194410000099999999999904318314431703660263324120032153169964919357587011299000009999999999990431831443170366026332412003215316996491935758701129900000999999999999043183144317036602633241200321531699649193575870112990000099999999999904318314431703660263324120032153169964919357587011299000009999999999990431831443170366026332412003215316996491935758701129900000999999999999043183144317036602633241200321531699649193575870112990000100000999997508654407709718103994847957595657186726897285802302987
 100000000090726604899473002257253254793253014246871825260114515942000010000000305816971090924435846513804021972764498648034314065126346600000999999999475130391659713501193661206840562829185883217311400558810000099999999947513039165971350119366120684056282918588321731140055881000009999999994751303916597135011936612068405628291858832173114005588100000999999999475130391659713501193661206840562829185883217311400558810000099999999947513039165971350119366120684056282918588321731140055881000009999999994751303916597135011936612068405628291858832173114005588100001000009986323469452639505956558844008857902507692090309469437525200000099999999912681201419232744098504660940040216247705670622588407636000009999999991268120141923274409850466094004021624770567062258840763600000999999999126812014192327440985046609400402162477056706225884076360000099999999912681201419232744098504660940040216247705670622588407636000009999999991268120141923274409850466094004021624770567062258840763600000999999999126812014192327440985046609400402162477056706225884076360000099999997724730484760401462586482588213657655970803556101902415889
 100000002186247066609461952113498122678490490348217211784970463474000010000099989274251591638295973900228690729940458173657946513463379700001000000000018401302457159817812566653786850296435883952559338467130000100000000001840130245715981781256665378685029643588395255933846713000010000000000184013024571598178125666537868502964358839525593384671300001000000000018401302457159817812566653786850296435883952559338467130000100000000001840130245715981781256665378685029643588395255933846713000010000000000184013024571598178125666537868502964358839525593384671300001000000000018401302457159817812566653786850296435883952559338467130000100000000003063156521072606577338145372581299034227814947614218306000010000000000306315652107260657733814537258129903422781494761421830600001000000000030631565210726065773381453725812990342278149476142183060000100000000003063156521072606577338145372581299034227814947614218306000010000000000306315652107260657733814537258129903422781494761421830600001000000000030631565210726065773381453725812990342278149476142183060000100000000003063156521072606577338145372581299034227814947614218306
 100000997094861507125072135932476556184863385236223299052033917630000009999990207416469230412116677159942471473932290703518554147493414400001000000016806876836484295117924995845788318928553827460419143399780000100000001680687683648429511792499584578831892855382746041914339978000010000000168068768364842951179249958457883189285538274604191433997800001000000016806876836484295117924995845788318928553827460419143399780000100000001680687683648429511792499584578831892855382746041914339978000010000000168068768364842951179249958457883189285538274604191433997800001000000016806876836484295117924995845788318928553827460419143399780000100000002796040878545594842025269065343750989701924885157166869454000010000000279604087854559484202526906534375098970192488515716686945400001000000027960408785455948420252690653437509897019248851571668694540000100000002796040878545594842025269065343750989701924885157166869454000010000000279604087854559484202526906534375098970192488515716686945400001000000027960408785455948420252690653437509897019248851571668694540000100000002796040878545594842025269065343750989701924885157166869454
opaque symGp5 : symmTest Gp5=true := by decide +kernel
opaque certGp5 : Approx Gp5 (U (32*tG)) 1024000341000341 := by
  have he := symm_sqr (k:=1024000341000341) (m:=2*D) certGp4 symGp4 symGp5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show 2*(16*tG)=(32*tG) by unfold tG; ring] at he
def Gp6 : Pack := rotationRows 100000000000401847243574594422404007705954639605871573628266176603000010000000001338056607845629230329900512800994660756195174817475698900000999999999997702620682816435793941677162310024665960025493861402950000099999999999770262068281643579394167716231002466596002549386140295000009999999999977026206828164357939416771623100246659600254938614029500000999999999997702620682816435793941677162310024665960025493861402950000099999999999770262068281643579394167716231002466596002549386140295000009999999999977026206828164357939416771623100246659600254938614029500001000000043727889351937042984329839324390178531087847507309873349690000099999999999618033566182046247243759466568596914906414086105113251000009999999999961803356618204624724375946656859691490641408610511325100000999999999996180335661820462472437594665685969149064140861051132510000099999999999618033566182046247243759466568596914906414086105113251000009999999999961803356618204624724375946656859691490641408610511325100000999999999996180335661820462472437594665685969149064140861051132510000100000999990039583153415735700504208103641765482637332696375348048
 100000000187722621910816577838995832813844162628380768145086218008000010000000610197195413260999374938896900419756072865857389190113563300000999999998951506428257968887781891622253294658224575227183265524630000099999999895150642825796888778189162225329465822457522718326552463000009999999989515064282579688877818916222532946582245752271832655246300000999999998951506428257968887781891622253294658224575227183265524630000099999999895150642825796888778189162225329465822457522718326552463000009999999989515064282579688877818916222532946582245752271832655246300001000009972617609885377769853192957520287305240048751924196360704560000099999999825887682099358070884909004597934781512585181053702398687000009999999982588768209935807088490900459793478151258518105370239868700000999999998258876820993580708849090045979347815125851810537023986870000099999999825887682099358070884909004597934781512585181053702398687000009999999982588768209935807088490900459793478151258518105370239868700000999999998258876820993580708849090045979347815125851810537023986870000099999995452869008973935416031319239875147930870396432872101204013
 100000004365909462097183116210546285543892594142850664275839555875000010000099957144592966603903449224062236748083418951032927437316421600001000000000073580662881759778181255933980371936223802543530530304230000100000000007358066288175977818125593398037193622380254353053030423000010000000000735806628817597781812559339803719362238025435305303042300001000000000073580662881759778181255933980371936223802543530530304230000100000000007358066288175977818125593398037193622380254353053030423000010000000000735806628817597781812559339803719362238025435305303042300001000000000073580662881759778181255933980371936223802543530530304230000100000000012233660414588610105873376117037665469770927312616920676000010000000001223366041458861010587337611703766546977092731261692067600001000000000122336604145886101058733761170376654697709273126169206760000100000000012233660414588610105873376117037665469770927312616920676000010000000001223366041458861010587337611703766546977092731261692067600001000000000122336604145886101058733761170376654697709273126169206760000100000000012233660414588610105873376117037665469770927312616920676
 100000993985142076742333919531816543022748727900927950220153381214000009999980447936514767032097638515722293437627989961673310230759494100001000000033596011323959060923912524676850546130694922021333169722230000100000003359601132395906092391252467685054613069492202133316972223000010000000335960113239590609239125246768505461306949220213331697222300001000000033596011323959060923912524676850546130694922021333169722230000100000003359601132395906092391252467685054613069492202133316972223000010000000335960113239590609239125246768505461306949220213331697222300001000000033596011323959060923912524676850546130694922021333169722230000100000005578945786635529137142298485946694912666202124701166752579000010000000557894578663552913714229848594669491266620212470116675257900001000000055789457866355291371422984859466949126662021247011667525790000100000005578945786635529137142298485946694912666202124701166752579000010000000557894578663552913714229848594669491266620212470116675257900001000000055789457866355291371422984859466949126662021247011667525790000100000005578945786635529137142298485946694912666202124701166752579
opaque symGp6 : symmTest Gp6=true := by decide +kernel
opaque certGp6 : Approx Gp6 (U (64*tG)) 4096001365001365 := by
  have he := symm_sqr (k:=4096001365001365) (m:=2*D) certGp5 symGp5 symGp6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show 2*(32*tG)=(64*tG) by unfold tG; ring] at he
def Gp7 : Pack := rotationRows 100000000001680303491539180546972999921313734844466596306943346963000010000000005335088880849700440502477269345557955769287771055462132700000999999999990825705143868842840931130789788016739684809900902991700000099999999999082570514386884284093113078978801673968480990090299170000009999999999908257051438688428409311307897880167396848099009029917000000999999999990825705143868842840931130789788016739684809900902991700000099999999999082570514386884284093113078978801673968480990090299170000009999999999908257051438688428409311307897880167396848099009029917000001000000087335621678909007487232601024509598331061389799609269467630000099999999998478369280524931074470562642192069495869809821775400884000009999999999847836928052493107447056264219206949586980982177540088400000999999999984783692805249310744705626421920694958698098217754008840000099999999998478369280524931074470562642192069495869809821775400884000009999999999847836928052493107447056264219206949586980982177540088400000999999999984783692805249310744705626421920694958698098217754008840000100000999960198267886200987651696653691592908681861440209541793263
 100000000400322403978415735482012084031167304682773629073725886885000010000001214400303094715558769455589681991037937782629771099429454600000999999997908459178699415618578223079921777534164402704098184620470000099999999790845917869941561857822307992177753416440270409818462047000009999999979084591786994156185782230799217775341644027040981846204700000999999997908459178699415618578223079921777534164402704098184620470000099999999790845917869941561857822307992177753416440270409818462047000009999999979084591786994156185782230799217775341644027040981846204700001000009945118780580497092997715482054183899737431296014150828658700000099999999653945914315694384638919575583309473200950767646738435271000009999999965394591431569438463891957558330947320095076764673843527100000999999996539459143156943846389195755833094732009507676467384352710000099999999653945914315694384638919575583309473200950767646738435271000009999999965394591431569438463891957558330947320095076764673843527100000999999996539459143156943846389195755833094732009507676467384352710000099999990919466316939180520199752586211328441768780268675901787678
 100000008703697274144263758583315938084166968080264522527062460388000010000099828976556503824405232193008025461915491742878994942195820000001000000000294093948962954816586331546413738399532457384477808214270000100000000029409394896295481658633154641373839953245738447780821427000010000000002940939489629548165863315464137383995324573844778082142700001000000000294093948962954816586331546413738399532457384477808214270000100000000029409394896295481658633154641373839953245738447780821427000010000000002940939489629548165863315464137383995324573844778082142700001000000000294093948962954816586331546413738399532457384477808214270000100000000048777955482054404027451220748302244167033488192507082356000010000000004877795548205440402745122074830224416703348819250708235600001000000000487779554820544040274512207483022441670334881925070823560000100000000048777955482054404027451220748302244167033488192507082356000010000000004877795548205440402745122074830224416703348819250708235600001000000000487779554820544040274512207483022441670334881925070823560000100000000048777955482054404027451220748302244167033488192507082356
 100000987157267684704549176199702962806470110961599007880160638902000009999961036257418832067933572205088931478346154595762757585382458300001000000067106310467444940407056075984323673665685839143653953810780000100000006710631046744494040705607598432367366568583914365395381078000010000000671063104674449404070560759843236736656858391436539538107800001000000067106310467444940407056075984323673665685839143653953810780000100000006710631046744494040705607598432367366568583914365395381078000010000000671063104674449404070560759843236736656858391436539538107800001000000067106310467444940407056075984323673665685839143653953810780000100000011103088485437399394463593962806775204002584043621480497871000010000001110308848543739939446359396280677520400258404362148049787100001000000111030884854373993944635939628067752040025840436214804978710000100000011103088485437399394463593962806775204002584043621480497871000010000001110308848543739939446359396280677520400258404362148049787100001000000111030884854373993944635939628067752040025840436214804978710000100000011103088485437399394463593962806775204002584043621480497871
opaque symGp7 : symmTest Gp7=true := by decide +kernel
opaque certGp7 : Approx Gp7 (U (128*tG)) 16384005461005461 := by
  have he := symm_sqr (k:=16384005461005461) (m:=2*D) certGp6 symGp6 symGp7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show 2*(64*tG)=(128*tG) by unfold tG; ring] at he
def Gp8 : Pack := rotationRows 100000000007297332057707912980103360824238863565636162766575701010000010000000021194677326200858936047425860633999245540583519911624023200000999999999963440743882001080582720973004685267148492976801168253880000099999999996344074388200108058272097300468526714849297680116825388000009999999999634407438820010805827209730046852671484929768011682538800000999999999963440743882001080582720973004685267148492976801168253880000099999999996344074388200108058272097300468526714849297680116825388000009999999999634407438820010805827209730046852671484929768011682538800001000000174188598753098074308421193827200251204130521206230938097300000099999999993965763450233351318099095181932467454803166907078529102000009999999999396576345023335131809909518193246745480316690707852910200000999999999939657634502333513180990951819324674548031669070785291020000099999999993965763450233351318099095181932467454803166907078529102000009999999999396576345023335131809909518193246745480316690707852910200000999999999939657634502333513180990951819324674548031669070785291020000100000999841115892190761636451463834272154336563845094439632550346
 100000000898483161093702783913612035412227698319477463126051133422000010000002402877357410929680935982218820606970524250697744272126163900000999999995842374861182967697512531707181187279074506115428474979550000099999999584237486118296769751253170718118727907450611542847497955000009999999958423748611829676975125317071811872790745061154284749795500000999999995842374861182967697512531707181187279074506115428474979550000099999999584237486118296769751253170718118727907450611542847497955000009999999958423748611829676975125317071811872790745061154284749795500001000009889778781343058606612143095385566066407975708453096153285940000099999999317119537780105697388590125893643767421079074392948281422000009999999931711953778010569738859012589364376742107907439294828142200000999999993171195377801056973885901258936437674210790743929482814220000099999999317119537780105697388590125893643767421079074392948281422000009999999931711953778010569738859012589364376742107907439294828142200000999999993171195377801056973885901258936437674210790743929482814220000099999981894603736858498374604742840474087173722876251449971297080
 100000017280812917663635157484296901478788664858910891500718598216000010000099319368808185358310239232654847859007076152571561581169481200001000000001174032218712802936558524813315960182571201933273462684730000100000000117403221871280293655852481331596018257120193327346268473000010000000011740322187128029365585248133159601825712019332734626847300001000000001174032218712802936558524813315960182571201933273462684730000100000000117403221871280293655852481331596018257120193327346268473000010000000011740322187128029365585248133159601825712019332734626847300001000000001174032218712802936558524813315960182571201933273462684730000100000000193779906982407853129576465011510850244942477896334848213000010000000019377990698240785312957646501151085024494247789633484821300001000000001937799069824078531295764650115108502449424778963348482130000100000000193779906982407853129576465011510850244942477896334848213000010000000019377990698240785312957646501151085024494247789633484821300001000000001937799069824078531295764650115108502449424778963348482130000100000000193779906982407853129576465011510850244942477896334848213
 100000971107120449368088583036065209358587464854113428626548844268000009999922697013286300769182253085313079990879324056995537580023098100001000000133752785533509363885498217796845548028351177340934847974550000100000013375278553350936388549821779684554802835117734093484797455000010000001337527855335093638854982177968455480283511773409348479745500001000000133752785533509363885498217796845548028351177340934847974550000100000013375278553350936388549821779684554802835117734093484797455000010000001337527855335093638854982177968455480283511773409348479745500001000000133752785533509363885498217796845548028351177340934847974550000100000021969164410614214225700408857788406587650292093661916582070000010000002196916441061421422570040885778840658765029209366191658207000001000000219691644106142142257004088577884065876502920936619165820700000100000021969164410614214225700408857788406587650292093661916582070000010000002196916441061421422570040885778840658765029209366191658207000001000000219691644106142142257004088577884065876502920936619165820700000100000021969164410614214225700408857788406587650292093661916582070
opaque symGp8 : symmTest Gp8=true := by decide +kernel
opaque certGp8 : Approx Gp8 (U (256*tG)) 65536021845021845 := by
  have he := symm_sqr (k:=65536021845021845) (m:=2*D) certGp7 symGp7 symGp8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show 2*(128*tG)=(256*tG) by unfold tG; ring] at he

end
end Metronome.Certified.HalfStep.Concrete.Rows
end

/- SG12 -/
section
namespace Metronome.Certified.HalfStep.Concrete.Rows
noncomputable section
def Gp9 : Pack := rotationRows 100000000033675855641228599715948896197423980369270645984496671199000010000000083479532185893781522438659099403914862274096147225079070800000999999999855120045816063436477045262625775044682992206521001105410000099999999985512004581606343647704526262577504468299220652100110541000009999999998551200458160634364770452626257750446829922065210011054100000999999999855120045816063436477045262625775044682992206521001105410000099999999985512004581606343647704526262577504468299220652100110541000009999999998551200458160634364770452626257750446829922065210011054100001000000346430911137304291846186600555352858347666771770799597067740000099999999976318689462617209497701031069230099270922212843443646535000009999999997631868946261720949770103106923009927092221284344364653500000999999999763186894626172094977010310692300992709222128434436465350000099999999976318689462617209497701031069230099270922212843443646535000009999999997631868946261720949770103106923009927092221284344364653500000999999999763186894626172094977010310692300992709222128434436465350000100000999367098253193454740555744944096730412573608298165845818858
 100000002173936752286967897448167492385766488213133434651797466375000010000004686995006498105287783233154871045688566373656128413364832500000999999991815266284568353539748097744766471928357071965444555748110000099999999181526628456835353974809774476647192835707196544455574811000009999999918152662845683535397480977447664719283570719654445557481100000999999991815266284568353539748097744766471928357071965444555748110000099999999181526628456835353974809774476647192835707196544455574811000009999999918152662845683535397480977447664719283570719654445557481100001000009777777587266983791804502803699405225079593665080101419893940000099999998675346564990363574128514572345695155941308306168353213793000009999999867534656499036357412851457234569515594130830616835321379300000999999986753465649903635741285145723456951559413083061683532137930000099999998675346564990363574128514572345695155941308306168353213793000009999999867534656499036357412851457234569515594130830616835321379300000999999986753465649903635741285145723456951559413083061683532137930000099999964017767455841540733157559043072986825642930349740493617560
 100000033945463078503116327778579826203224235173801493851831608229000010000097309515241710209478477600072917405151047907294863565460503800001000000004669273178023642721840572914100407454139896643631647165680000100000000466927317802364272184057291410040745413989664363164716568000010000000046692731780236427218405729141004074541398966436316471656800001000000004669273178023642721840572914100407454139896643631647165680000100000000466927317802364272184057291410040745413989664363164716568000010000000046692731780236427218405729141004074541398966436316471656800001000000004669273178023642721840572914100407454139896643631647165680000100000000763241437128171716776582026051692935883648879060343580076000010000000076324143712817171677658202605169293588364887906034358007600001000000007632414371281717167765820260516929358836488790603435800760000100000000763241437128171716776582026051692935883648879060343580076000010000000076324143712817171677658202605169293588364887906034358007600001000000007632414371281717167765820260516929358836488790603435800760000100000000763241437128171716776582026051692935883648879060343580076
 100000929775699325602767881430954593228735898172524142526996267145000009999848381914179752355838292338524191395356927079178619695817372300001000000264747569013463492954731753327728578560191843641076397528710000100000026474756901346349295473175332772857856019184364107639752871000010000002647475690134634929547317533277285785601918436410763975287100001000000264747569013463492954731753327728578560191843641076397528710000100000026474756901346349295473175332772857856019184364107639752871000010000002647475690134634929547317533277285785601918436410763975287100001000000264747569013463492954731753327728578560191843641076397528710000100000042852525773696962631160988844535274866892559141745493621326000010000004285252577369696263116098884453527486689255914174549362132600001000000428525257736969626311609888445352748668925591417454936213260000100000042852525773696962631160988844535274866892559141745493621326000010000004285252577369696263116098884453527486689255914174549362132600001000000428525257736969626311609888445352748668925591417454936213260000100000042852525773696962631160988844535274866892559141745493621326
opaque symGp9 : symmTest Gp9=true := by decide +kernel
opaque certGp9 : Approx Gp9 (U (512*tG)) 262144087381087381 := by
  have he := symm_sqr (k:=262144087381087381) (m:=2*D) certGp8 symGp8 symGp9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show 2*(256*tG)=(512*tG) by unfold tG; ring] at he
def Gp10 : Pack := rotationRows 100000000168421176279201394235336853787808391731824115004340934498000010000000321507059827890434836563075864277261219419640533985991076000000999999999435226474853773827276036528512400718137327184243784410750000099999999943522647485377382727603652851240071813732718424378441075000009999999994352264748537738272760365285124007181373271842437844107500000999999999435226474853773827276036528512400718137327184243784410750000099999999943522647485377382727603652851240071813732718424378441075000009999999994352264748537738272760365285124007181373271842437844107500001000000684957639810290604030786235206460634659510966905513545317550000099999999909477583327745765364069179722819725807968703187773883860000009999999990947758332774576536406917972281972580796870318777388386000000999999999094775833277457653640691797228197258079687031877738838600000099999999909477583327745765364069179722819725807968703187773883860000009999999990947758332774576536406917972281972580796870318777388386000000999999999094775833277457653640691797228197258079687031877738838600000100000997490260070622479903480220580612329387543040077381422460871
 100000005725767487279179551722169403304518026650801258178208521730000010000008787439111500963211747885256316108950598116984934220138395800000999999984369458614363542137135838012150284340457661604301376526330000099999998436945861436354213713583801215028434045766160430137652633000009999999843694586143635421371358380121502843404576616043013765263300000999999984369458614363542137135838012150284340457661604301376526330000099999998436945861436354213713583801215028434045766160430137652633000009999999843694586143635421371358380121502843404576616043013765263300001000009548863835486048785396191232814276440592984191513476005752350000099999997545780463514347413915857702487014513729662428737272947954000009999999754578046351434741391585770248701451372966242873727294795400000999999975457804635143474139158577024870145137296624287372729479540000099999997545780463514347413915857702487014513729662428737272947954000009999999754578046351434741391585770248701451372966242873727294795400000999999975457804635143474139158577024870145137296624287372729479540000099999928993539129970664393564837834692191119592298456610296857275
 100000064601117653848679548809450575134427092471389654201468082031000010000089560436838837157487633340208471878686455936364995982740354200001000000018336954288417994648959844585907917310562683332427528077750000100000001833695428841799464895984458590791731056268333242752807775000010000000183369542884179946489598445859079173105626833324275280777500001000000018336954288417994648959844585907917310562683332427528077750000100000001833695428841799464895984458590791731056268333242752807775000010000000183369542884179946489598445859079173105626833324275280777500001000000018336954288417994648959844585907917310562683332427528077750000100000002939493118426426832791433836473392102577550999167871918409000010000000293949311842642683279143383647339210257755099916787191840900001000000029394931184264268327914338364733921025775509991678719184090000100000002939493118426426832791433836473392102577550999167871918409000010000000293949311842642683279143383647339210257755099916787191840900001000000029394931184264268327914338364733921025775509991678719184090000100000002939493118426426832791433836473392102577550999167871918409
 100000813428372511520968904028180996952141870891740025889919044720000009999712384014431022879096931726192816742522163317315755320744122500001000000511448733872317107372369758139789040601443641736641652490370000100000051144873387231710737236975813978904060144364173664165249037000010000005114487338723171073723697581397890406014436417366416524903700001000000511448733872317107372369758139789040601443641736641652490370000100000051144873387231710737236975813978904060144364173664165249037000010000005114487338723171073723697581397890406014436417366416524903700001000000511448733872317107372369758139789040601443641736641652490370000100000080342300448008806507409236629175853262611355290827155551047000010000008034230044800880650740923662917585326261135529082715555104700001000000803423004480088065074092366291758532626113552908271555510470000100000080342300448008806507409236629175853262611355290827155551047000010000008034230044800880650740923662917585326261135529082715555104700001000000803423004480088065074092366291758532626113552908271555510470000100000080342300448008806507409236629175853262611355290827155551047
opaque symGp10 : symmTest Gp10=true := by decide +kernel
opaque certGp10 : Approx Gp10 (U (1024*tG)) 1572864524287524287 := by
  have he := symm_sqr (k:=1572864524287524287) (m:=3*D) certGp9 symGp9 symGp10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show 2*(512*tG)=(1024*tG) by unfold tG; ring] at he
def Gp11 : Pack := rotationRows 100000000902853286165028733160837149379311051870476216313544355859000010000001158952651390025558739594897209786849905088384128548498809300000999999997914482347310958437183435179459239331809622965743576603930000099999999791448234731095843718343517945923933180962296574357660393000009999999979144823473109584371834351794592393318096229657435766039300000999999997914482347310958437183435179459239331809622965743576603930000099999999791448234731095843718343517945923933180962296574357660393000009999999979144823473109584371834351794592393318096229657435766039300001000001337445994611683995536471339097674518507459657564025730866060000099999999679032190189843770128746568629736101534530692924342646365000009999999967903219018984377012874656862973610153453069292434264636500000999999996790321901898437701287465686297361015345306929243426463650000099999999679032190189843770128746568629736101534530692924342646365000009999999967903219018984377012874656862973610153453069292434264636500000999999996790321901898437701287465686297361015345306929243426463650000100000990147039986300676903424106610100428741341653774983263109333
 100000015733605862391217793588365221590070170649943865838096974551000010000014504277719718367721673456873222705850596710085934141952605200000999999973177156402566089401822907081668607386665173002481608582540000099999997317715640256608940182290708166860738666517300248160858254000009999999731771564025660894018229070816686073866651730024816085825400000999999973177156402566089401822907081668607386665173002481608582540000099999997317715640256608940182290708166860738666517300248160858254000009999999731771564025660894018229070816686073866651730024816085825400001000009074138327005050598475203765145446366279346383064101520654940000099999996064472416777941950089240232561874395219977678873030353148000009999999606447241677794195008924023256187439521997767887303035314800000999999960644724167779419500892402325618743952199776788730303531480000099999996064472416777941950089240232561874395219977678873030353148000009999999606447241677794195008924023256187439521997767887303035314800000999999960644724167779419500892402325618743952199776788730303531480000099999862111321190340638240160449840740346477654974219044814926935
 100000110482385875050378221809218440935624824660173283769487474480000010000061749814227803385151202753976764148684739474955444609325247000001000000068804021627763230669988122036305830346836726699541878130140000100000006880402162776323066998812203630583034683672669954187813014000010000000688040216277632306699881220363058303468367266995418781301400001000000068804021627763230669988122036305830346836726699541878130140000100000006880402162776323066998812203630583034683672669954187813014000010000000688040216277632306699881220363058303468367266995418781301400001000000068804021627763230669988122036305830346836726699541878130140000100000010596138526994519394190581917346622627703665226318157703399000010000001059613852699451939419058191734662262770366522631815770339900001000000105961385269945193941905819173466226277036652263181577033990000100000010596138526994519394190581917346622627703665226318157703399000010000001059613852699451939419058191734662262770366522631815770339900001000000105961385269945193941905819173466226277036652263181577033990000100000010596138526994519394190581917346622627703665226318157703399
 100000478007200963546737846871407580260450321541156098808321872780000009999511781705399295102171953537344166372159512422905267800171084200001000000901624620180209937530849739075968947224056176977283078434050000100000090162462018020993753084973907596894722405617697728307843405000010000009016246201802099375308497390759689472240561769772830784340500001000000901624620180209937530849739075968947224056176977283078434050000100000090162462018020993753084973907596894722405617697728307843405000010000009016246201802099375308497390759689472240561769772830784340500001000000901624620180209937530849739075968947224056176977283078434050000100000132610539151710790598157319983750453491169920785683583566677000010000013261053915171079059815731998375045349116992078568358356667700001000001326105391517107905981573199837504534911699207856835835666770000100000132610539151710790598157319983750453491169920785683583566677000010000013261053915171079059815731998375045349116992078568358356667700001000001326105391517107905981573199837504534911699207856835835666770000100000132610539151710790598157319983750453491169920785683583566677
opaque symGp11 : symmTest Gp11=true := by decide +kernel
opaque certGp11 : Approx Gp11 (U (2048*tG)) 15728645242876242871 := by
  have he := symm_sqr (k:=15728645242876242871) (m:=5*D) certGp10 symGp10 symGp11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show 2*(1024*tG)=(2048*tG) by unfold tG; ring] at he
opaque symGp12 : symmTest Gp12=true := by decide +kernel
opaque certGp12 : Approx Gp12 (U (T-P)) 220201033400268400195 := by
  have he := symm_sqr (k:=220201033400268400195) (m:=7*D) certGp11 symGp11 symGp12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show 2*(2048*tG)=(T-P) by unfold tG; ring] at he

end
end Metronome.Certified.HalfStep.Concrete.Rows
end

/- ShootingIVT -/
section
namespace Metronome.Certified.HalfStep.Concrete
open Set Filter Metric
open scoped Topology
noncomputable section

/-- The continuous signed-pair shooting matrix; both flights have the same
homogeneous generator, while their torques affect the affine offset. -/
def shootMatrix (s : ℝ) : E →L[ℝ] E := signedShift 4-U (s-P)*U P

def defect (s : ℝ) (x : E) := signedShift 4 x-V x s

opaque defect_delta (s : ℝ) (x y : E) :
    defect s x-defect s y=shootMatrix s (x-y) := by
  have he : V x s-V y s=U (s-P) (Y x-Y y) :=
    affineFlight_delta μ c d K τ waitModes _ _ _
  have hp : Y x-Y y=U P (x-y) := affineFlight_delta μ c d K τ pushModes _ _ _
  rw [defect,defect,sub_sub_sub_comm,← map_sub,he,hp]
  rfl

opaque continuous_defect (x : E) : Continuous (fun s => defect s x) := by
  have h : Continuous (φ waitModes (Y x)) :=
    continuous_iff_continuousAt.mpr (fun t =>
      (coupledAffineFlight_derivative μ c d K τ waitModes (Y x) t).continuousAt)
  exact continuous_const.sub (h.comp (continuous_id.sub continuous_const))

def Preconditioned (A : E →L[ℝ] E) (s : ℝ) :=
  ‖1-A*shootMatrix s‖≤(1:ℝ)/2

variable {A : E →L[ℝ] E} {s : ℝ}

opaque Preconditioned.bound (h : Preconditioned A s) (z : E) :
    ‖z‖ ≤ 2*‖A (shootMatrix s z)‖ := by
  have he := (1-A*shootMatrix s).le_opNorm z
  have hb : ‖z-A (shootMatrix s z)‖≤(1:ℝ)/2*‖z‖ :=
    he.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  linarith [norm_sub_norm_le z (A (shootMatrix s z))]

opaque Preconditioned.root (h : Preconditioned A s) : ∃ z : E, defect s z=0 := by
  let M := shootMatrix s
  have hi : Function.Injective M := by
    intro x y he
    have hb := h.bound (x-y)
    change ‖x-y‖≤2*‖A (M (x-y))‖ at hb
    rw [map_sub,he,sub_self,map_zero,norm_zero,mul_zero] at hb
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hb)
  have hs : Function.Surjective M := LinearMap.injective_iff_surjective.mp
    (show Function.Injective M.toLinearMap from hi)
  obtain ⟨z,hz⟩ := hs (-defect s 0)
  have hd := defect_delta s z 0
  rw [sub_zero,show shootMatrix s z= -defect s 0 from hz] at hd
  exact ⟨z,by calc
    defect s z = (defect s z-defect s 0)+defect s 0 := (sub_add_cancel _ _).symm
    _ = 0 := by rw [hd,neg_add_cancel]⟩

opaque Preconditioned.close (h : Preconditioned A s) {z : E} (hz : defect s z=0) (w : E) :
    ‖z-w‖≤2*‖A (defect s w)‖ := by
  have hb := h.bound (z-w)
  rwa [← defect_delta,hz,zero_sub,map_neg,norm_neg] at hb

/-- A single rational preconditioner certifies the *continuity* of the
exact affine shooting solution without interval pivoting. -/
opaque root_path {I : Set ℝ} (h : ∀ t∈I, Preconditioned A t) :
    ∃ f : ℝ → E, ContinuousOn f I ∧ ∀ t∈I, defect t (f t)=0 := by
  have hw : ∀ t : ℝ, ∃ z : E, t∈I → defect t z=0 := by
    intro t
    by_cases ht : t∈I
    · obtain ⟨z,hz⟩ := (h t ht).root
      exact ⟨z,fun _ => hz⟩
    · exact ⟨0,fun h => (ht h).elim⟩
  choose f hf using hw
  refine ⟨f,?_,hf⟩
  intro t ht
  refine Metric.continuousWithinAt_iff.mpr fun ε he => ?_
  have hc : Continuous (fun u => 2*‖A (defect u (f t))‖) :=
    continuous_const.mul (A.continuous.comp (continuous_defect (f t))).norm
  obtain ⟨δ,hd,hδ⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x:=t)) ε he
  refine ⟨δ,hd,fun u hu hdu => ?_⟩
  have hv := hδ hdu
  rw [dist_eq_norm]
  apply lt_of_le_of_lt ((h u hu).close (hf u hu) (f t))
  simpa only [hf t ht,map_zero,norm_zero,mul_zero,dist_zero_right,Real.norm_eq_abs,
    abs_of_nonneg (show 0≤2*‖A (defect u (f t))‖ by positivity)] using hv

opaque angle0_bound (x y : E) :
    |x.2.1 0-y.2.1 0|≤‖x-y‖ := by
  have h : ‖(x-y).2.1 0‖≤‖(x-y).2.1‖ := norm_le_pi_norm _ _
  rw [Prod.norm_def,Prod.norm_def (x-y).2]
  exact h.trans ((le_max_left _ _).trans (le_max_right _ _))

opaque shooting_ivt {l u : ℝ} (hlu : l≤u)
    (h : ∀ t∈Icc l u, Preconditioned A t) (x y : E)
    (hl : x.2.1 0 + 2*‖A (defect l x)‖ < 0)
    (hu : 0 < y.2.1 0 - 2*‖A (defect u y)‖) :
    ∃ s ∈ Icc l u, ∃ z : E, defect s z=0 ∧ z.2.1 0=0 ∧
      ∀ w : E, ‖z-w‖≤2*‖A (defect s w)‖ := by
  obtain ⟨f,hf,hz⟩ := root_path h
  have hb t ht (w : E) := (h t ht).close (hz t ht) w
  have hc : ContinuousOn (fun t => angle 0 (f t)) (Icc l u) :=
    (angle 0).continuous.comp_continuousOn hf
  have h0 : (0:ℝ) ∈ Icc (angle 0 (f l)) (angle 0 (f u)) := by
    rw [angle_apply,angle_apply]
    have h₁ := (abs_le.mp ((angle0_bound (f l) x).trans (hb l (left_mem_Icc.mpr hlu) x))).2
    have h₂ := (abs_le.mp ((angle0_bound (f u) y).trans (hb u (right_mem_Icc.mpr hlu) y))).1
    exact ⟨by linarith,by linarith⟩
  obtain ⟨s,hs,h0⟩ := intermediate_value_Icc hlu hc h0
  exact ⟨s,hs,f s,hz _ hs,h0,hb _ hs⟩

end
end Metronome.Certified.HalfStep.Concrete
end

/- Interval16 -/
section
namespace Metronome.Certified.HalfStep.Concrete.Rows
open Set
noncomputable section

/-- Uniform interpolation over the final shooting bracket and endpoint refinements. -/
structure Exps : Prop where
  push : ‖U P-rep Fp12‖≤(1:ℝ)/10^38
  wait : ‖U (T-P)-rep Gp12‖≤(1:ℝ)/10^38

opaque tangent (w : ℝ) (hw : ‖w‖≤ε) :
    ‖U w-(1+w • L)‖≤(1:ℝ)/10^51 := by
  have h : ‖w • L‖≤(1:ℝ)/10^26 := by
    rw [norm_smul]
    exact (mul_le_mul hw L_norm (norm_nonneg _) (by norm_num [ε])).trans (by norm_num [ε])
  have he := exp_trunc_le _ _ 2 h (by norm_num) (by decide)
  have he' : ‖U w-(1+w • L)‖≤2*((1:ℝ)/10^26)^2/(Nat.factorial 2:ℝ) := by
    simpa [U,trunc] using he
  exact he'.trans (by norm_num [Nat.factorial])

opaque Exps.expand (h : Exps) {s : ℝ} (hs : s∈Icc lo hi) :
    ‖U (s-P)-((s-T) • (L*rep Gp12)+rep Gp12)‖≤(1:ℝ)/10^36 := by
  have hw := perturb hs
  have hL : ‖1+(s-T) • L‖≤(2:ℝ) := by
    rw [show (2:ℝ)=1+1 by norm_num]
    apply (norm_add_le _ _).trans
    refine add_le_add (le_of_eq norm_one) ?_
    rw [norm_smul]
    exact (mul_le_mul hw L_norm (norm_nonneg _) (by norm_num [ε])).trans (by norm_num [ε])
  have hm := mul_bound (tangent (s-T) hw) h.wait hL nG
  have he : (1+(s-T) • L)*rep Gp12=(s-T) • (L*rep Gp12)+rep Gp12 := by
    rw [add_mul,one_mul,smul_mul_assoc,add_comm]
  rw [← U_add,sub_add_sub_cancel,he] at hm
  exact hm.trans (by norm_num)

opaque Exps.wait_all (h : Exps) {s : ℝ} (hs : s∈Icc lo hi) :
    ‖U (s-P)-rep Gp12‖≤(1:ℝ)/10^24 := by
  apply le_trans (norm_sub_le_norm_sub_add_norm_sub _ ((s-T) • (L*rep Gp12)+rep Gp12) _)
  rw [add_sub_cancel_right,norm_smul]
  have hg := (norm_mul_le _ _).trans (mul_le_mul L_norm nG (norm_nonneg _) (by norm_num))
  exact (add_le_add (h.expand hs) (mul_le_mul (perturb hs) hg (norm_nonneg _)
    (by norm_num [ε]))).trans (by norm_num [ε])

opaque Exps.wait_norm (h : Exps) {s : ℝ} (hs : s∈Icc lo hi) :
    ‖U (s-P)‖≤9 :=
  (norm_le_norm_add_norm_sub' _ _).trans ((add_le_add nG (h.wait_all hs)).trans (by norm_num))

opaque Exps.push_norm (h : Exps) : ‖U P‖≤9 :=
  (norm_le_norm_add_norm_sub' _ _).trans ((add_le_add nF h.push).trans (by norm_num))

opaque Exps.wait_lo (h : Exps) : ‖U (lo-P)-rep Glo‖≤(1:ℝ)/10^35 := by
  have he := h.expand (left_mem_Icc.mpr ordered)
  rw [show lo-T= -ε by unfold lo; ring] at he
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add he sLo).trans (by norm_num))

opaque Exps.wait_hi (h : Exps) : ‖U (hi-P)-rep Ghi‖≤(1:ℝ)/10^35 := by
  have he := h.expand (right_mem_Icc.mpr ordered)
  rw [show hi-T=ε by unfold hi; ring] at he
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add he sHi).trans (by norm_num))

opaque Exps.cond (h : Exps) {s : ℝ} (hs : s∈Icc lo hi) :
    Preconditioned (rep inverse) s := by
  have hm := mul_bound (h.wait_all hs) h.push nG nF
  have ha : ‖shootMatrix s-rep system‖≤(1:ℝ)/10^22 := by
    rw [shootMatrix]
    apply le_trans (norm_sub_le_norm_sub_add_norm_sub _ (signedShift 4-rep Gp12*rep Fp12) _)
    rw [sub_sub_sub_cancel_left,norm_sub_rev]
    exact (add_le_add hm mSys).trans (by norm_num)
  unfold Preconditioned
  apply le_trans (norm_sub_le_norm_sub_add_norm_sub _ (rep inverse*rep system) _)
  rw [←mul_sub]
  rw [norm_sub_rev] at ha
  exact (add_le_add mInv ((norm_mul_le _ _).trans
    (mul_le_mul nInv ha (norm_nonneg _) (by norm_num)))).trans (by norm_num)

end
end Metronome.Certified.HalfStep.Concrete.Rows
end

/- Root16 -/
section
namespace Metronome.Certified.HalfStep.Concrete.Rows
open Set
noncomputable section

opaque col_action {L R : Op} {a : E} {m n : ℝ}
    (h : ‖L-R‖≤m) (ha : ‖a‖≤n) : ‖L a-R a‖≤m*n := by
  exact ((L-R).le_opNorm a).trans (mul_le_mul h ha (norm_nonneg _) ((norm_nonneg _).trans h))

opaque op_action {L : Op} {a b : E} {m n : ℝ}
    (h : ‖L‖≤m) (ha : ‖a-b‖≤n) : ‖L a-L b‖≤m*n := by
  rw [← map_sub]
  exact (L.le_opNorm _).trans (mul_le_mul h ha (norm_nonneg _) ((norm_nonneg _).trans h))

opaque shot_values {g : Pack} {x u y v : ℕ} (h : Exps)
    (hc : ShotTest g x u y v=true) :
    ‖Y (val x)-val y‖≤(1:ℝ)/10^36 ∧
    ‖val y‖≤1 ∧
    ‖rep g (val y)-val v‖≤(1:ℝ)/10^54 ∧
    ‖signedShift 4 (val x)-val v‖≤(1:ℝ)/10^54 := by
  simp only [ShotTest,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨ha,hu⟩,hy⟩,hf⟩,hg⟩,hr⟩ := hc
  refine ⟨?_,(vecTest_ok hy).trans (by norm_num [D]),?_,?_⟩
  · have he : val x-e0=val u := by rw [← vaddTest_ok ha,val_one,add_sub_cancel_right]
    rw [Y,push_eq,he]
    apply le_trans (norm_sub_le_norm_sub_add_norm_sub _ (rep Fp12 (val u)+e0) _)
    have hv : ‖val u‖≤2 := (vecTest_ok hu).trans (by norm_num [D])
    rw [add_sub_add_right_eq_sub]
    have hf' := colTest_ok hf
    rw [val_one] at hf'
    exact (add_le_add (col_action h.push hv) hf').trans (by norm_num)
  · simpa only [val_zero,add_zero] using colTest_ok hg
  · simpa only [forward_eq,val_zero,add_zero] using colTest_ok hr

opaque shot_error {g : Pack} {x u y v : ℕ} (h : Exps)
    (hc : ShotTest g x u y v=true)
    {s : ℝ} (hs : s∈Icc lo hi) {η : ℝ} (hη : ‖U (s-P)-rep g‖≤η) :
    ‖rep inverse (defect s (val x))‖≤10*(η+1/10^34) := by
  obtain ⟨hy,hn,hg,hr⟩ := shot_values h hc
  have hw := h.wait_norm hs
  have ha := op_action hw hy
  have hb := col_action hη hn
  apply le_trans ((rep inverse).le_opNorm _)
  refine mul_le_mul nInv ?_ (norm_nonneg _) (by norm_num)
  rw [defect,V,wait_eq]
  apply le_trans (norm_sub_le_norm_sub_add_norm_sub _ (val v) _)
  apply le_trans (add_le_add hr (norm_sub_le_norm_sub_add_norm_sub _ (rep g (val y)) _))
  rw [norm_sub_rev (val v) (rep g (val y)),
    norm_sub_rev (rep g (val y)) (U (s-P) (Y (val x)))]
  apply le_trans (add_le_add le_rfl (add_le_add hg
    (norm_sub_le_norm_sub_add_norm_sub _ (U (s-P) (val y)) _)))
  linarith only [ha,hb]

opaque lo_negative : (val Xlo).2.1 0≤ -(1:ℝ)/10^29 := by
  have hn : entry (col Xlo) 0 0≤ -(10:ℤ)^31 := by decide +kernel
  have hm : (entry (col Xlo) 0 0:ℝ)≤ -(10:ℝ)^31 := by exact_mod_cast hn
  change coord (val Xlo) 0≤_
  rw [val_coord,mat]
  exact (div_le_div_of_nonneg_right hm Dpos.le).trans (by norm_num [D])

opaque hi_positive : (1:ℝ)/10^29≤(val Xhi).2.1 0 := by
  have hn : (10:ℤ)^31≤entry (col Xhi) 0 0 := by decide +kernel
  have hm : (10:ℝ)^31≤(entry (col Xhi) 0 0:ℝ) := by exact_mod_cast hn
  change _ ≤ coord (val Xhi) 0
  rw [val_coord,mat]
  exact le_trans (by norm_num [D]) (div_le_div_of_nonneg_right hm Dpos.le)

/-- Exact endpoint equalities and quantitative enclosures at the same root. -/
opaque Exps.root (h : Exps) :
    ∃ (X : E) (s : ℝ), s∈Icc lo hi ∧ X.2.1 0=0 ∧ V X s=signedShift 4 X ∧
      ‖X-val X0‖≤(1:ℝ)/10^21 ∧ ‖Y X-val Y0‖≤(1:ℝ)/10^20 ∧
      ‖V X s-val V0‖≤(1:ℝ)/10^20 := by
  have hl := shot_error h shotLo (left_mem_Icc.mpr ordered) h.wait_lo
  have hu := shot_error h shotHi (right_mem_Icc.mpr ordered) h.wait_hi
  obtain ⟨s,hs,X,hX,h0,hb⟩ := shooting_ivt ordered (fun _ t => h.cond t) (val Xlo) (val Xhi)
    (by linarith only [hl,lo_negative]) (by linarith only [hu,hi_positive])
  have hcl : V X s=signedShift 4 X := (sub_eq_zero.mp hX).symm
  have he : ‖X-val X0‖≤(1:ℝ)/10^21 := by
    linarith only [hb (val X0),shot_error h shot0 hs (h.wait_all hs)]
  obtain ⟨hy,_,_,hv⟩ := shot_values h shot0
  refine ⟨X,s,hs,h0,hcl,he,?_,?_⟩
  · have hd : Y X-Y (val X0) = U P (X-val X0) :=
      affineFlight_delta μ c d K τ pushModes _ _ _
    apply le_trans (norm_sub_le_norm_sub_add_norm_sub _ (Y (val X0)) _)
    rw [hd,map_sub]
    exact (add_le_add (op_action h.push_norm he) hy).trans (by norm_num)
  · rw [hcl]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add (op_action nR he) hv).trans (by norm_num))

end
end Metronome.Certified.HalfStep.Concrete.Rows
end

/- SeedValues -/
section
namespace Metronome.Certified.HalfStep.Concrete
noncomputable section

/-- Rounded nominal vectors. No root equations are asserted for these
vectors; the actual vectors satisfying them are enclosed nearby. -/
def Xseed : E :=
  ((33666236297/10^12,-599815482764/10^12),
   (![0,191350953539/10^12,185820783671/10^12,61573937108/10^12,
      -114843188844/10^12,-213662567094/10^12,-130993491473/10^12],
    ![137414763318/10^12,120718408810/10^12,-72869589531/10^12,
      -121567387352/10^12,-204051698305/10^12,30540007112/10^12,155337359251/10^12]))

def Yseed : E :=
  ((-86301625454/10^12,-418561056904/10^12),
   (![44872851614/10^12,210271806384/10^12,168605537934/10^12,37622428646/10^12,
      -150856630785/10^12,-203864178635/10^12,-99415438520/10^12],
    ![300883243037/10^12,63346683492/10^12,-103751626974/10^12,
      -122785741444/10^12,-161396951591/10^12,60849117336/10^12,153760528297/10^12]))

structure Margin (Z : E) : Prop where
  v0 : 2/25 ≤ Z.2.2 0
  v3 : Z.2.2 3 ≤ -(2/25)
  a1 : 3/50 ≤ Z.2.1 1
  a2 : 3/50 ≤ Z.2.1 2
  a4 : Z.2.1 4 ≤ -(3/50)
  a5 : Z.2.1 5 ≤ -(3/50)
  a6 : Z.2.1 6 ≤ -(3/50)

opaque coordBounds {X : E} {r : ℝ} (h : ‖X‖≤r) :
    (|X.1.1|≤r ∧ |X.1.2|≤r) ∧ (∀ i, |X.2.1 i|≤r) ∧ ∀ i, |X.2.2 i|≤r := by
  rw [Prod.norm_def,Prod.norm_def X.1,Prod.norm_def X.2,max_le_iff,max_le_iff,max_le_iff] at h
  exact ⟨h.1,fun i => (norm_le_pi_norm _ i).trans h.2.1,fun i => (norm_le_pi_norm _ i).trans h.2.2⟩

opaque angleDiff {X Z : E} {r : ℝ} (h : ‖X-Z‖ ≤ r) (i : Fin 7) :
    -r ≤ X.2.1 i-Z.2.1 i ∧ X.2.1 i-Z.2.1 i ≤ r :=
  abs_le.mp ((coordBounds h).2.1 i)
opaque speedDiff {X Z : E} {r : ℝ} (h : ‖X-Z‖ ≤ r) (i : Fin 7) :
    -r ≤ X.2.2 i-Z.2.2 i ∧ X.2.2 i-Z.2.2 i ≤ r :=
  abs_le.mp ((coordBounds h).2.2 i)

opaque marginX {X : E} (h : ‖X-Xseed‖≤10^(-8:ℤ)) : Margin X := by
  constructor
  · have hh := speedDiff h 0; change -((10:ℝ)^(-8:ℤ)) ≤ X.2.2 0 - (137414763318:ℝ)/10^12 ∧ X.2.2 0 - (137414763318:ℝ)/10^12 ≤ (10:ℝ)^(-8:ℤ) at hh; linarith only [hh]
  · have hh := speedDiff h 3; change -((10:ℝ)^(-8:ℤ)) ≤ X.2.2 3 - (-121567387352:ℝ)/10^12 ∧ X.2.2 3 - (-121567387352:ℝ)/10^12 ≤ (10:ℝ)^(-8:ℤ) at hh; linarith only [hh]
  · have hh := angleDiff h 1; change -((10:ℝ)^(-8:ℤ)) ≤ X.2.1 1 - (191350953539:ℝ)/10^12 ∧ X.2.1 1 - (191350953539:ℝ)/10^12 ≤ (10:ℝ)^(-8:ℤ) at hh; linarith only [hh]
  · have hh := angleDiff h 2; change -((10:ℝ)^(-8:ℤ)) ≤ X.2.1 2 - (185820783671:ℝ)/10^12 ∧ X.2.1 2 - (185820783671:ℝ)/10^12 ≤ (10:ℝ)^(-8:ℤ) at hh; linarith only [hh]
  · have hh := angleDiff h 4; change -((10:ℝ)^(-8:ℤ)) ≤ X.2.1 4 - (-114843188844:ℝ)/10^12 ∧ X.2.1 4 - (-114843188844:ℝ)/10^12 ≤ (10:ℝ)^(-8:ℤ) at hh; linarith only [hh]
  · have hh := angleDiff h 5; change -((10:ℝ)^(-8:ℤ)) ≤ X.2.1 5 - (-213662567094:ℝ)/10^12 ∧ X.2.1 5 - (-213662567094:ℝ)/10^12 ≤ (10:ℝ)^(-8:ℤ) at hh; linarith only [hh]
  · have hh := angleDiff h 6; change -((10:ℝ)^(-8:ℤ)) ≤ X.2.1 6 - (-130993491473:ℝ)/10^12 ∧ X.2.1 6 - (-130993491473:ℝ)/10^12 ≤ (10:ℝ)^(-8:ℤ) at hh; linarith only [hh]

opaque marginY {X : E} (h : ‖Y X-Yseed‖≤10^(-8:ℤ)) : 0<b X ∧ Margin (Y X) := by
  constructor
  · have hh := angleDiff h 0; change -((10:ℝ)^(-8:ℤ)) ≤ (Y X).2.1 0 - (44872851614:ℝ)/10^12 ∧ (Y X).2.1 0 - (44872851614:ℝ)/10^12 ≤ (10:ℝ)^(-8:ℤ) at hh; unfold b; linarith only [hh]
  constructor
  · have hh := speedDiff h 0; change -((10:ℝ)^(-8:ℤ)) ≤ (Y X).2.2 0 - (300883243037:ℝ)/10^12 ∧ (Y X).2.2 0 - (300883243037:ℝ)/10^12 ≤ (10:ℝ)^(-8:ℤ) at hh; linarith only [hh]
  · have hh := speedDiff h 3; change -((10:ℝ)^(-8:ℤ)) ≤ (Y X).2.2 3 - (-122785741444:ℝ)/10^12 ∧ (Y X).2.2 3 - (-122785741444:ℝ)/10^12 ≤ (10:ℝ)^(-8:ℤ) at hh; linarith only [hh]
  · have hh := angleDiff h 1; change -((10:ℝ)^(-8:ℤ)) ≤ (Y X).2.1 1 - (210271806384:ℝ)/10^12 ∧ (Y X).2.1 1 - (210271806384:ℝ)/10^12 ≤ (10:ℝ)^(-8:ℤ) at hh; linarith only [hh]
  · have hh := angleDiff h 2; change -((10:ℝ)^(-8:ℤ)) ≤ (Y X).2.1 2 - (168605537934:ℝ)/10^12 ∧ (Y X).2.1 2 - (168605537934:ℝ)/10^12 ≤ (10:ℝ)^(-8:ℤ) at hh; linarith only [hh]
  · have hh := angleDiff h 4; change -((10:ℝ)^(-8:ℤ)) ≤ (Y X).2.1 4 - (-150856630785:ℝ)/10^12 ∧ (Y X).2.1 4 - (-150856630785:ℝ)/10^12 ≤ (10:ℝ)^(-8:ℤ) at hh; linarith only [hh]
  · have hh := angleDiff h 5; change -((10:ℝ)^(-8:ℤ)) ≤ (Y X).2.1 5 - (-203864178635:ℝ)/10^12 ∧ (Y X).2.1 5 - (-203864178635:ℝ)/10^12 ≤ (10:ℝ)^(-8:ℤ) at hh; linarith only [hh]
  · have hh := angleDiff h 6; change -((10:ℝ)^(-8:ℤ)) ≤ (Y X).2.1 6 - (-99415438520:ℝ)/10^12 ∧ (Y X).2.1 6 - (-99415438520:ℝ)/10^12 ≤ (10:ℝ)^(-8:ℤ) at hh; linarith only [hh]

opaque marginV {X : E} (h : ‖X-Xseed‖≤10^(-8:ℤ)) : Margin (signedShift 4 X) := by
  constructor
  · change 2/25 ≤ -X.2.2 4
    have hh := speedDiff h 4; change -((10:ℝ)^(-8:ℤ)) ≤ X.2.2 4 - (-204051698305:ℝ)/10^12 ∧ X.2.2 4 - (-204051698305:ℝ)/10^12 ≤ (10:ℝ)^(-8:ℤ) at hh; linarith only [hh]
  · change -X.2.2 0 ≤ -(2/25)
    have hh := speedDiff h 0; change -((10:ℝ)^(-8:ℤ)) ≤ X.2.2 0 - (137414763318:ℝ)/10^12 ∧ X.2.2 0 - (137414763318:ℝ)/10^12 ≤ (10:ℝ)^(-8:ℤ) at hh; linarith only [hh]
  · change 3/50 ≤ -X.2.1 5
    have hh := angleDiff h 5; change -((10:ℝ)^(-8:ℤ)) ≤ X.2.1 5 - (-213662567094:ℝ)/10^12 ∧ X.2.1 5 - (-213662567094:ℝ)/10^12 ≤ (10:ℝ)^(-8:ℤ) at hh; linarith only [hh]
  · change 3/50 ≤ -X.2.1 6
    have hh := angleDiff h 6; change -((10:ℝ)^(-8:ℤ)) ≤ X.2.1 6 - (-130993491473:ℝ)/10^12 ∧ X.2.1 6 - (-130993491473:ℝ)/10^12 ≤ (10:ℝ)^(-8:ℤ) at hh; linarith only [hh]
  · change -X.2.1 1 ≤ -(3/50)
    have hh := angleDiff h 1; change -((10:ℝ)^(-8:ℤ)) ≤ X.2.1 1 - (191350953539:ℝ)/10^12 ∧ X.2.1 1 - (191350953539:ℝ)/10^12 ≤ (10:ℝ)^(-8:ℤ) at hh; linarith only [hh]
  · change -X.2.1 2 ≤ -(3/50)
    have hh := angleDiff h 2; change -((10:ℝ)^(-8:ℤ)) ≤ X.2.1 2 - (185820783671:ℝ)/10^12 ∧ X.2.1 2 - (185820783671:ℝ)/10^12 ≤ (10:ℝ)^(-8:ℤ) at hh; linarith only [hh]
  · change -X.2.1 3 ≤ -(3/50)
    have hh := angleDiff h 3; change -((10:ℝ)^(-8:ℤ)) ≤ X.2.1 3 - (61573937108:ℝ)/10^12 ∧ X.2.1 3 - (61573937108:ℝ)/10^12 ≤ (10:ℝ)^(-8:ℤ) at hh; linarith only [hh]

end
end Metronome.Certified.HalfStep.Concrete
end

/- Seeds16 -/
section
namespace Metronome.Certified.HalfStep.Concrete.Rows
noncomputable section

def seedTest (a : ℕ) (z : Idx → ℤ) : Bool :=
  (List.finRange 16).all fun i =>
    decide ((entry (col a) i 0 - z i * 10^48).natAbs ≤ 10^48)
opaque seedTest_ok {a : ℕ} {z : Idx → ℤ} {x : E}
    (hc : ∀ i, coord x i=(z i:ℝ)/10^12)
    (h : seedTest a z=true) : ‖val a-x‖≤(1:ℝ)/10^12 := by
  apply norm_le_coord
  intro i
  have hn : (entry (col a) i 0 - z i * 10^48).natAbs ≤ 10^48 :=
    of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))
  have hu : |(entry (col a) i 0:ℝ) - z i*10^48| ≤ (10:ℝ)^48 := by
    rw [←show ((entry (col a) i 0 - z i*10^48:ℤ):ℝ) =
      (entry (col a) i 0:ℝ) - z i*10^48 by push_cast <;> norm_num,
      ←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast]
    exact_mod_cast hn
  rw [coord_sub,val_coord,mat,hc,show (entry (col a) i 0:ℝ)/D - z i/10^12 =
    ((entry (col a) i 0:ℝ)-z i*10^48)/10^60 by norm_num [D]; ring,abs_div,
    abs_of_pos (by norm_num : (0:ℝ)<10^60)]
  exact (div_le_div_of_nonneg_right hu (by norm_num)).trans (by norm_num)

def X12 : Idx → ℤ := ![0,191350953539,185820783671,61573937108,-114843188844,-213662567094,-130993491473,137414763318,120718408810,-72869589531,-121567387352,-204051698305,30540007112,155337359251,33666236297,-599815482764]
opaque closeX : ‖val X0-Xseed‖≤(1:ℝ)/10^12 :=
  seedTest_ok (z:=X12) (by
    intro i
    fin_cases i
    · change (0:ℝ) = ((0:ℤ):ℝ)/10^12
      norm_num
    · change (191350953539:ℝ)/10^12 = ((191350953539:ℤ):ℝ)/10^12
      norm_num
    · change (185820783671:ℝ)/10^12 = ((185820783671:ℤ):ℝ)/10^12
      norm_num
    · change (61573937108:ℝ)/10^12 = ((61573937108:ℤ):ℝ)/10^12
      norm_num
    · change (-114843188844:ℝ)/10^12 = ((-114843188844:ℤ):ℝ)/10^12
      norm_num
    · change (-213662567094:ℝ)/10^12 = ((-213662567094:ℤ):ℝ)/10^12
      norm_num
    · change (-130993491473:ℝ)/10^12 = ((-130993491473:ℤ):ℝ)/10^12
      norm_num
    · change (137414763318:ℝ)/10^12 = ((137414763318:ℤ):ℝ)/10^12
      norm_num
    · change (120718408810:ℝ)/10^12 = ((120718408810:ℤ):ℝ)/10^12
      norm_num
    · change (-72869589531:ℝ)/10^12 = ((-72869589531:ℤ):ℝ)/10^12
      norm_num
    · change (-121567387352:ℝ)/10^12 = ((-121567387352:ℤ):ℝ)/10^12
      norm_num
    · change (-204051698305:ℝ)/10^12 = ((-204051698305:ℤ):ℝ)/10^12
      norm_num
    · change (30540007112:ℝ)/10^12 = ((30540007112:ℤ):ℝ)/10^12
      norm_num
    · change (155337359251:ℝ)/10^12 = ((155337359251:ℤ):ℝ)/10^12
      norm_num
    · change (33666236297:ℝ)/10^12 = ((33666236297:ℤ):ℝ)/10^12
      norm_num
    · change (-599815482764:ℝ)/10^12 = ((-599815482764:ℤ):ℝ)/10^12
      norm_num
    ) (by decide +kernel)

def Y12 : Idx → ℤ := ![44872851614,210271806384,168605537934,37622428646,-150856630785,-203864178635,-99415438520,300883243037,63346683492,-103751626974,-122785741444,-161396951591,60849117336,153760528297,-86301625454,-418561056904]
opaque closeY : ‖val Y0-Yseed‖≤(1:ℝ)/10^12 :=
  seedTest_ok (z:=Y12) (by
    intro i
    fin_cases i
    · change (44872851614:ℝ)/10^12 = ((44872851614:ℤ):ℝ)/10^12
      norm_num
    · change (210271806384:ℝ)/10^12 = ((210271806384:ℤ):ℝ)/10^12
      norm_num
    · change (168605537934:ℝ)/10^12 = ((168605537934:ℤ):ℝ)/10^12
      norm_num
    · change (37622428646:ℝ)/10^12 = ((37622428646:ℤ):ℝ)/10^12
      norm_num
    · change (-150856630785:ℝ)/10^12 = ((-150856630785:ℤ):ℝ)/10^12
      norm_num
    · change (-203864178635:ℝ)/10^12 = ((-203864178635:ℤ):ℝ)/10^12
      norm_num
    · change (-99415438520:ℝ)/10^12 = ((-99415438520:ℤ):ℝ)/10^12
      norm_num
    · change (300883243037:ℝ)/10^12 = ((300883243037:ℤ):ℝ)/10^12
      norm_num
    · change (63346683492:ℝ)/10^12 = ((63346683492:ℤ):ℝ)/10^12
      norm_num
    · change (-103751626974:ℝ)/10^12 = ((-103751626974:ℤ):ℝ)/10^12
      norm_num
    · change (-122785741444:ℝ)/10^12 = ((-122785741444:ℤ):ℝ)/10^12
      norm_num
    · change (-161396951591:ℝ)/10^12 = ((-161396951591:ℤ):ℝ)/10^12
      norm_num
    · change (60849117336:ℝ)/10^12 = ((60849117336:ℤ):ℝ)/10^12
      norm_num
    · change (153760528297:ℝ)/10^12 = ((153760528297:ℤ):ℝ)/10^12
      norm_num
    · change (-86301625454:ℝ)/10^12 = ((-86301625454:ℤ):ℝ)/10^12
      norm_num
    · change (-418561056904:ℝ)/10^12 = ((-418561056904:ℤ):ℝ)/10^12
      norm_num
    ) (by decide +kernel)


end
end Metronome.Certified.HalfStep.Concrete.Rows
end

/- PowerData -/
section
namespace Metronome.Certified.HalfStep.Concrete.Rows
open ReturnPower
noncomputable section
def b1 : Pack := ![100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000,
99999998375235216590781818311600360465668274473250723790296293129000009999999466577099127132501432217899338373931172325484866906467642000001000000001121219345665369620404947571199672816641477145216057704790000100000000112121934566536962040494757119967281664147714521605770479000009999959869940490481051166015386835320853902094181606660284290970600001000003527518478694505843806526221733214826285337326007852392842600000100000000112121934566536962040494757119967281664147714521605770479000010000000011212193456653696204049475711996728166414771452160577047900001000000003669981664343938069259118548665379249181040049819304562700000100000000123772590760359836126844267815202211744849212325654120213000010000000012377259076035983612684426781520221174484921232565412021300000999991031547209044994225425525063968105659891064571397203164207760000100000788108076872950352734194010683443252560370347471758866984250000010000000012377259076035983612684426781520221174484921232565412021300001000000001237725907603598361268442678152022117448492123256541202130000100000001459116475394975089500760865736890194132434927754183027702,
99999979536694022449722936482142050642248909178391848870914787712000009999993281737672150958177083671162366592614000941004373005552621100001000000014121339145569392708879148970082064630937674036927583508360000099999599999416884800913969001288493096778202371435755773995490063000010000000141213391455693927088791489700820646309376740369275835083600000999997885472334048105665288022320432574618142392388313638786921430000100000001412133914556939270887914897008206463093767403692758350836000010000000141213391455693927088791489700820646309376740369275835083600001000000046222049182951991327872184501021021959680721250351609877820000100000001558869580524036907218831894113731118193489179232255982501000009999910458981789426309961364449402310909489555509710662691828306500001000000015588695805240369072188318941137311181934891792322559825010000099999525905708015730017590091716358121347953010037363505899541575000010000000155886958052403690721883189411373111819348917923225598250100001000000015588695805240369072188318941137311181934891792322559825010000100000018377027368996015338534943665934576926624702521538077975103,
99999974797787281387759312610936865670884648076044427739291128754000009999991725917773421291041650776000633842090744475088080926190734100000999996003264398465021011260488939076607588352978692559917887153650000100000001739156876258126427935520311572187096020200903910551576138000010000000173915687625812642793552031157218709602020090391055157613800000999996466194151480394116874490358340402179619334982100529339477920000100000001739156876258126427935520311572187096020200903910551576138000010000000173915687625812642793552031157218709602020090391055157613800001000000056926183729886571424884072273233362921794606543072013856420000099999104950822004336331977495151260609311837255164264048810260112000010000000191987369059726927106948913161394805989355633665414795954900001000000019198736905972692710694891316139480598935563366541479595490000099999208393897906880212100833570366833496281316621213603499635327000010000000191987369059726927106948913161394805989355633665414795954900001000000019198736905972692710694891316139480598935563366541479595490000100000022632792247611238172489987943410567096167843724454020387697,
99999968581052887529639688283934144168896000120971061072442154821000009999990863139240721199253042865141088467878668359036108390627631200001000000019673087152504370858543640523633250459707471923073986367310000100000001967308715250437085854364052363325045970747192307398636731000010000000196730871525043708585436405236332504597074719230739863673100000999994058963724272257912957737205871028171147544264929060114130430000100000001967308715250437085854364052363325045970747192307398636731000010000000196730871525043708585436405236332504597074719230739863673100000999997641732937082081394727009138939589121844675393126594600555430000100000002048444801873790226846483068498713924954172380530587607203000010000000204844480187379022684648306849871392495417238053058760720300001000000020484448018737902268464830684987139249541723805305876072030000099998670109620301757309694349031264957768694281796967421987708033000010000000204844480187379022684648306849871392495417238053058760720300001000000020484448018737902268464830684987139249541723805305876072030000099999962308141189544834234143064309594593891690054654282673754363,
99999989599745259704646827122675640004110528278972781939961842877000009999996585515571217381946245710792894666314342210824990817601379200001000000007177018442139724850785205780664527306836763816158707127250000100000000717701844213972485078520578066452730683676381615870712725000010000000071770184421397248507852057806645273068367638161587071272500001000000899304395215941483957529648231867039480351397715742880116460000100000000717701844213972485078520578066452730683676381615870712725000009999959930498481445794718319189417415502446996134473369710785195200001000000023491858385372682004457619337220555087916649833777934690310000100000000792278665145005412416673886278680127481251803776376913756000010000000079227866514500541241667388627868012748125180377637691375600001000000007922786651450054124166738862786801274812518037763769137560000100000200140882528343079999989629771252328115346139013652333614622000010000000079227866514500541241667388627868012748125180377637691375600000999991038232269788840681188423360152740439048428597311710392143200000100000009339926120276802025763771607432100707299171534931687030549,
100000001744093459642932449952918218013461363390560551545844202873000010000000572599432321527853311749489387155295934831277067165078001400000999999998796434199234130956617937505260408285244507421176020184030000099999999879643419923413095661793750526040828524450742117602018403000009999999987964341992341309566179375052604082852445074211760201840300001000004536474186368093855704875724506076183827405121190069017681110000099999598466926390167387793775167346614612567802119094198839157630000009999999987964341992341309566179375052604082852445074211760201840300000999999996060481441282184909156388967469924432517932689077596999790000099999999867137096869341162931429151528283553719996878447078525670000009999999986713709686934116293142915152828355371999687844707852567000000999999998671370968693411629314291515282835537199968784470785256700000100001013825175182402310472402203477562823775617386458857892007464000009999910289808541060840386935709128052364733108160480584174082623400000999999998671370968693411629314291515282835537199968784470785256700000099999998433720666782402899605960527125803986951892022036685272721,
99999951279916662459271997102044673268026186963423622323028301671000010000002688568978346454726937723679333219840879235427101081171769100001000000000833425074766059937402644955079306508228029039212451848240000100000000083342507476605993740264495507930650822802903921245184824000010000000008334250747660599374026449550793065082280290392124518482400000999991699441671785809408363986986427745708387316763390626410431220000100000000083342507476605993740264495507930650822802903921245184824000010000000008334250747660599374026449550793065082280290392124518482400000999999890388727729549594710430531812272781036938182270847233968560000099999998200796277445930932844649437207463153230611844628686551920000009999999820079627744593093284464943720746315323061184462868655192000000999999982007962774459309328446494372074631532306118446286865519200000100000010765494709812001477531800416967417937150940153583701355753000009999999820079627744593093284464943720746315323061184462868655192000000999999982007962774459309328446494372074631532306118446286865519200000099999940336769447859449987285043584914159247017155000068479039285,
99999933633926865918603165629752120975279168086955397983560854924000009999996895253439900903338535442596089728270093904428720145886996000001000000013010587784915718026900941487409801506806652835100972589900000100000001301058778491571802690094148740980150680665283510097258990000009999934517963731008424969024773212008320088447567219965601727601800000999992975772748543798671568669339554668906846314814857825279313710000100000001301058778491571802690094148740980150680665283510097258990000010000000130105877849157180269009414874098015068066528351009725899000000999999930247087329527278041349138989112345300562527543515006018900000099999999545046162691395437611823036447375262741012723599627682472000009999999954504616269139543761182303644737526274101272359962768247200001000004009577631924474207394984494403588035234633443715183905432450000099998427052625428829715048158112989651021470509453036659599479086000009999999954504616269139543761182303644737526274101272359962768247200000999999995450461626913954376118230364473752627410127235996276824720000099999956183712155934663861747511903534036443734560922818423453147,
99999945475206497751075088393425378577327348481139811491043367970000010000000782837535615518248722929132208434800866499001223121372874500001000000004839145409862731503483376383645027532528331761225603662820000099999344362493072578951037905975609706723487047840092268480383310000010000000048391454098627315034833763836450275325283317612256036628200000999996522175063136953340905066645475920744168994602189046816038940000100000000483914540986273150348337638364502753252833176122560366282000010000000048391454098627315034833763836450275325283317612256036628200000999999903500274760135670588677987901065639873486690201133653689410000099999998642991986655843116883487376228243024254301491727831011238000010000040005570901641186841877011378013967128497663313964659387201100000999999986429919866558431168834873762282430242543014917278310112380000099999220431000514903636674287777210545169751435169163512330476570000009999999864299198665584311688348737622824302425430149172783101123800000999999986429919866558431168834873762282430242543014917278310112380000099999945549676770017474099375096600705491655985630174174559432674,
99999960409327642593955562142417730875316715268073856271385570234000010000005685825527731867857399718525908767098984433092024431936823200000999993433319177112042705445283922193244468249102790719692141148210000099999999453339179611592656970754247982226091115272155823294097794000009999999945333917961159265697075424798222609111527215582329409779400001000000994867495136321712145144202479655330289586078156644761634250000099999999453339179611592656970754247982226091115272155823294097794000009999999945333917961159265697075424798222609111527215582329409779400000999999869767422267073986759783863099834084236855793905248670280840000100000398918045962841903171971963104266990935210601879499508153999000009999999750532893308587787008533670035556267448827023158074529322600000999999975053289330858778700853367003555626744882702315807452932260000100000221033058368717476275495737599652825500581907510820359886378000009999999750532893308587787008533670035556267448827023158074529322600000999999975053289330858778700853367003555626744882702315807452932260000099999932138121798803858200507827191661427261851535760404435950197,
99999988154164468686963176949762053556450580293941616491380133462000010000018544875917593953696214420776649637159746056655823478541138500000999999968994186980301527933600899002082373610374393236826746351110000099999996899418698030152793360089900208237361037439323682674635111000009999999689941869803015279336008990020823736103743932368267463511100001000007568490308453988022924038665832792086703990702615983751853820000099999996899418698030152793360089900208237361037439323682674635111000009999999689941869803015279336008990020823736103743932368267463511100000999998290485129000207743891108311706580623732855918929006494061410000099999994293611463935551724368276518020311582452272635266584847557000009999999429361146393555172436827651802031158245227263526658484755700000999999942936114639355517243682765180203115824522726352665848475570000100001692424373192237848894866350840301168052644510451457955237284000009999999429361146393555172436827651802031158245227263526658484755700000999999942936114639355517243682765180203115824522726352665848475570000100002953846184727507222971602812665293300101258517832466444099016,
99999978312118116735257991406868521059373781522034561646921012337000010000011563450723667913324243919786478551518319590024282924802208200000999999982179015811376670824289483328905805287823563795187010258650000099999998217901581137667082428948332890580528782356379518701025865000009999999821790158113766708242894833289058052878235637951870102586500001000006356661114509337025258807508497504284202112611941736971929350000099999998217901581137667082428948332890580528782356379518701025865000009999934209648011273034496998658630423280126257736329566462104289300000999999829329007149024396103720913257008613324287777308379206250760000099999996141516286817890088677822255114831146596153032919208115193000009999999614151628681789008867782225511483114659615303291920811519300000999999961415162868178900886778222551148311465961530329192081151930000100001420539130136284393211400207463700818322796766248204645469907000009999999614151628681789008867782225511483114659615303291920811519300001000003975542333165739153905644486590262594073184846808379709759660000099999916060559801459309998419696670427735843899412120683274238435,
99999962980770887075290561333669759005824259368468510197657376083000010000006530050321934401854863716731583853441103786597732571615953700000999999992758887608535416873891433214307611087564686040321419993620000099999999275888760853541687389143321430761108756468604032141999362000009999999927588876085354168738914332143076110875646860403214199936200001000001765001514229855167666170567672782526256641474673936502877240000099999343154467292446219574946781292772981842551475520178062016390000009999999927588876085354168738914332143076110875646860403214199936200000999999863959104869680768656065699716128571654988398739202990256420000099999997309439536902111188226810562861656512521620838631068726822000009999999730943953690211118822681056286165651252162083863106872682200000999999973094395369021111882268105628616565125216208386310687268220000100000393322500588143208925371264657315924842634675369850402975558000010000039872215656665813649011343696677308477324395248654983158759500000999999973094395369021111882268105628616565125216208386310687268220000099999929828842793080341236996785440018773100906106893017504365228,
99999939166121710060144323656048260278529073523895792108354092256000010000050357065350385728095083378859498692044731318658744292631940000000999999688848973809534226442599065721004650713014894400068699648070000099999968884897380953422644259906572100465071301489440006869964807000009999996888489738095342264425990657210046507130148944000686996480700000999982167182681315875352710671898660379151152839929185877847220530000099999968884897380953422644259906572100465071301489440006869964807000009999996888489738095342264425990657210046507130148944000686996480700000999998983091554272738334155590535285134997437561428160045172286530000099999964336097108389224188103758489663137582500453233035492309533000009999996433609710838922418810375848966313758250045323303549230953300000999999643360971083892241881037584896631375825004532330354923095330000099996049065919662533174818603792175312652428351501050658363485927000009999996433609710838922418810375848966313758250045323303549230953300000999999643360971083892241881037584896631375825004532330354923095330000099999594576685919911405032646553504068322011739355983852095652831,
100000628694039283906339663060619754932278357028809773529637043676000009999952600719666430799089365579725611749878316932994906564352218900000999999898181082625058168826616772039951580135809867704077374528920000099999989818108262505816882661677203995158013580986770407737452892000009999998981810826250581688266167720399515801358098677040773745289200000999978512620648268171085232129786696447697628583867925348589956350000099999989818108262505816882661677203995158013580986770407737452892000009999998981810826250581688266167720399515801358098677040773745289200001000003255991050476412166681030485088740236795871901374369610348390000100000047642380018744886552127827417148076663748107695956942297250000010000004764238001874488655212782741714807666374810769595694229725000001000000476423800187448865521278274171480766637481076959569422972500000099995268973182759013442745883767386355546077494967689187995329227000010000004764238001874488655212782741714807666374810769595694229725000001000000476423800187448865521278274171480766637481076959569422972500000100001806861344249253069202744448589029221385736441918716875864999]

end
end Metronome.Certified.HalfStep.Concrete.Rows
end

/- Power2 -/
section
namespace Metronome.Certified.HalfStep.Concrete.Rows
open ReturnPower
noncomputable section
def b2 : Pack := ![100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000,
99999998365124565527803808511336898505921828196029277023497662141000009999996046997422723972806244525863881738638930792250208075087001000000999994530357838323498064669236896631002165960671720322964036568980000100000000717182637691411480213708394178095385769550811630795601478000010000000071718263769141148021370839417809538576955081163079560147800000999999984441863111508414066361014165147664254151839525380172337350000100000000717182637691411480213708394178095385769550811630795601478000010000000071718263769141148021370839417809538576955081163079560147800001000002800003761428239296545917414398002467562938066302309761528180000099999435887954440361071736023692223213837443713448088214299482204000010000000113141807586478593518981981707878665690526704229569526441700001000000011314180758647859351898198170787866569052670422956952644170000099999996528328523153985837818785926910359995563652453742237668243000010000000113141807586478593518981981707878665690526704229569526441700001000000011314180758647859351898198170787866569052670422956952644170000099998841502337461240275045063872848569568824158338135903114624914,
100000028983658858143346658034440328637203052125497278066125623879000009999998759117360481549346926708942011466749513765019035315129488800001000003307089486548337125804175180139425513380121594944468293957020000100000000110499604130333777899969391062178758048722898811543290734000010000000011049960413033377789996939106217875804872289881154329073400000999999714829593036506925499734178392986174874637100875098952830580000100000000110499604130333777899969391062178758048722898811543290734000010000062354076622617508043503932007946858262623831822516655153319900001000000042521357997695930547607384025593445367247029783275365287460000100000342223313698039516506899097542890762393758724776213152796853000010000000102382651158035533617937550979096670325933096294238780790400001000000010238265115803553361793755097909667032593309629423878079040000099999943049631772118149605303202545980721441224108144751342004275000010000000102382651158035533617937550979096670325933096294238780790400001000006444451368013196172043216811377803453139153395228959384402860000100000022722627242029029891477207840734771176919317490966213250433,
100000035695714891229085542791126336651764274722872324741319190446000009999998471752889084210073227375369678619097831844257862428774969100001000005516691768871470708995488200923872940750160411908064191973760000100000000136089179904277441976808279229526552827106082567336572484000010000000013608917990427744197680827922952655282710608256733657248400000999999648789630315270204056982799520317738645776911077547051371970000100000623566355801949024099116158967635930421016701408922344814949000010000000013608917990427744197680827922952655282710608256733657248400001000000052368483886125470382944366113386737910290980253263419514920000100000570479586561840671194029615623497365111428806458825481151865000010000000126092497273462313768946791921338300545455228135557312257800001000000012609249727346231376894679192133830054545522813555731225780000099999929861025581253832222449312245638393597113665255942669513814000010000064468223526247388500583177354720276161611056084130912375496000001000000012609249727346231376894679192133830054545522813555731225780000100000027984749185082745858864955911082846776196473185140003271041,
100000053828074151235451290131331390498875393646292865529374031390000010000003907915563896442370160701041530332275811542532775658049971900001000009247949632082275146696100718418793440148972006895720034232400000099999999042870734913199105652817603064391831499111463039350297696000009999999904287073491319910565281760306439183149911146303935029769600001000008382549905088049510310337820126641629832748943103111752645180000099999999042870734913199105652817603064391831499111463039350297696000009999999904287073491319910565281760306439183149911146303935029769600001000000009146888513120983192133841794084316007255111579038276807940000100000955485939775314516897431555843256967406185857572814771672402000010000000004848953717847133705038616909359132219500899040903353471600001000000000484895371784713370503861690935913221950089904090335347160000100001431204830083390318870805465327989063314931424652316839215057000010000000004848953717847133705038616909359132219500899040903353471600001000000000484895371784713370503861690935913221950089904090335347160000100000009855292064679177346147761042557721558506756426162865574127,
100000014730632272283244822561597239856647720625388615346213244872000009999999369334770835160457100362030868662245825845133915406160667900000999998615007072622147009466880094527187947770823495528610655095650000100000000056160233000378606026544644386662551798631472115350872897000010000062348642685504512526316589533279306641998822679847035911536300000999999855065213799384633470366982672127887528217777899197136287780000100000000056160233000378606026544644386662551798631472115350872897000010000000005616023300037860602654464438666255179863147211535087289700001000000021611021970960815636458503212629199244076337369859881893050000099999857521948053832620681162606835325498377533998995835476763205000010000000052034879124542887050842551096387078879958934727676687076200001000006439416590809846907386507311389532493994555979072303175031440000099999971055589073760217799908642932476872934292543940618679923400000010000000052034879124542887050842551096387078879958934727676687076200001000000005203487912454288705084255109638707887995893472767668707620000100000011548530425393533858707806186339818271278597694164618363900,
99999997529714411421742819734031852209376913048425879793519933730000010000000105760784603567415805838084917739227452199535531575436419600000999992952481733729936821850900532506706619747464991029136504823870000100000623420848708973013387557948551555177111316382451757578600698000009999999999058208692826673041859786314877324312678712540257035823300001000000024305155883139588829650269901655183847743598686004032911420000099999999990582086928266730418597863148773243126787125402570358233000009999999999058208692826673041859786314877324312678712540257035823300000999999996375892416392669808301139750412844516830391850961332669600000099999272571914650784463816313260187968538519660316627297590642104000010000064333404926140809569727380071828436614082694319472691562572900000999999999127389716688338291314950902949875301709346347733649933470000100000004853896279490421689714341270043596227621704254782637900194000009999999991273897166883382913149509029498753017093463477336499334700000999999999127389716688338291314950902949875301709346347733649933470000099999998063343938550078500182961890195680225685837971459091421559,
100000000955483308018333479179016741730305545783982328980871132970000009999998862543830138499828602632032384464127318001009673720720211100001000005404194111218966587271076414638867241212659299301121588463330000100000000790945124885805047313806489547700620668345804384211454644000010000000079094512488580504731380648954770062066834580438421145464400000999999793363251346759709329915987441628171564056645341076570349850000100000000790945124885805047313806489547700620668345804384211454644000010000000079094512488580504731380648954770062066834580438421145464400000999999927878337068445438442193255495204064605501613819727377621830000099999655970762065671490649330347704857047890036080653392747832334000010000000046932958488775421890870649946093546079569791653563724263200001000000004693295848877542189087064994609354607956979165356372426320000099999931902374917376555690784389435249401582678724088692328362433000010000000046932958488775421890870649946093546079569791653563724263200001000000004693295848877542189087064994609354607956979165356372426320000099999958539543461591658806015759438015646556178698019128128408273,
100000022895305465946865623488553817546474343738788536107289734266000009999994802388402279344622809072861603288708396606746382641109093000001000010943824847913108202497766556829045089237794620616711221506350000100000001435780246418644014400712475115061977661697509045514283237000010000000143578024641864401440071247511506197766169750904551428323700000999999552949592779055526408095646192987813655809843379649609529100000100000001435780246418644014400712475115061977661697509045514283237000010000000143578024641864401440071247511506197766169750904551428323700000999999991398803932753006636588244665611262821211880299281376252600000100001130160195345095798956228525089206809530160579671195479752201000010000000216683607904966528554001721351233405687053980630844092336300001000000021668360790496652855400172135123340568705398063084409233630000099999883607370428341039056737787888640525256936268230430217017898000010000000216683607904966528554001721351233405687053980630844092336300001000000021668360790496652855400172135123340568705398063084409233630000099997955464384792200113218277551004741282318927532733282108344665,
100000009177113740992984858956111029577066972514881990416945953238000009999998510549676372492564277283800496559720747780558860026557273400001000005417115306596558238831898328740392567500752671526987570837040000100000000822289922055688660025809923166018848137438948183941085246000010000000082228992205568866002580992316601884813743894818394108524600000999999712470576341509845567883571985786461279661081918927334816550000100000000822289922055688660025809923166018848137438948183941085246000010000027018544023856810253388450513811155513787969031232448677214800000999999939940129979972327591981582536882865800604646512304984933130000100000558993259480170608017345649189545517140327580630835185187064000010000000075975265558748086937165824052814708211910830006583625958300001000000007597526555874808693716582405281470821191083000658362595830000099999915747586355893330682627021656354837010089449303009695597193000010000000075975265558748086937165824052814708211910830006583625958300000999993773294860335427342122323075521217432139295129737108280171180000099999964985142499468686336398969075143231857845053996475056596509,
99999988024838879679083765417353352590154501667039202268739718599000009999999416145853521547701926124343118028643235715849291165111243700000999998453807107216332137558306501858211592105846205981956673967070000100000000741647308572315558310606631085083786174462610051502668037000010000000074164730857231555831060663108508378617446261005150266803700000999999920587945508990828542584151371240964887650826971799100487680000100000270104797625084729432169301846030620075916713974192048354940000010000000074164730857231555831060663108508378617446261005150266803700000999999908908041993921271155904747861966972235215114883850004137440000099999839669791583770592529923950038799746411420594877332267900555000010000000001256404530050738921039039766902817324826689837443916350900001000000000125640453005073892103903976690281732482668983744391635090000099999957309966319896332955966765979841080077847980471546261339891000009999937658229742325576073207103970926262430505867157201943092104400001000000000125640453005073892103903976690281732482668983744391635090000099999948402168646961580787060392952379365726602192224077805697020,
99999917931110557372535300190559278493007900638936039366884724580000009999999743912925319871451202128787740753250700895495067210719378600000999988209087490734637784682749821169200095548222709620217234109350000100000001179251777127183771227088356638422902604651508708558794953000010000000117925177712718377122708835663842290260465150870855879495300000999993117454252719887563928060455553760946302705902134658255509740000100000001179251777127183771227088356638422902604651508708558794953000010000000117925177712718377122708835663842290260465150870855879495300000999999809188593024186995934939755741409706093746539330787702714010000099998780265641829575902959647604729786649324818671516243143471603000009999999838294219849460860125745435308730173823169193617766799964000000999999983829421984946086012574543530873017382316919361776679996400000099998144354228336462839258610965172110646826159293280756254979742000009999999838294219849460860125745435308730173823169193617766799964000000999999983829421984946086012574543530873017382316919361776679996400000099999892234985627063973893218586221247462700696248761780924238285,
99999962667823142310553818129881363074722762363400154714719844112000010000000501760363839185477705430808329122496895796960619975063840100000999990106302323285781471654645004413434750762004748835322535842030000100000000644974206855945347902413180378912312839555731021939462710000010000027000812452336835922176110839532444860258180709516248514961300001000000170075787351064405342053070679520974493047506736297915942830000100000000644974206855945347902413180378912312839555731021939462710000010000000064497420685594534790241318037891231283955573102193946271000000999999871707261057358527306813640651054073439946372740419559175060000099998977356087015422959084776460997251224201506333929930114233468000009999999911684604456285892140666606106036706902869136312206104502100000999993756865794225181122642673153726539632008390960367670528025550000100000007134296314644253047652987761366152395811880136624347921274000009999999911684604456285892140666606106036706902869136312206104502100000999999991168460445628589214066660610603670690286913631220610450210000099999928522759377396428340830970950389359777328198142133040796887,
99999984382718009625685893427624335994522780755639175408597250237000009999999572076634407319063486012406810480387175254641539961896505900000999997254824478451393527945581803782336195835587492633805370508080000100000270090912114069523263105836243558849849891828509241515427808000010000000072776179755710938924714102861331356014957714510096974090500000999999956422796305668051202755444343721704460752985288200071625760000100000000727761797557109389247141028613313560149577145100969740905000010000000072776179755710938924714102861331356014957714510096974090500000999999903564757830096382106250134288037012463648671453086381130210000099999715812521766602207149104479911466668887128102681476587875557000009999937645364217226100598596026322017808600446900055333819244345000000999999998839087943057526430996139085844898726585958796932006859150000099999964466416983878564208706454315114183097425464691959951574176000009999999988390879430575264309961390858448987265859587969320068591500000999999998839087943057526430996139085844898726585958796932006859150000099999945546816418808174688378723681245858357583406082912596774660,
100000114421713283589795668138266427859506472900712691746397720053000010000050137415967839612213530426736315874000380551960636215630709600001000027350234508649862646923066436823258860222995348028752532159860000100000013750151598268400986503228637007550135216576806285643149786000010000001375015159826840098650322863700755013521657680628564314978600001000005165071273602935577790400089409001258632045749331627250395370000100000013750151598268400986503228637007550135216576806285643149786000010000001375015159826840098650322863700755013521657680628564314978600000999999457852847039423158072107171159490621700142929764305922082290000100002804503559918116123188821212561508247333894902092374505122714000009999999596934909486518290233420685282387067616358523169124183797100000999999959693490948651829023342068528238706761635852316912418379710000100000987592508585260052845751788738468342191580279949494614343889000009999999596934909486518290233420685282387067616358523169124183797100000999999959693490948651829023342068528238706761635852316912418379710000099999639888796929461384055457632436676369374812063798399321450810,
100000611517782180947250082929298090015929153052600000415639865363000009999972868829903494839455302857871345165766978478136291614750267400001000033104818455074359582432698563963394397612993097404447639860310000099999989110828140126896216118804876238668267834435892745347441646000009999998911082814012689621611880487623866826783443589274534744164600001000006812227985970993966444863727553269138235524617039368098902100000099999989110828140126896216118804876238668267834435892745347441646000009999998911082814012689621611880487623866826783443589274534744164600001000002417033304947772895296876942138245721128595614043522399028950000100003423954826672427731976562936187249022942670108695893347271115000009999999608004039994536291018241842956092942657692155063148705404200000999999960800403999453629101824184295609294265769215506314870540420000100002169708672542815096328042237842772202881874914475966508120826000009999999608004039994536291018241842956092942657692155063148705404200000999999960800403999453629101824184295609294265769215506314870540420000100001319459042247055741048860310620039066797813642700445105347850]

opaque power2 {X : Op} (h : Approx b1 X 1000000000000000000000000000000000000000000000000) :
    Approx b2 (X^2) 22000000000001000000000000000000000000000001000000 :=
  square_step (m:=11*D) empty_eq h (by decide +kernel)


end
end Metronome.Certified.HalfStep.Concrete.Rows
end

/- Power4 -/
section
namespace Metronome.Certified.HalfStep.Concrete.Rows
open ReturnPower
noncomputable section
def b4 : Pack := ![100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000,
100000004620887472291846427061833377204801354200110297189040199062000009999997917758191140170976245105576879458407887420679040220435245100001000005840886320159373240010016117474592905800789734113827416181230000099999500287667788734288254757417721083181222198351428566143074175000010000000020273798134543610080813333503750870367754360318190136130600000999999741935307268107468492140540469448953289576276529102469851020000099999996720771183038965188520803872851772702838831601677075754140000010000000020273798134543610080813333503750870367754360318190136130600001000000055009181015415793518402427948801654298401269401461558327560000100000351544138725738062480743643070482281583946189333539144483330000009999997844120198878344052819880042244206067170568282530796337342400001000000006897315127012907546361035815666388259757541873565797721620000099999955401813595310494305228175957793048729936630672576443602087000009999999914506030720121382037978524564849014777835878748744835855100001000000006897315127012907546361035815666388259757541873565797721620000100000028447880522314160739011526404288881453187166682413209911354,
100000021916949821890904426176401119181620807033486973730032643642000009999992798547506230417087333185826263962495297391500075081395196700001000000362005150661408140734241253831249397238308049570548352160960000100000303515797777712064165271940395977319606213127573034304891558000010000000175067078370240419014504973578802371509209997412319484653400000999999867232655627189281211139070884935581426818008963911833559230000099999957896598658931022739237618972425614730302035010953282822551000010000000175067078370240419014504973578802371509209997412319484653400001000001842076963006951111787753785226647324413222556765713487188440000100000034290643113477358918019013652307593755619870940287578917886000010000001589946361418683810642589670829210337917305741102748871416300001000000024695217350026662162071748094521493495034912189589764098550000099999971814291310603189032222623077840119165455159092772059861629000009999998301496447500673843008532405239272707436435161454329057883300001000000024695217350026662162071748094521493495034912189589764098550000099998002323778206726903647133456208712121551108541190220868748816,
100000032456062128963345471215043331855686428458828364619072869004000009999996481038594634686165401767931074188161469818832266640308013500001000000436005483797926511100684040935493458079809794159481892362730000100000504603616981803718862783819420932658749103760990326881520201000010000000117278501244760889804646146484539509213982816017290107944000000999999826653227576439545015038240811121147728794791015277488648290000099999947162956127595985508419324505800578685856611068893768601498000010000057023024465666239091921731020288940757649590616181371832803100001000000031929962704791434236411828303440322404112095340896881653610000100000040774064872584676041547845280172337959505123999059057447543000010000002398878306260986324105775095346990850853788800738330764073500001000000015837859017815378890437860136541366145254595894906626313590000099999963829395729374155633592944594070736700318457192901025833297000009999997762392863576930933668022746546066416140661936416902965395000001000000269094710963126687005933057474870234604053911270194709869140000100000012168047640557753507268729494138948699442318050852227327243,
100000061723971872992862530993178535813352085885073076807309466898000009999997532599403340711699941635119860661716660142121181213952305700001000000187990587973961643576551142763468297254667048584548641346950000100000846213045478812257490632728183400718713908822569890709164770000010000000120092109544922816470573465017318978394689228259892498393600000999999989561102042545639360746327829697055621738071894097919397720000100001119479920426097772686324588270802393156084560853503127500017000010000000120092109544922816470573465017318978394689228259892498393600001000000015308220323931918193447812522426269103777911063204469407130000100000018359102647495403977779965172088075845567245386994668052335000010000003949091635919725421007801951045568375541420707699407825998300001000000018839740636423737077456556004102446696654769360796928360640000099999992957783626867200701538191717662637282035435794237736710796000010000039953022634426561271880809357257132840452725162714216298295600001000000018839740636423737077456556004102446696654769360796928360640000100000003612386303006260452099796724512902528255733130635183005614,
99999993458706127581746902595780256689312469543690712146960062014000010000001732002735582324101800571054376524411261905961554953157841000001000000176082725856169060646334824320548129870701153416827170858820000099999873628246073783489520042072107219840525655394458186098868079000010000000009951047777696562478628883289063063156849930400973104458700001000001187652183024690735798681637559288662015898221161816129663800000099999977811150913722390688629470153155140432352138725109926713797000010000000009951047777696562478628883289063063156849930400973104458700000999999940945762191769704592809223810704982087081821345194617184330000100000015457574579765011076669991557523216053500920603136577134641000009999999365627717514684971669540128244888177694974457566755856968800000999999992848325594351189573165763335660221119493876693143656698010000099999797049364678667740815394803351687553079086575042844040516065000009999998939726348405730797166569291768824895572556482285790054600900000999999992848325594351189573165763335660221119493876693143656698010000099999967823867442798617456601963625714008389013012995545017001323,
99999997753911280850157376004700054484799819252628898431898464655000010000000243526139563966886082626303679702318401612338799677436702000000999999969826684618893674702822707929703593281795439623415832267720000099999356640919203539782534577280077116226733174917080388933650332000010000056897629825205390503455720025508168285328695577366073681119100001000000011996286810596827263594493414076716974152454012575848263760000100000003656533800171849004944306608594271164736664359595965267825000009999999991883860783912301338635151703767036893087777201991956260000000999999997790319455603102999559421545657828062842863101364687131350000099999997178272373885135188972400967405790858438990572972797305564000009999997126155726257544122898546340113688317534126308808332170808300001000000252160809044787782813111552708488088099266365174309868837310000100000002503149824346257866812833388669498062551553409108361270833000010000000154851322598499280445468914587831658821310656597365653204200000999999998903957099476474697616355370159219640467049799021785281750000099999999157922657686027405367277381001406396095507761352950250231,
99999989478472704320411313153293181273998731839615228925285748490000009999999254486368843927783908470426699319117248807735589180795173400001000000277305481481131719074752549047245534788648286117426255456920000099999931293463350682870333227284416115557032691707976317119593868000010000000070827354867850729903418388951011639754263015307819396986500000999999940729540739103497845553416736082438050457489301181630369820000099999952182474689443801657604323215545647061369962050099460848351000010000000070827354867850729903418388951011639754263015307819396986500000999999957485537779522484654114939077168891214528466595056429442850000100000034833394732790794766976026699349756594912422926435290112096000009999944165192845744771298750940009822482400255997285095699827836900000999999997303665969615362689751904169610222667383898675146480499500000099999975125324298211431647726296441281052235395222488424018857477000009999996898838624298549557257134318533590131801672132806955281660100000999999997303665969615362689751904169610222667383898675146480499500000099999973745474177591371301020540108633829132269015121244929790557,
99999984632833045083330243905089219201653867470659381983959515722000009999996615645038151840095873305262471890126634170246827409736753600000999987794369663385743124030473740715704865691253985020213491741900000100000999140228309574796297591714691953158867100989969557217319209000010000000151546013018507432732070829665106387321841998521783879691000000999999918398043468320944004096938678228916141188365552838195203750000099999915173263954727759883009123630083434523717773101320707865569000010000000151546013018507432732070829665106387321841998521783879691000000999999977592742160316313703819494242244420167046415562397981636890000099998741055628399285726705097661424960857131034655463468083639730000010000004465085832556573383919562410494983868009086003982055404423200001000000002519485265890229965777409671051629901161366674662036247780000099999975039366384561092828674853279166874428853491856557471688143000009999995273384610891889368445514522572462664132841562866848712240100001000000002519485265890229965777409671051629901161366674662036247780000099999980572593361702663377805531678779462566168373361897319588125,
99999998585350238467821468544710880749947071687071806817582359857000010000000041551944599169047171311620891729009459118410494980394515800001000000374792471617056332675409957772982604919208612033458655288040000100000494400074108235422231760862007908839062420263801678657860418000010000000068478025384007251816943439552425231453014122362791627061500000999999897867218095657599203757708505387703985977974620905392007720000099999939719145011091495140544660670959537838427525180475096935871000010000000068478025384007251816943439552425231453014122362791627061500000999998228570812332877701214430660224265055413097222541804241602540000100000043789450220910660910146175945167743940993740691276109376314000010000002163251556439634931267355899068045454732654717680091586471300000999999996599047217243684498143237089244097080921132092858052210870000099999966359066746498438178613611673220909649259157434711834799009000009999996339936024126327956142554543497267144002846194095676653564200000999999996599047217243684498143237089244097080921132092858052210870000100000155082749252219824551898654283693502949472369059168059328131,
99999977721380845744611861163535207345048009907472930502383277205000010000000529217490730168782413688334855031415713944492259342477105500001000000119364061986482288928944921640202783422886665542701067394900000099999858472387691137430705792554330703834274989340571393789672207000010000000028343639292870994813283206557113631236775621120639577339700001000000003523786038279922241040409467469319949076662190189815130660000099999971322503934984784622515623681863085438638070076253224682072000009999968417464580093097154697984255657761566763404094775071377979800000999999945919023546542651390577663634502100983985076581640034219760000100000020063136275381980285085703356542161206410095550255850136040000009999999284539921255366520882731514468215795311433989952542050426800000999999991566458461947333685134507062670025942653550396537507047000000099999988227995697476623439095772312651758608505335855020857035329000009999997709403767469571998007175909461464187140960034336191247090000000999994300991862019799513473426019682229901099092770380129334561100000099999969337642651970199832815230831347020895555564731083959224077,
99999912674743179985144518310940555053224048340307305109094388257000010000005728723019263365049352910776564883793281038709188543327271100000999999754531066686295610912230977404024031516820589996348360747510000099998921215654646468288492644918070715798217375435590136641676848000009999999854822882630120001681105514323056370385356032547682195067600001000000138140861616334249225455313845659816038390476312272099744110000099998656982545976176082527574654328904703474085920009024554392690000009999999854822882630120001681105514323056370385356032547682195067600000999999882941255732340456374116129862788610111649655808101641959160000099999990866028642061350032679249461191965925433535861867610825263000009999994849210521052042704582171685131466468894381901756085378525300000999999964383805138103296072753614313113163636493558329757193200620000100000011629975814646320578865231214607463668014866783079548546647000009999923333071040225676837108732655429340919421297277967711708666800000999999964383805138103296072753614313113163636493558329757193200620000099999942715230375219589071334774189043563924613587288596759995937,
99999939955648111359048807135029888405251357148603187650991291564000009999999065658854042975945322774815752326985834682373919568466736400000999999818224845696057721752994901958301411274301763213671040380060000099999096638675471781240681666931928643853573375694955514990183651000010000000030874762938252269860299417802837297830222114655920898872400000999992697002007662956967932787784638707971923073932246052031347780000100000009714551492001135731410849865325451672411046287459975503302000010000000030874762938252269860299417802837297830222114655920898872400000999999946024858887161630618846761819157747450309677490938891668020000099999991962181733518828494243205219599630171213549240978693669026000009999995867763402729640982602597689930601041521682346822059885432500000999999988951259155346038378370776100147140572395177314248872645620000099998559188939198907433663479960141254057978383229797687953383022000009999999385278136981491545943563949711820745714554230092819410102300000999999988951259155346038378370776100147140572395177314248872645620000099999968998961554968132303384479583136963659296279464720867070092,
99999974409809650158538185635951410131772545118030308657972559060000010000000888265707426415023903212717065259749769170365533395642515000001000000074877358839143283215256168698744749778115183554459248415410000099999748924128846643443808031117750397684307885270884434504191367000009999968405498368510174587835916372191653302707151292302093316911700001000000021210780108130515808027659094516945647562175928565192581470000099999976713596417261823286042614562574615537884656620844573801456000010000000016377427709948427951215323091005367180522818647661516271500000999999942661131558624454082595691199203069609544309559319985534270000100000015902858968095406676493950799639335391213875987548401660990000009999998781372371362560132482551255569056037567538872679752372335900000999994299375886627752599092651314602978938682788373214569645483170000099999991918570689402577738360807138603122428659797200785762652086000009999997937712282241729003000851759031974289962222073064238221312700000999999989950483069900419304359801983419063526349153230977817969070000099999968096107067250231029260768044402265026635123695400612033575,
100000105125857019977748781208505866422701155671326792113945269896000010000019329407742677090600906578445056710265033832210804974250977800000999994488160754752060128242111481917480125700153408676524901605580000100002493269994526678994663203799091143495088212182245453830266628000010000000933401389331303563573694177572149621979143270576974209409100001000002807023536762246721521347049922727176139052156918298719424790000100000762966107437865881477393189894764904104628246853688273632168000010000000933401389331303563573694177572149621979143270576974209409100000999999722492148077938881257582534870547897939732059472670849675800000099999469797918531446420005553417578249241570446528984779222289517000010000009757053513277287510460705185130268222790650954829345851996800000999999870239117246192302156535505586776918610321961753015091195620000100000538631500428012620725214364688203522295666713340381419246386000010000031162146887216796031816767971368397596125981423357784725821100000999999870239117246192302156535505586776918610321961753015091195620000099999792729766253157586969091094324136046026712283021461996222986,
100000352848649554427814014421527769895105904712010967413195680517000009999964840568850848720797307117410491767384981317542685430145797100000999991863657448932416488638942625411631948425698211801844694253730000100003019253895388079492272796610440897617972717870303741944143172000009999998755804282722292339739120438679074844702979042290945702025600001000001887326143886114640651776391918720195168250140006324918689220000100001529093381235421705732542967426526836602110055022739113678154000009999998755804282722292339739120438679074844702979042290945702025600001000001320591490818106742532114071296091098424567462958235764533610000099998950544136880361727967928385331004620046397857510429930906776000010000014004677956197826996122414489905312257535529982101000143444100001000000051223119774112380500352358090354922872996998809479189504310000100000777187949345709266993990213084499080751487141534626543300283000010000097219774427977102171961699286317848287685724132024089910716800001000000051223119774112380500352358090354922872996998809479189504310000100000762190427532579503529231807355612880237831803085924722424122]

opaque power4 {X : Op} (h : Approx b2 X 22000000000001000000000000000000000000000001000000) :
    Approx b4 (X^2) 572000000000510000000000044000000000001000027000001 :=
  square_step (m:=13*D) empty_eq h (by decide +kernel)


end
end Metronome.Certified.HalfStep.Concrete.Rows
end

/- Power8 -/
section
namespace Metronome.Certified.HalfStep.Concrete.Rows
open ReturnPower
noncomputable section
def b8 : Pack := ![100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000,
100000012931301017845368131394463376369897562755019198909050914408000010000000611584062873323356448121739481783382138915846927901967894300001000000176435102855139463047698482265412186422776896022791615624290000100000022473343306736815411398760145233106173799431411343418925769000010000001501362677336649662801614980506351091747735852920406728229200001000003598260774563766634900791795437503737316333269493598657219420000099999978034494408908668328030848566672122908214805741537968842984000009999998237908443358256255064813747199438078285990608663034189086200001000000009850123802067019325853993036121302945097578642636573750410000100000015851281292670148128078165069222188214526022024324246919520000009999999815064716680293003590000698499857958436732564454249251708500000999996767087468711817858217995100204908438287778572638425597382630000100000714778008061546223080494213737631300641216150089472638753377000009999999146587791016010270971262430619620738835944065790584909720300001000000137415280417404129010500733601713211117307697319315270064950000100000006402506803419828490060084170929794206355587281702867413774,
99999977945171902186828871711391630552061394727218826711251494678000009999997690136372565857502221452421306202197241582085327461842057200001000000176282473898276660053073441819436478943799062334696639220670000099999529022483436810604393929952750534840886091048602416988758838000010000000726227011314334398519021513845098944941702688490427121777800000999997642617081938582302184594862018599044543982840908088664212200000099999977018145683644257086434563238327730995686571763912953231379000009999998734982957070672365131614031083368837362180983229558666539700001000000064666728569029767353760180253937256460229366561460007899010000100000014734819027897343809655575715123897821702160184968581709319000009999987739170147265215259358968534013097523046268694362898452182000000999999808179617344222297012927376915598805878468026808699878805890000099999535839805044396109300123244777733947010497174905343255471133000009999999274985310634087448038228165217851900142089293951602246681600001000000073911032291601067437987313941795334806552066835084280819590000100000043100467209311452500435347136332689620842332774115729582018,
99999966209734878269602717728084469890651502109677469228802952235000009999996088994657915062479484345425934661408924569182386386322708500000999992996727851429809479953841094950185433309689698581501887807490000100000021641605139101620652308817182337960562654321197683684779366000010000000959939470520346979638513455698605063473326692829798997457000000999996268318285368465349717045166945981449328184479252227131473070000099999984405058707201028586053447335054821411186257167172242921204000009999998507561722527142813346867129084693699714441317760200518084800001000000061999169060533382418484046244500938689106311857078310265190000099999268287310101298085372474998789472525268000119244914316663830000009999999926322890863213524255162024125788986367205251178043627897400000999999763015415846615180989458764241365002409859748082848186417130000099999262523112099515714628093893681409967506836490793895821091690000009999999257495320300658172344050202117418714304170131302498508243400001000000090285098119302195758737204040706939969891426293717353887340000100000040330553473713838370146754008256332104915661793424631848194,
99999974547466508229789446650113799166498071018963665245948978943000009999993838452737639336031276734374472531151995504495660165246592300001000000045618169307719791075303714946585506575713580177993060702120000100000010664101325715773141525762696562932172973356149156659273542000010000000523464076760848060178639527105401088960557578280740674984300000999993748169248656960861833179210316196134459957856223424116935100000099999998942179646475834907032961889651457025466807627017228553020000009999999705236117567469576402802144461307601771611261426752121691000000999998791851846628581860147843819394810733612011698710863218281690000100000004002331619864495229375201381185313463568844453358329757575000009999999984087525789414156761910968931410691813816052933886588794000000999999900155549958604693365174448731372811264016067211792014427980000099998758521381398805022788339934735813028612772079569021174572224000009999999848704695196025502108405535579368012994526028168256264816100001000000006640271050820884107255842263149072067993616636726097533380000099999399394629704602434146776683884055251571101208508168789827696,
99999997227357827390542927743553652637507088048443385535394427151000010000001551616991099767280906593837004913237939154279394290943312700000999999886809253326928446366743891102421715799413343890644455004820000099999990772477217640393134769088575200253577300006757785824446228000010000000319185958880741736363156505675586522484989661021808138740000001000000992010532436595350374990522694911928566707767006359995472390000100000010215370995860559037719558836810507811363135880021744953976000009999984692843872651406173378170914681501696729460378002843287833900000999999999765613538324160225528382947315576927800871172470449862710000099999991011816524279969731267321481846786939625243715271747072265000010000000229419421499244380492148018260880509249545731700605273732500000999999897970675311442474176616497332223572556856985957637047050320000100000194677515759246302983936204491610665881760402434453576362556000010000000217280209959062755031904886448769286405939978435220133215500000999999267016154082883530863068857819358130048239411858171864825220000100000006724419778232786087652816084124917173892453217493257649174,
99999990321880406259089361578874405490959047011091217207312264525000010000003852801653907276184387626019359363046320816919861826060869600000999999985126877466722243715211705100355030210423124664736310411250000099999997576074897770300964364763240587298598103286748930564222473000009999999840944380437804425850642813958721338704981084845232418275400001000004744192608161675464651776365488711359010891350143235062562910000099999256520544565264902216767566668787848424180456281876112176702000010000000010658684439771980169028621665959230682984883457721418061900000999999963137583949731304518540171165349844061353098020043519965470000100000001414175310006450261679346242860560834186313446965226715715000009999999877467860275318723701312489701203042185036984787186289176500001000000003637187847102097180626845992384896767947804447738973723690000100000938555457811444926777704301388773384956189855254815367834704000009999957651776124902181539498533172563328069288164196238146531262300000999999980988822849782748513821838009928847125242226744704026211520000099999983720414237988842602705304094162273975315973343592123750543,
100000001160441127534304505565541426006521405405088215871460600737000009999999667872218992431356102151799329227740840760599966954024212400000999999989573001322781141586908088851057408431625298783982219164260000100000008274321497967924577934135143295846424100619640260412940743000010000001092136232423333744511420509267847648805487353701350199217400000999999812518707784255454379233698338946067772975871625639534347650000099999993990335849987249460475809988660382258528345393617063086408000009999998758350079950640164253194377533398361361315384569943084664700001000000050357356970197590476694141830665386498224621591918431803180000100000001822410624456383357693264430212520019640630540326428867256000010000000312353087028555482480548485109122415041095109774624757094200000999999854916762703907822209349826620746189640095759018663500149210000100000203543000385913236725799094906041266760052856888707069557029000009999999568934891918168186196596810381473620646137121832559971020100001000000031326334565937687406292902840716691394998798214733362269580000100000067170424209590923135120379429285900115502105145440466012864,
99999963137632297771724180456607387987259759136655733551023258352000009999998063606758342139351551939659499569867304401078812272780038800001000000005678540491880123366727884670986254658503204890530099806730000100000009797341260578843093706839875634989646077886565650743930484000009999966933596781999111382302561570547885235651854689227153801357000000999992610704284755806159726335411310892323655700840786370735175640000099999990096168431364724490520185375254923189762064722131281898270000009999998829242416706814226115886342982907860307943482289575644692400001000000068042718325512552934758956165638807483947062281871047008190000100000002448980392829207866809446792115094649014004600453848662710000010000000214818961586856973822590911302546967330313368468424777291300001000006631517584633442770236541666565323178017716204428391933458650000099998533113284497145528377078371620278508000725800894556103595730000009999999470978873992724898956397593702641956425674957828461221828400001000000044763630843145230879643592172266110027103008514463560031870000100000084056266626334482005722493364485438853865983491202845941802,
99999968849348020773967968133081642139994277495200603661679232109000010000000186518907256169328563953996939830090869411090889744035507500000999999813215812995449136918654084438977553197426073865346456302420000099999465383582756369625037888305687393938012653024023712405071500000010000001297645230653834992623696653807395729687689266284659312974900000999996442346852602144296463186703077581895899549040068927931374430000100000016122464275551582713137292721423023851958280527214578107563000009999998399014149665506774993697354137894443896696560166151946322700001000000014059910564552700359162483664106276422818811230948467819610000099999985461297237417361399283558236272277568963534475463087176450000010000007383696345414266060770375804748680290639664552643904149803300000999999790943999920759370294072022113916713242651229654831487610600000099999291015030341251922131766743251231283732437813731181834059808000010000000339570608332093718631875276274353021617368589846479045611600001000000042732097966171738231968633581579798431111571741517402682880000100000049838962837919469204474092894588230713383573211027936452492,
100000002238184264151658065758750916877527888428787134835688342124000010000003489579209740869488177964535203702746428528150746452257374300001000000677114718313013512815031269183987220027665728813121862964610000100000000244230561667031019529357009211614458606379217618489896035000010000000725351883770224251176845689222489268279963623931780380264400001000001179604494467246468424206243200139040313366525329291380591940000099999999449050029859006523892109066978473705720071801612772948027000009999999279930756620591387308765019251431112187372957510583121459800000999999960564662149582647305787076809389106302584747523595236519210000100000216275348266693140119369852177248157302641724987426830806485000010000000245463458637881195903386986068570207975978993464843446455100000999999931405686948962989591992164078760011492615309604223687179170000100000226331710201389476434194661174727136985259715671598638206416000009999999744325647186077055443257526012660604355937387541160217809800000999999989262992620535112881853723180504480347731136005940813157910000100000017345702734929650992854861164556751369802516791906354235720,
100000026172786591224182722804142371654347268449548931657832094520000010000010525587046665314169961709803642383297868396433055378601976800000999999799400389540848613903870926996494913277986247317217065873370000099999979171239237931539958044683688327675342277079777361551938552000010000000158378942041432100629856750084228336162353675616098732878500001000008051107027435657582472057296262356313964150565210600663609000000100000012265092924273181975526552862142023199140500343078828509835000010000000127342561717432254483154356391799912516543130734589869326300001000000898348767969195833967080795986873797098978648869042893051460000099999984548013250858211827665460404524574155177380892950767920920000010000000424594750445923036435556066164105154824238800077084061669700001000000123700357778407436623712493360644546440752347191059366886470000100001594642708152378555370593432798461937809923297234807403642990000010000000234952591375066668977375396834104648680395007039425755019300000999999910662954275769083145140263016369939754849243982725723472020000100001280759806994709902565668058891667414416722734050328801518882,
100000002136792264134722607819809626535962702498920964349122358633000010000007423014138128634305901275194376975750723699693550659973659800000999999969895114130140932137587847023519772762203060241102098845870000100000005653636745774980042932011290335565254779197112497055983314000009999999964038367147674905168891182739820020851990596396906429266200001000006655781441582336475513573734301587809812438045347122253455460000099999988921491955869277262270647618477891255644796214231492262804000009999940941819591520209443209115130625140962223516457888583702178900000999999940624878503528588601470829848444096212726355720561360098130000100000000150258317511730320143733792932135609902035011113612478871000010000000248888975307259235671997009176119108331115792673473744799700001000000093140343961066999509360465309528718750815216038396467845410000100001319133524672004102865979978813583238100468792775992244121312000009999999325948638198893925661043021395954905500769491894225781994900001000003782665680776757202200119774103486557729093827431868497056080000100000004822985427920155820971143526886404483538286044655517170832,
99999998560440643816453095142073876509798815973770497571579872016000010000001074972393682942630869593540115433087771252127779747414249100001000000144291138746817929747839576558552486166683993857158391643000000099999998476360418841868205437263040893026427752034618709545761197000010000000671434480242168661493885882181302496381109521891822613533600001000001765536362148102295886483639948298483329559563238179648262490000099999754410493541951066952051622571293561341206721174235988681197000009999999476235437296129595410586197513729500733167156154198570757000001000000008878679589988216017815306690459188211128026785664483891730000100000013697079152763697523439525420048221035857133564141891572097000010000000313812946516741224986561542499806742103289020081559062210700000999999961669005463889468129128930786467183582302807939858223697790000100000351256908985738254946934402179739618737162655064432194236567000009999999540606972194010911000899225195221917531715756701681077876500000999999986134187078745266185362267765454642185594927355546373683420000100000040159193340978824909485716362214318332234430997309821510752,
99999937815696507347012037743923619179726941064952536158570193491000009999993403118719074737042047148603001337581429693746652830393873800000999998082916014054730638023075143920312167307428985835072930047630000099999714709285590689390002527215409816590234126116018413336529824000009999987548913133298272269701513757722362946769562071763366582333900000999982424449160604300889562408501912099372520573566257322728837070000100000219069921101866319759387441626712413958837742978913154237474000010000022075028891726729821270547131232382114695036550401580572063100000999999201100685129696152811382123314406260569838830425956484622770000099999815475289393363107958482146464434773578013548344767454057281000009999999945982673531964962949359232063923233359802481501703915770100001000002971149899689252442456320486332479446042791795573506834749700000099996520809752752682032077613017611425726261198172899783429541908000010000009301239078339965291746932975499977536380505938520837543142100000999998507928406034285808959957479568419398953075424583571737485020000099999471007511121831045549290142064094354412871685595965802221598,
99999968905817923025938610085650101474996778451712910337236259746000009999967517549336779262852462448789788067012359508021567365638788700001000000022449033760902077628725825019795797829101166280068317567770000099999733220561876164217794161535433088854485076715512328036737949000009999965703637623501453658517764692754967242836116274514294111867200000999977336670646711176740538671422889225009249702655109549724252690000100000150199838709034680313498975362601412466690508443572143736670000010000037964468498570049549763217967010137024527148899946054501077900000999999534548079296973091708382048242189564275123156281897138966380000099999942079018054670342442312064166957372806316329715283548491840000009999992180508186914059041807816107244806793112829085507832997936700001000004432641203227382879022331405348918749445130947739677193075570000099995597642421584488742585924753682996942911632331986352950758522000010000014246541290281918685044499510149649316374447627655777340325600000999999191207820932145258789914757764098133809434725221090535798250000099998566869635405991464803596892105247689379376791197930372687329]

opaque power8 {X : Op} (h : Approx b4 X 572000000000510000000000044000000000001000027000001) :
    Approx b8 (X^2) 12584000000338404000000584408000000310458000595046047 :=
  square_step (m:=11*D) empty_eq h (by decide +kernel)


end
end Metronome.Certified.HalfStep.Concrete.Rows
end

/- Power16 -/
section
namespace Metronome.Certified.HalfStep.Concrete.Rows
open ReturnPower
noncomputable section
def b16 : Pack := ![100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000,
99999986067136000633353585060778395019063618695111628036844040705000010000000451558974926390457628121044899044991047476549170943559974800000999995215420014482405249886625283678827609620939501571535401144940000100000022587546443200076978106245639252672023460225875165409351532000010000000838237882947680341697804081193852092588093496745086067565200001000000030437151530067958509417146241788682392456051013475488324580000099999975785757746749644280709880799706001504634567161695969411591000009999998130438737365000670271111507953816104718354333076154176713100001000000419655830529714866322747805009342695018741408443414597952590000099999552060088752291020082023524060696625131649280026169401809760000009999999890927310696994484957944003462390706144762890343286200277800000999999762024318560374739429421930795367623886493615564174798890920000100000007166914327445465646871501295661090077620077378828414605902000009999998971796471701402510233042250502467421098976379270369172621700001000000122978001296087790766970291872072945758546311985182165309330000100000224457549993920215051552476640036683587810160072747988625036,
100000018567707150269127779725610385982527078933391557673498940998000009999998484844933437910767399465820997464588894933089128874761662400001000003167034013919749126380933691033128164125782667771875925955000000100000016217896419481435024147435164099543072233735018599318000484000010000000807215815086982969207578362993973731216258148919712677423300000999999600606842674133579544048987377639543328337513670119010668550000099999987506008661296979939767353728618642487316035557801256780322000010000029244360247306546659793957984206623103025990887911560587847900001000000065288784372251630599772272108206590898828438319702796475990000100000295617051556283003608920436125047319281798630121594235343865000009999999928940818353050371851454605910307736760161839698950807610900000999999828084947651227370762775189416733046562321824731957654516730000099999921489779379772348968987688842081433417104993701176722907163000009999999534251300126191940867025380474428877289893259788166942299700000999998319079691933481322159981085265436882666620457272300224521000000100000037172184119237622018392403049906468278135355393495383923061,
100000037883156991769131975041797864415173466725114036103196973543000009999999818860156687250101122538744542881377091137956937493982416800001000004895596923535970224756443825754351820524858675251691129282590000100000018580432831509612726034941579328414014524715329057313949775000010000000789688141522970327662800431053758272753201114850640806029100000999999640525433805954520324403553349132730529337987067840411090730000100000713796713277696617432107880380952425145388304324500618561981000009999998351765775689331559960696663758237285612278569650474831725800001000000071376797768161236605664306580673158640741191404428462179570000100000457462731922323924504715661283365518337063009884792329799410000010000000081577950064837720279054813806545161962936511291972354206700000999999839838562314249989247987589001717979636243798022044949747050000099999928736971702826689887023406157371206051009660361388165217647000010000031094980069114013474314358892857566886424272358357033895212900001000000127668825327094232575583403651844577714720516831188330238570000100000041436340353258205962483783541852336995915727468446948013479,
100000045585983289253574995821457218646753276249750297338905406482000010000004172425722319210155484426907372760940556269036224562203089200001000008388723787768060060147437311290337254278314349359254552790520000099999997442335331717029755710469692364999989999791967842777831335000009999999956528601764210722179045126939143502159039671572981703404300001000005811677792147731933752754841396400042948213335992514912344740000099999999001558658174685189910127954960209593468960566589095634199000009999999506344452374847336793887567693647548454384119396744889903900001000000018389546676453196058911909448443443749933380095468198261300000100000785764333683625773070332296084663699085474077214959178494047000010000000118549972582491537934283444245523319494767598613918029650700001000000040043657012358328562943442885187720158337663378426132277990000100001122283876290133188424600693183003549963859939546344108519416000010000000023676048371682229780963753436649400051675412239633776532300001000000042945748066442238697217720463791411581907941509081911699310000100000012549967262012200736073691574345441861682008260901654958974,
99999997514184701559118982660752793091115817638864366591650229996000009999999805690235682556669531925102108123255023446307696612696486800000999998656069222884820423401754062559825650874681867767281561979990000099999990709039071434320326359659217756614506505638089849108733717000010000005117077817871568926698468654017425565011289774892846431504000000999999974277991343342573068298923171189296098699863651530137143020000100000012770950564341508575162596943016203348652316996613664361622000010000000683665930972279671139163655281178961821492225711023839185300001000000002170275313439869487602863160743466053704030184489946629880000099999874371010967319724500554160593661537209706914734133184411558000010000000057598344922771030137246380549899751989149063365142965268900000999999200913274822652700349270375475999526138848919494622684073020000099999994614433393884704804279995242208906725359874570400381949351000010000000475187777858990401141984654233873915435714455753821530828700000999999942663319734173985103502322334476228159025836640030460504680000100000002481688229839098493768569581728957411376412441093785064461,
99999999655588042919920389711445859470638888814398311867860444312000009999998849373980868472742553682997899515371468678045866246807438300000999993738431270342410737622407151935461749984153481445086465892280000100000608906155778837495083953776338381930921372558254501995287774000009999999812975531703330578488553868117770192109047456103024193927200001000000207493675697188498974433959091900525246668833283029083893220000099999989205422908883618803178776208394609693241437198317791881685000010000000636939228081197350277000128184032022286262952063508569695000000999999973380471579893885177339668949063883971841859999465548286610000099999413854458219168412571784459421914961859161757208665322122556000009999999820533994855518578235712800710826791200807839333998387451600001000000060384740091846128413396135914750878811698949754456080551930000100000039568141198004214657456158452178568586408162576537015410905000009999999401756364847318490231000654947690622600874200223631156539800000999999958409853616264823465765294592884642503410078878352472819920000099999981654972435189735106280871921700136813061442124605756371483,
99999994685044224404924267944298588096991248006282825281167734416000009999999432372860495974649680268136018164588120283920546796074070400000999998565390994927952998180708491680625020376745574737874764803350000100000009904802675486262738408871407216366786755226944713630055505000010000000587032139790538189266912489813730663213360854370936173025500000999999627628258227753996501238327347765405984974348815815141728620000099999995299559160908340168615613511115784245874265796116681712735000009999999168055441852956221373321218448332694252030701490890864076500001000000041319352179821060746227524228470578523359563670049766930530000099999847342810978274273919702121136594238217070414690306116114455000009999999985405309951825643753872867702494077181721634889254224683600000999999860508259779547921249264494790256180439462523908623891852690000099999928129082644178200817703340210375880826145050737213620274107000009999999765276635162786365881629206095320674263065490922636456461400001000000049969516716732665125272374432546532124689062946906697298690000100000029497775960222882466422977045306079885512878557922114093165,
100000025642672182548596580103266728112192291087570887956878037864000009999997036721661411460575882497399222204357078595483010964702942400001000009906621470957603442397071003570137679527456279694530177703920000100000005248743919749498167503815512505210514659879908393303914643000010000000240917416728257723716859348716851140983063137945502175600400000999999198950008739113965401406424843170434615768549529363852625190000100000006639044709325572117988990977116674554123333875101808418477000010000000064969392727392237967919822581459231105460870922688602278500000999998871025793285463181106919724935138921887670637430734285907850000100000927113300247067859311901300746959947346727312776013230867882000010000000058363528681703880166213827952693047464473650202795242836700000999999980937672187488044807507504251188218359444157385887773804270000099999840699868616542291201385936076614683800440867331129190122807000010000000284608392101890722076003458145043494215120484788269362622100001000000003067334625650823257988976160550016571106580851525968179960000099999168125275291758071031582736315556720856910551715187020454977,
100000023775313053779947529091777964365690616452365162262971960813000009999998894632771354987269726772518412143153564051019413568533883600001000004719982552475535125770303439400192367301568843522094194381130000099999977946566126272551384818644450822667990789024988490387700141000010000000690896015834328900912286610665136664423379196321945357799800000999999615468895664030757500560058053218476732066680562210883787810000100000029475258674101594039762445275827646747623202147162296348300000010000030612890481393118627289146667134690117429977594778305330894100001000000051562230210854058089300621111599063331843075911191642545530000100000441832286584821071479962270232148668895391131906694849932584000010000000167650800469893086679462901341427178658151601045037696386400000999999882701347266055294574451129759170588362601216018917544673110000099999922388822209670482117408305841887522191221199854110227615507000010000001205056672734176418177016761608801507591123189064311020872300000999997885915818876535341807796850992181540946150502108010197245780000100000035197844910640842811123982259530574233970837511219498325177,
99999988864706052605851404133498365697349598225726232624999237145000010000000274229950197031127151307704133119952738674306024175547361800000999998431925579355000429970378670982042663657715654481506924529020000099999994872948306481141322066887946927818470454682038706226179432000010000000030582702410362139153746620033157081498699792586317466372900000999999939524941327099436499374465242382337946797097189300082908640000099999827247732791408169465553447432149010850616646736098766605221000010000000369695043484549257813417752317703897902894326306577734733100000999999987005455983765319935211879416400485696110608728223914535410000099999854333614999005497944393481306720543717569447386004793677034000010000000016153706869159178448750069162929756885115124570297736823300001000000008316200443347419264851303345508926732928949960299172749540000099999986744389430039515278333978579051980732592450604655909642587000009999990979468519103991628437390171269679658153971942610163543681900000999999957865224172036114129013434793728478122908459496796417062100000100000001118161723646386117841115549343169062211661633983879502754,
99999939916147870622565514127095997104408189880080607041568401894000009999994698749361224635944420701634896488313532587732616261617532200000999989169584591661446413144392332075070653084114026296013102241830000099999990597719124973066485516576143559158171492562764474048556306000009999999964600466059745139069217673601868244369286241823320156697300000999992140621669704903724386128393267311764888389001658785785834240000100000018160315793491880810026831140172881222061931208193081603251000010000001409633049410900048701611076547843864382600010551701218559700000999999963797738159468223276250903453205365876710488388092332402540000099998985935683495396675064156447677554236901191510141163990816976000009999999953397534441165608785279535260767188536666279909318173872500001000000014192446717181276236195314959588955100883905506779043769400000099998463998498708215610673284429220081440070380041629908428743277000010000000609735478659239450292862778615931176796942605290880780157200000999999878063804380783121451219649736575617938187847245848055688180000099999985859085837871220909604351408140603611126949673054297091397,
99999979143600984887504578741816321890854571374405488005105909961000009999997976766976721160104946880939659848626761672378843827016187500000999991134101546990466322987816622504345250601940292780957415279060000100000018846571988608180973352138759336588476357716438361549603171000010000020825476709890684160720544436240524941061866532451889560139500001000000265343074883914513607465670291557292255442283532685257584960000099999993772370544163296866596272256688247492561253151110826281135000009999998957086323326523504614356594444553049610674097837355733007000000999999945947103118967422127231003010104748092008001848635894598350000099999169481248748449770854486015582975925072638117447749743609497000009999999848347256558204285357176394993928709913549969864208571900200000999994736279552249065856102202136670913661747111084784252902527590000100000051500476598441600235147167580284567636906930627764557099363000009999999554793655167316733611308073110533926160566411767930407759000001000000043546652744751796020631846401946704803143978415487783961990000099999967821101109462173416659124402520671937509979591231229163190,
99999995938161998748810919952182151550272354411965391635741408591000009999999348111974303341418663122930635511548107548668500752019698000000999997683784845725593389548192409240916029738826164012150581719070000100000138073337078332024219100385710739411722011578620042388762395000010000000238451479781472085401716994712143841905357602908279777171600000999999820726622694418751873368906947847290643526548017572336806560000099999979194887118700390331449094875937525372428918909850853317429000009999999974278820541230752619992036407091608059508040962317660194800001000000013197621077875874383692835724312924998185853130808138127400000099999782804007077791718097759900257270505143684948857148413051046000009999998276611801238685759075196626958635291144959391807802895583600000999999952296378306033374486104801976463404008717085694615025481620000099999964967722862505203315768311524096616070872323058067142698792000009999999114224724415599493272367527597323634425493200571847898867000000999999994561897697519367829076510170293947277349518568427963649940000100000012049838030594673543970481074985774727528010424195264602839,
100000091262344651939672849291094788001415306101523602617432899783000010000003086115745734282840835216867713762293636145101860360684398800001000023274223444184104555573123908342815987775460261683940822016690000099999801801993565422888817796955975311475743573607937881727469351000009999991127087518370087861960329219667034138810836157388628233649400001000004353793766785839539947052149804559296262945724115862539258460000100000219985384131347427474371462785688690865881113852784985414321000010000019128285374795216833820868198881284993794813162254827170085600000999999505097817224013413597064740073432264204833151722527450689730000100002177830178597490417499074070952324994067502596111355611759229000010000000675657563063847135212137040873619037074366807445062050953100001000002302755993356241004785153587125215568873043165316255819857900000100000841711373201812385616598594629705837850045672160746047997020000010000009605459843924490807794742188897230889999435695058763125905200000999998797086886105739337538476372976749452183260555223951672931560000099999636380694736090121435268467184277040210535581657502718123500,
100000121880411551984519995742660434679810331833987685223241519433000010000002728264945599796754797452135741362682142449510673986222832000001000030010876035582090821709050750808418005390297464700181636237250000099999870477325850966662944656820932950088476814604760368264250734000009999986986640885389369933562945572252650187337610279061121164266600001000008554208860096497230846292855934250875126789739598056375370760000100000031510421846060633764406892022144589712074829709848920960034000010000015962652398190700269659026757918545769802685741270920771873100000999999298805828679937426635585669333788826604125823008994510531160000100002800011626347805677819504806301235782088935201991416841443491000009999999243787273543114907902890808426037471739285915247687708617400001000002719088940939245703204462082177450750570388129655815679582630000100001685989961211722977686293879821104189087291519360526164794282000010000002686928842221487550974062508725776220868491408040121112164700000999999240877718370926674934086631119812214602936534779614822460810000099999335164199050219499386095039194932596776068467025613832918716]

opaque power16 {X : Op} (h : Approx b8 X 12584000000338404000000584408000000310458000595046047) :
    Approx b16 (X^2) 276848000165801944008529808848129232477836416437629658 :=
  square_step (m:=11*D) empty_eq h (by decide +kernel)


end
end Metronome.Certified.HalfStep.Concrete.Rows
end

/- Power32 -/
section
namespace Metronome.Certified.HalfStep.Concrete.Rows
open ReturnPower
noncomputable section
def b32 : Pack := ![100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000,
99999997351993569225516960429463323136374861637062249353540049101000010000000693030491459037084965344741246786976941406952112502643870500001000002689973522277404369251777938099446576319085942584993602801400000099999663591986228320488630651001167590036535874977415888999642897000010000000587649401851471182967844105306019096561296975811370504688500000999999705523765012093507643705368125383850301859705068048226399690000100000018750912673706643448984728256426717769384887622702154025007000009999998478461184075201394104464948323469027400258269949775298396000001000000037733789027025821049022330303954105835345680241103808086600000100000251326318672911958913657776839072206859821368788112761908964000010000000906105882784434441831438076101530215463800884925171174754600000999999844493465087227771697765551942798032686227239775143597350400000099999943119352336262856975688773099135293314448839698761839207613000010000000834886918126155476643635609349425109318695257363890812735300001000000098191693138454544656833641485271360040106646727384380395020000100000027543009679546635022196436104541618782128622898952586488169,
100000004780214978120652784465529083317088567416633986964210725074000009999998388035848214371615388293551811868986538195485265243178660700001000000542105060447206893290651543586722010133929700817192288629030000100000221358593339982978711829721315107400368876216365480268926894000010000000105386395703094958799628067875404536872376997268411064863700000999999733888347774728490595640470903022422302614689788552211853500000099999944055804773137884803509144605248659703736094375098319581639000010000000112958588193540910930552929514944834682264676817405704315500000999999582837541072377960127439562912543557447285464502613622021140000100000050288846641038553670486193075938657543937452484077427262685000009999999398444297830183381267648545767421589464504331743104136576700000999999980992109131605117530494714642577512748104087209979915084580000099999947499759253313457787125834993329939426323720700426064173857000009999997604575916259210368212226060922841436079262696814367815169300000999999995591590309328296900333791671385386829692641749692236414420000099999705980398877320488075470555899507739471127540460597653163004,
100000020518214154978014954894555720287805071144646189781997119001000009999997899279174667163244872971087462872405167034815446221778325400001000000537459403975400394044948285846676202945553834518590656760900000100000330342662875807964563619785756976337954298382254094524268922000010000000643511051034301675016242616141916952761520444873056690115200000999999813150353277969818249528316086878988377491951425673494722360000099999957770789226747983796247280259641462318741982972850533553350000010000031867268418455054913077511394157306620266968813401793373286100001000000043781466185463041635414174961308158286873709587855133599720000100000049378714525879451028451036564835651497106791742539866650944000009999999128010387960875345129957564908275149354618481957695477364000000999999874333746363558424669814146920532695605359151458698382559720000099999962092463424883776351008664230029214410064336881319787722181000009999998177817724417603898696616336303517497983510173472259386894500000999997913428940610029853490282148218050397377162529495635742668260000100000022548112288558668862332840128274613810729534148109349959918,
100000041773604490292729094223559578607550430931195924511546447969000009999998798473627306074539597563188941230830989204213054763390453200001000000042312960830431018135160869602561227182062710027783797303220000100000598031202693627339690060214186352971640634080123945453321007000009999999949293117208171481606794862396273003755363924276153439312100001000000175355065060356317476026310032160729844413031344842857507490000100000685206203173833971533406483228184143046183104146148032366085000010000000337129673048299063873268138258729546028290992995471465471400001000000017739056675728306152547202937124762393012543320775683243670000100000002894318495326570503711571438327279414409077650036799554618000009999998507923045191356733254324207574837503450217413804218167543800001000000064112246024069737091618898297502554374827286191060114307200000100000031767393468525429785410071672508982897875206768614109209200000010000028959054557303984008304114657975113862922806713254057255447000000999999999118699643983112979741310096185577550337053999790530041330000100000002607740277846414082148507323161133722965733595425356123723,
99999994054466426881596225421443601870072356399513508623339827055000009999999589368913104485670920988996776175746871629184901493207226300000999999983004217808556599040598183712291467076177110014841358246470000099999904814593185675537211156052320159649371010644988766018137186000009999999857456092361573720247177769315865377400776833073805279984700000999999088798776037441814495141958683331809569558078495852141533680000100000001821087049175814692748645485385745934385320364743271220298000010000000517083359694924169004611159508313814921832142532903065922500000999999991958820508414502980049151587871782383309273186910028804150000099999998430480692512905205500920591919043313577588750064278935511000010000000246652565684401425033648356719927814508153937349378169097100001000000033292605321770670260107194694847972314178247754826695146540000099999823058282172069277751706658403119389333571533145674047042040000010000000079279343479859843369686104348239829679046310886846707705000000999999963832381570262131397039654611380906481587100194163946787260000099999995050714741845094598569245375010556078768192455945143205359,
99999990481285293349651121121149381837361301889583151902397893456000009999999849946274631743886529850841711709076873685789969691146874600000999999695285110923220053678176416150973873954844990790139082552840000099999571139505745062296175848166766876443604558306982948472362050000010000012754352395049494830717775353848097357156605280142402457578700001000000135821609455895762414746060872055970290188882201746911431760000100000037528628126866212175264225930857520144311743776070470250252000009999998222744446083552848121650104803303996174209063598727523613500000999999973098040706052755272514162476628013692544854932709794886410000099999971416233744945386354731829160665147092378808443510676827228000010000001088190761800670152365753585845886801028948007136255204228900000999996760950248415740179880757049310799014353030162116426861334390000100000026855125325218642099592963745351586972224500604872175503832000010000001560597105796333662009647261486618158591565434378003003948800001000000105420612992648146422411386749456648100285569038905816883690000099999982874342833300314041458852097189297201933900560265944747398,
99999995506355727159545277993789776582061965095314510868137841930000010000000163943363517287045873888849119473076317249779132608224912700001000000292996112017961643575590328158919808100507172548487041441980000099999888251162104595431311529760740283952268254955720498534066989000010000000261369901413803681398948220031899414339500813587956420958600000999999835401896012461770075747971677534268657461162284899366473490000099999958100112578990968688418535205082423973256456484846621824731000009999999596606076209048275263893083699005351330554588304095445541600001000000014320116156890307524316339886663235367483460958358826807870000100000027466211494233769136856057518924474708633587499843984905082000010000000263205149698301032950865828617060852057970224448897053560300000999999928157006543950819301724324801660884379318874903673628971300000099999968314353836989154278451441225719902780058777151123612533485000009999998236394007699630382629580866892477203116538983460838174740400001000000024188191420913055325619099826341697389246946761970296341410000100000010984054007020632972568115854571832451753153649262240937483,
99999991415515875573626783265597952000897258040858609694535240352000009999998292024732486825045231746892116383350855495447700073908699000000999991443729817548111670780228729613241324803089739007085790755610000100000700179289979891067553943023865616095056401358510836454529666000009999999917131724309419850911972048436748390838017962142540361438600001000000176421009637180287395970183403630245250975426948406833531860000099999864509111658150803133090024925117914238053204754198699533314000010000001019611562541707955187308019797870618000848364201292107185800000999999969604308722471948901645398530401488446482670459799468327540000099999200568997105679048591375075158903116424191956739128373669343000009999998074079264857273782826185539586957996167016338592540958751000001000000021318934887445758547291508085397898119135100012198519206120000100000034385459204006263896508160397996865334671007127865693406911000009999994153683554109936701100481959781460205679814575992398130963300000999999930669401961725006196157835526664829528145963089630446800200000099999978278095770975518295780575718905969892560955194827171214008,
100000008506209406030921149569328283943403319714001825650342043337000009999998120542744727821600450949538500835461974237873527961735369300001000000510922539649978898391783323617743713056838545034730025181720000100000328033152205303799549473117427894052164834537366967800009881000009999999235362930771237705813275982333571889637445217850316287859300000999999794447462169364976297058230992604217664520414582028333090530000099999943113837037737341406020246186374350247886376350697606158532000010000002256314596389594119482319683011074190858054079096480891351100000999999547146385468100581371775027763396680877046136069508852563980000100000047296000692093137322488682203846034476858401567446552232866000009999999121533808702412958629372876447096514727486336492336093698800001000000208065700550776919361197248484098108094093583728939177782730000099999958961764491711264275707302983263298368348595457680578504921000009999997556592876107338573490710509139847880275835566141915351586300000999999856243448296638818003117124353828691444165224174485933875230000099999682529108352611048297825963959452337276978446115089832996046,
99999993649698699058214278269743755751506799194398910536168705200000010000000576354212703118781627688595346402848544266050919177458731300000999999956013685781055160878413149435161129535967402662989101961160000099999892490451302056256083166448053467236774532894074055402891284000009999999798208115718481943003255211934138392792221508365176258576300001000000020618212584229013080368920779547695318171456519424540052590000099999992876601652812379884075256405079668662942398449748218498781000009999991893805654325149712535399223305855513223240840309412391536100000999999986880511831605336438945529381442528524224459086222204551640000099999996150568070922321609231324490920688780977443417847338882833000010000000284490050023443880747431588508544360796634216136511813047300001000000040574675200967658421997259612219963093693843691837167874660000100000004451067053260888792792596632248686227581434018574613137582000009999999706921981901339335670405187104696173854871851888661295218900001000000526662722738425949919697233520842917135398434635516213138190000099999993311094837385307492262923166572313358576331573644175537976,
99999944529172989946885863509738615536423247012440638327199991435000010000001560383642495974066324788812747983400461089085480836352525200000999999941895886276472529392149973021814735842264366154858152345220000099999226057923909260270160772942741895930684550537588285961912276000009999999756949430612039554696553763055260587546809309199491835912600000999999827470502581388280358604610125596847522418838527568267485770000099999060213390609921801637350813205432366225007075874079574613769000010000000419221602932759873318947381615171608507778355265237201999200000999999962344325888984351843139257886709685026009412431931157603330000099999996006456681180901770387496159220995238444391638507516032454000010000001926509936594202246164675565762404126458949779699658856067800000999999994329821230899441175718607168859117803051008424855253528680000099999969466898107060345161280026564978582336557498847041945683241000009999960263205149201154639513840294584007462757989348208853408009300000999999943903595386906519712083068353922101197810618913152373110550000099999986869694936881890191950263519572233958755606225215830705169,
99999963726980694081078238299998266919211256605169260520161060064000009999998123653496163756402630483543217033008112482567705777774052800000999999371568870238337261348159573169764940947744166881568311865700000099999379222560943056931333463996003043781347435015747888684097902000010000000826637829183926574432310943661056585330290286810577790661500000999995023853915950823270100668025741791868296579556677531539479190000100000058373271633596894918093317651376270133838598191434081046404000009999998906357347730334904462379358832436182674427355211288543338900001000000032901212117128925849259473970256165020349832964191046448840000099999941490122355505436394295637465410360865001179714542035251207000010000001606935501444508395840568853261790782909356469549337158418500000999999766113533652411029287251536782876854475618498233841148818650000099999035256110495114552855345395368645950481235600196637040126994000010000002487642766506440571112956576710018664965658601878002086030300001000000058781201518288273701130839902219466296390401768483301574620000100000026887179375737987682268361252564919064569604045160253213810,
99999994935365786354541406499200726718149369285963845051538127879000010000000098767329941119737887484677249341053093444577780391614923000001000000084541510064750476920122255349340358088429732348662759872780000099999840093114221031109535552044193303048802536779520957257894507000010000002833988802178368718851095013797403333602576640958345150785500000999999948857941288891460881288289139811671242644407313351042767200000099999982163259299183097304937439979328348846996921936126936088977000009999998683091439831107222389893189237486002476622327642498295677100000999999997322531317621777731364623020538442993900268017546310101860000100000007949902628973107948554752030511767891759271504046173527884000010000000408230690332175449978507204928838939916186343261208618310200000999999268087856229576830646623156260321219780630326555456894190530000099999990358793005467838802534667571065187549546804870996301198377000009999999244867009618596632844888328862139748566500841158766279916400001000000082877066156269674747120207923337181327785173513153744094460000099999999282530130619795680800252147208364540170496885088596874796,
100000064577684881701895667771603821129044897466692305081130481411000009999997137186565919024603951024685914021840196672221620047071320700000999996392519884624044411599691869581197911476697863647003517989380000100001633869407128369429671542846730770325819485588459544180088644000009999995410074953213789915800730607433756204024560295444816938550600001000002342242592758037572470744974986202365172382177811248120818640000100000472510386535413529580791478115769616648370468795976588026594000010000011942518336910115769038426930702653654319376318797176544760000000999999715208515423890055973381950255482088382926921558818094895360000099999661394121977701077772635204406677853842927099464519331160171000009999995742579722326773312565188009407214747664837240408830984449900001000001243896349669258777341392698097803288479195712193376149158630000100000450815045734532346344786139293326393183876398577795216856922000010000019875748914128408107263238691575431913827840557147304797887700000999999247963268524507972083797712878057015363985435735943797210890000099999785830062909292749989826374388704667225374575259789542794048,
100000088241698068847463908431262935088216497040109974044533342253000009999996712639917160582296400153009907951437009047421076523872572100000999993849507756845113245470244794151906574051752365128840305070700000100002121388289326539943178766144426984359323855808273503311945260000009999996955201003857566352647950804053137399836249515045409831416900001000002988466522069511394588306802635629688011414671745067384799680000100000974753456582305942075576092477505650464421434505541205301067000010000003484259349910972727220334077366795033832559020715226605380000000999999780439471112010502316415050560564094754885310731793714515890000099999423023257637192020367142203773910333447068260748092043537462000009999994482577540915117729431405538984284982184644392626054668550900001000000870570847532955338737916890266765064470107370325688969349550000100000575548208338780119151014914711233759408353706830573492168490000010000041112203252088754422177135023580962419800806030239532562413300000999999819299560647656364362743091846180717168846957383440170390830000099999824276087386794841744223531365783396908202295369976219516517]

opaque power32 {X : Op} (h : Approx b16 X 276848000165801944008529808848129232477836416437629658) :
    Approx b32 (X^2) 6090656080292457963991529011896048791493818445686177567 :=
  square_step (m:=11*D) empty_eq h (by decide +kernel)


end
end Metronome.Certified.HalfStep.Concrete.Rows
end

/- Power64 -/
section
namespace Metronome.Certified.HalfStep.Concrete.Rows
open ReturnPower
noncomputable section
def b64 : Pack := ![100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000,
100000006939261824026867194136816174616733967316383408357613562738000010000000720301427339193153658392125058206387561324992090587572326700001000000290236347007408304750423688426124261430265691171827476790280000100000027027881327766628148916125420467456338191584339914635976503000010000003627972566753812744079448704522030539433754771888482354887100001000001688463686904054645596431748578345516477130392249230491364360000099999972694208012006421895094136086347431680808651723619673845546000009999998079791518073750433518241417608832103761685966563868280640600000999999966296871347312759949385590022521854185037199416954488811080000100000027082810449191792202771717772451056550729124642817210978752000009999999923503188078465413485918022956214019380373384552572188923500000999999080900530557895819238825637526785372368855839732363244296430000100000327643075140410435698779733546484039892761127517453782715150000009999998834939384557796480327757011595747494502672466647019127592200001000000126191708376831349732654145214171674984510404470111931624440000099999976425533273691576488169481442297603639068510981429644414010,
99999989176489919299809353488069687670425090359481863616413236686000009999999848929539210446852909356551111893498399881261023994714927200000999999787173158276704900954971832674793939627760158952995245639760000099999782238396178858505773059427629028199493441220010792913059610000010000001038729848805043031919663660888057284616748713635434267558200000999998918371292119093490226474770006416643734192509079381299603180000100000017096544686278088177987948362759110534601196590624831398739000009999997850376276681507136709055323527697405012102450345353936671300001000000042030688468232120660660932893223115289941874891781671327760000099999980241590775125336843647912873560795906780030252265459969062000010000000566408581317290241474900789472704036292485045566174872361500000999999726866732244551199960797034792646310857286011414098630164330000099999790540501676698708307788475548838819601065039836690720432129000010000000731079891381350792384804150239746224882066107351667975150300001000000136772590545282527408941765147070507881574543954737440657070000100000030977902945816301674282872113060502286071896885013559979933,
99999983590900654839419744966066028524335212635333257440030302755000009999998888903459050616297139276213988362503013241549285269822034900000999996393073480434569890770042549986990783279659163144731890242130000100000027131117068035303082156242304708607512075154009377006217545000010000000951311939177951600209894945159155599907154511521679163347600000999998514042001637061016675892062615308981309580385741463224077460000099999973459849734264621332814989110799916884265705320361381225086000009999998781499879436559603816224838099961956910625800797630792644400001000000018292547195099302539032556597574543982308517039113824931160000099999663122662871296174058311881182203057827815411652534520948731000009999999885885562710857952964949504277798835566989493938023773744300000999999748551437385487220934426366858177174890520267962585492761000000099999712128915984865338511263414343262538524785302057132332327002000009999998840339885849295236546926553437614821282007951490124688650000001000000074064673574289092872310311211067127216872638135896720948850000100000014230466201656061649160685103819784208800204152737766699219,
99999989270125955654568012406706041613465083683227055039844373983000009999996955793428922523160432926952962188057763095148572700234658900000999999905440389391866949617083638081758537726468301140439695961010000100000001145832018108943951427227530249622352762246136847589380519000009999999996765233900965982465817313395732938694166605605130787465400000999996912635261221061855110523197655823761747294566222830468884930000100000017647343854646439370757136588632938865046138957480601787757000010000001783344770034036201814820118687123561819647490703182496178900000999999584065533704356424254854545296934937279862704706732834096390000099999990773488476603207569026200775518409930524324056548196668700000009999999967369438425311578230530398032477418995541974395648239571800001000000002736064022649013111329168814819667123300908853366188789720000099999400190632699882366640965795220650425831357751300334059644051000010000000718364751877754536964349491880407445013594835970406415763300000999999880830024004617321284008202208100287313332187960842939556310000099999709221187016074644217592627557742634725009516125246586143899,
99999999826064438827654852182486771186857119643362912983222690879000010000000505748971415502926332137657779048172883354052883589751023600000999999967776824411265543796557116073241282123656925287506556752250000100000000616133943825381697275517971228817448200304325481137545015000009999999833708388008172557664404557802746467007873507740635107817100001000000477433575361040483353448525583072084923461020011056531773610000099999997543276976755517803596617748204120813828558771517170542503000009999995156457554187373817993703470443689360908693384899582968350100000999999991470917119405827495640576186155571570059426602769862804790000099999997107757357758126264243764488532103901631307401610422571620000010000000000666951296002186509270538056355504792291132097420716652200001000000038242790985815360891138900837341825956959827363132649892380000100000092837992803837975243859658360460110886162412856419058755843000009999999900191769082691980686508378166061904845493792359569262087700001000000318462372974165728281207822298185900660502341270872838089170000099999994996026721575244559305964295357158518089673446279280754925,
99999995370638275693013908516749441026113269362242178772812345103000010000001318229663625700993095448743819250041238337971808317381252700001000000539406733357636477227650417960682391588760396801860541579670000099999974747564810250364181896044351675827972026353626668463387083000009999999208762226124088043501767673040580217562852647568824845557200001000001988666658650483472104829152287254481775983267623602416703370000099999621143482126373076703905989392618984134615713767645013326612000010000001257823982326574510373184283918272705316305656776754712186200000999999957013623209240480230992724744232959011694471539766047819560000100000050820703129745623566036163867426513513753528845260040139400000010000000039064903982889803322768617479953848051306146306168551788000001000000186774060827745004535194149397555879469997513200306763456440000100000386559880376755712295136738678008060356283233567064221679431000009999983978554615634556749399036645168789900473137521045928459085700000999999912694566583924446597535421906589851554146883127714423618850000099999973060200551654131341805056654754337584748379268002988301190,
100000001927697656872226878792141629203405036484844891575595570959000010000000403215220778128398475933203764927011804030808479879162862300001000000079725099793713130990829118543690725395465750805821045159210000100000009338615206768393123034157329348360290850064101826805092263000010000000361724896153809751772139356101225731280013836711301779372300001000000561839584896346419324449462006394622881488666523385190373970000099999988362600488465854261971836523435788280832494817625659568002000009999999057559438152277991173392713065640841876467177331689698499100001000000021173396157526981083936321806988747617193160078250217386930000100000007490767022020526367504903728690037728594853168305350772518000009999999977195201214875660529473656420924655424257331668494042274800000999999907833068392374992073239037299746299399628157102964488802320000100000109094744222417286926771613169604619930339824010573371956965000009999999509149861610602228228852086234732341657525472376802719529100001000000062197181433469290608229932630692404432953191835135974540580000100000014929397790002378601250616677616798575923186618645362466831,
99999984040431459188305505198375120055615991691494788235827750895000009999999066946772214540848081471140992305809368946418187764539901000000999999656132622023921885320067935143172073631399374393200657016770000099999964528474678976645490545830260577853221400769861017890321174000009999988175397908306986870444445191027319266577280850220695707961700000999996445078346621583847716436821943542471802554359396147567766700000100000019914551687796152549169748563820127183498479885843131441824000010000002200974191571675002409910551056317477475579032384725400788600001000000140211904175506475800581843176420107814155514333969573043480000099999968161991309560361792861109715732908665783171042070000111773000010000000118977707858067118584607761891911354484419130975779089678200001000002993488346730557146364712841102654857187350333250891792629200000099999310392917179371386693631589530467214527219294725542897150528000010000000884297403532166392047909837504380086161643601531183223574900000999999856923976964006730551097703096433254698796101902559370243340000100000098823969450600192402080485099992212215890729159360045435893,
99999987010409423613133535894388774901974025534313028257613419868000009999999539704598900727009283400187282892885683443965329812087615600000999999492261591519303211685430709094663389210722904736448055841560000099999764724010749709307960773066222911086969341662934204165632439000010000001078118679012761776625560794853098264290178499142203195963000000999998406948640299705316399321925843479733273936597407147352097070000100000045902789082933534316839250166951653903883826168559763685355000009999998085239844190327572736402386550137457268908752006274372534600001000000046146378969717027913570650175780173780236266512268819073750000099999952660698670716186516732838407434750559652012436624446574443000010000000610802225289812815784656132183463905776426138912676579263900000999999716721396314956813792624888621440415682101880345052001392720000099999691291143092610642771328168316263530021961697024550277718236000010000001947376731238339394920072308815564384570879168001933425328000001000000120845708147001059031179233536265032092951917389902922830000000100000033774351086883970529610826687585518831447877975075964808774,
100000004600907749043119777366479430862608036200616363421372822793000010000000381738408384920464694925203616534249097959283622076449230600001000000918817308393603717992471148946944138285785439495530722315920000099999992691221230401584742173787748250015252262267192052318480338000009999999887236277788955409380978573117783914196391366982600888888900001000000499535587913581652986353767396952790536493556547512491748580000100000007265657091524921595274003230425235600849410538280514560077000010000000125379046766036148647474697697198114301670793063503092252400001000000005504830084404868458754013292022000059101817151137277576310000100000085824551289321058209628225745302886662480302796439200257500000010000000030734858994682830370765015799605349897926659471798938859600001000000031114125441011848310437109267577578475023333100716841711320000100000096833897988526943165217255927267176809104504059426780282173000010000000317169028232291111671354559567897333103746594630276912168400000999999993325041890895027670840010970528400722274940193190332135710000100000003489717420293630943409516871159927417014129338556303913549,
100000013835409286188252116652938552831332748966567046847355992634000010000004028232671993302243952958528942693274909817358924996721830200001000000008479570814872875866187597618950290918022923459995778883400000099999991384991079954126955063771223197410619853179162647713484438000010000000043902456499786779316459631901769108343861442235052596824400001000004011824805557668178303788040386879829102658241021782225644190000099999986597702564249040981135960284838244135767549228781185249838000009999997878828898464170933133048372837683041206223184235884343651800001000000572170570839172118545125895342796582609977475900842837888710000100000001313610226505247893717503218048840348426249390063421494565000010000000062324654037135813050032351914346396666831055642024941992400000999999986324611730535320471496700249970809585692753599834078644650000100000779452652063030616738251162743857915189139833951182383414308000009999999470449391094318000262750583174916186989627212176057950911800001000000141875910569100264750229558231983795159506565168832529579490000100000399933073291494955771864106282498400834757516594159849330210,
100000001493247045730269215660437149934256979052735677027865324331000010000002988064933595462878723096315764006201775802048438379079275300001000000348712947380345605450214959231322380002131137432739785185330000100000040440296508763167810101383012809161318119275634985839296825000009999998198741788628121954039686206327641569548212382794758704378700001000003059008544242859946268826697959748587532895109360479233750590000099999935726621556054710865010150713086382259871659936510198071816000009999973922181129259615495382238269647959622999430445763062409969300000999999921850200951485830108562600919501835610983807671490598346570000100000033250790103951204150815260963543370412165774860451202908440000009999999908621904360541481961686970201257374740979010474164731017700001000000436108280371660191075579157956076515994561312650658262902360000100000594591315854980827494943921235181285289314384264994147230733000009999997307754645568737384673900908418112443862766117560230936794600001000001715620032666144310842094214542234639738836329512479057198390000099999950664668822649400258449289322880867069381658266408203849882,
100000000384059320833769475596368090273124542046734046291117889355000010000000535184474957268602878329024978713613692728567317490649917400001000000238286644194723072272141863895473595829655618231902813414450000099999997145825017886748860201652185783415310440699565939663193452000010000000013860751138565123279391912462067831077603734671711274548400001000000764753719337041272604171654444040649371214880904692236547390000099999913397695033559182711640392665589058311677363350147135647288000009999999800274219489042466588933089279248144694623535046953807581500001000000004516480822776844521464439958045148209648160742659993839350000100000022376027809021561204707523794308607259470733297713641858454000010000000003657193936432244103356427294619993360896222981836707262100000999999993450516453820540253068771871991706763102320427531349398500000100000148574160296259503252175342076566456955051279433698664832115000009999996339402904414286613080710702031868610654624060248467240668700001000000012380093100007892031528326448685306542876562549423935420770000100000003864697284876866046602021499877790270705618170024469000763,
99999969663690243029221062913460112439060888198862304669374246688000009999994334289031024136128935454834941395558611794702464030491636400000999998109331826307679376096491797997914376641340477399961551862490000099999827654425733934727937203198647352303301350418472666471231305000009999995796209528493622160608633934697758483762463308008437704984100000999991855025435494179121910293257217630159480887639645569419893520000100000191709651751657855777520483023221433712011369218090724119981000010000012977625572569192291818271298158700478254203262967492596301800000999999774979630707411203552829931932763642868194327239456247727160000099999822804300632837229659397035814043541683604116704030831575793000010000000424079429151913198478283228216879187699160985669202508732000001000001069757248133414263309780231691610752396405238317989937764400000099998418680881992200182063610463795190844229482800515487986047950000010000008085599281974260911276785793072869258592007076358562213060200000999999141856025023485187371257090708698561548168014319777414752940000099999841082153622618177272003984493509447008516167753120751858423,
99999962990888254085244652429005561143470522809601042162633345193000009999992112765369952246335054134242668849909848191210334561274140100000999999036841140369379016045510101234674815439228020650949338764390000099999844931132567988691353004812764506223622342834966045490935739000009999992133488386420029163323584972022196411279777950169782077476400000999989258189638740026137069582443775788655673770049949783739219500000100000162773322648552758117963856845209416223288882599401804525957000010000017654584311500060965224604284342147162960417154191762536727800000999999486384065677706080249669821363279640323509841091083827309130000099999909205825090854261248632423642979429224464366647831314156784000010000000371208031202305545830204411890041097118565084497969519271800001000002002627856738607123977786597214499184570429442052875396249260000099997914111962684941918743993910586901808040165764599596881698601000010000006859381639699858302037403205349455628303428033006083407093500000999998835111200187579644458592656787452339901648684587544110492910000099999638943846208234070248045986466265498013458113470161749795791]

opaque power64 {X : Op} (h : Approx b32 X 6090656080292457963991529011896048791493818445686177567) :
    Approx b64 (X^2) 85269222220185899899369559310930833385107738148734859257 :=
  square_step (m:=7*D) empty_eq h (by decide +kernel)


end
end Metronome.Certified.HalfStep.Concrete.Rows
end

/- Power128 -/
section
namespace Metronome.Certified.HalfStep.Concrete.Rows
open ReturnPower
noncomputable section
def b128 : Pack := ![100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000,
99999997207899332379321870645618683365946424274703292528074705710000010000000202390864996139169098741855751994651148582250161812491492400000999999019365745131211285443223976958803269778476441698474006314050000100000015197900552936600331645085598536841544501509099223211818637000010000000370168890352894478746863984237609748141575571673009126608400001000000195724168028028083232640725232850686132268934219858152506910000099999976283639657022780216168034894373670268118856023024691800418000009999998938217498198141964575561133178563797125873379269779695392200001000000052647082652463046977593969605608791468557791675069747636270000099999908482334142572914913583814925024391472693871862713076120537000009999999950934755663873825281303296940794355633884928246399656594100000999999902497312520187349239033750209583619484032535144332648509330000100000038232552647049996926722449862456341481165072772580022597073000009999998989641886728553245490033116522751918604356238042610291795700001000000068332865798728550499853480280974155610794388008301985434620000100000037360897103189489012318210595841303936961006850076353363017,
100000003724588435630187571792308623154340663032654121736808604534000009999999747728672546582197270400401787297698568894776606955807066300001000000581686991593033268469499041635108006376326171247092263085730000099999984239481075205304072860248950777728508480383430296853920065000010000000642967028955106258080930185566684474989865942427374962697000000999999859513698359023806740656430905732097887526757177691965900660000100000025470985426121600939848644168825233871159128610201158669921000010000005464956097476177848502322997014209402003856898998550772727300001000000034209116785864027966468461999813504810026244011483871531400000100000054190208292800300361514102883890101858166319431546888232145000010000000047394723525238338316706192045687155311262380681727523297200000999999843345780580143411147401107197835653998166962301028339636180000099999972469630237170335638306522447543528868303697994619422638707000010000001078816005104682890059864259137640704053818883492363265713100000999999641639752941900558252721560396074389182836098735634599510440000100000022471073609913760928395877794794567731611721279269219888501,
100000007567162834482569226639982136881483928984890026226554933561000010000000045152512385202764283474508149035507687803571261171942619500001000000705332134507613636947999868031087778638993254622193949406480000100000017676467886403762839819774030687282507062395294030580077341000010000000263016533608406024572967910604143130718197470766711678148800000999999984438509972420494166922932061570240610163555164799727848610000100000156429485257371390623384619904404554339011984586361714654404000009999998812525077253697933594842540052256828598054729057406706474300001000000027856017231412788397762216004146391448162561185890832287620000100000065729216936094959720448871872857803531175182679637263874771000009999999977097064745553056868776345369684924160702467840360672914500000999999941280097909169286682051120609659419227718614993157381664420000099999996639737675982461960664000835007940025000384657125320216445000010000006625425536062450170591607868602780775547104684100580766102700001000000081794091384604132196129856657776748909829061234616307997080000100000017932991266304175150231401399135130687754041617160308279238,
100000009025459234285510783654682926543270622791831964866524304490000010000000739564026291404956722887597336184175263985253564867856755800001000001917443942949764841752498984493606557301821642867209684929990000099999986140708038411784635182709159011401951976127620531469890234000009999999439078972893887986819808844807518629695595796812748202558600001000000934299745086374916709662794049288994466665389616676241648120000100000012437597063234237199363890083594322586001837389135911834124000010000000122301860858370410686534174970136764047289338632891841434800001000000002962090537440895369774340688091454572985497378321390736830000100000179109973843507261558804979300288275230339577959403522941314000010000000060384028268403756987618450546918731893088207184213631618200001000000147198106720823638594660822791078621382092784960574290250880000100000181088930791175376920014205759996591302184645882134967246991000010000000547196698443802581808508557844086355872499688703085979244500000999999995244835237250387968192147273197563240664404117759947330460000100000001404433283006612779256771707584341059503131131967737638721,
99999999533384247058153294078491670853136105064884904228235922145000009999999934827247395228592475184176406048211720897408368528790325100000999999724414174286761446232228029496085895628398608897861421299030000100000004817252499092574933432611519015126437985423712591439155772000010000000748362298626565469743125337897407449922384151576656264562100001000000052234487997506952966368736142290625094589324892240139182770000099999998295108022907452118990913218432209308820830962000903615534000009999999786576429041912753759458401826356190812829648931723263966100000999999990393886175840029816138716927027702397568276843733466614500000099999974240277552041858980642874660253763936192828791729135863541000009999999982298630283101032087608689612190474007363408399973618747100000999999809772958333993965884045235943748447894787688267218388776740000100000010153325944191701707698318425001473091786552891146981708777000009999999922254521827799855869262250266365829730081642047756812882300001000000013462252393329172560941234143563982500267105093395515880910000099999993340806895482102397730821147510116104173432188160050981581,
100000000166750294803004496042472499663763867985042057430113213078000009999999718939438746596339984244788794206744542739331686155294550100000999999016835288373591137529248783515915942737614249503979749689140000100000128413694452225842794856353285349075085277683310603914019704000009999999575031600750433074451056926309216941478182300253293785650000001000000158095746161085296039411885349589662898330716685443049085530000099999951501010554888814075977229022265583385877408468671316261949000010000001521454339612596936856438306232795441632648898922025507444300000999999973060747690270908340355734905931425800377332870917037318610000099999908126331295421063071835528175287784808143811649365963455636000009999999649368899957773703775568015571695839039595271282885569623700001000000109273848145450192779216148614090860014554908484282544973210000100000030610449395018869536243406799682892910867606511353975947191000009999997932004816813170953905147777559199265415706810404573634829900000999999900201856488633732163383234947867654608063025579205563568340000099999980885237462463232893470209664023218931757288890599865908482,
99999998807940326042937170269286246907948318721968841532780641159000009999999966968034567268247017441628072269479924509051036755548699000000999999670920438011283789858357281044371377421149362885474318283330000100000006008314754621164525203273167063552943820800762647995563336000010000000160047456565379560078006113742576237321420912314346200627800000999999973868221119646351433163070706002074468336531037051223175750000099999993260180392399094394717678787004271664480553756217500076017000009999999699919808061740256972013325280425836372952913528920095336200001000000003067317849232174771710402516561426813672043944216328220740000099999969273209781613925099134972267427732813809324719331685212718000009999999980163791040500907123394021335044393596609951484583041404300000999999958340154390773397394847896697477041639106569748232948881510000099999994986244332856696316065659660153090257959260813085205979438000009999999711409030867538779245707682525986834618835649097017992705000001000000019191778141714881762807504262974380217521351262502616602710000100000002316378999468441179307979694524904774525450913073135864665,
100000005009083416555887594087814484107973969996295144949812015112000009999999220200290801670935826232421530810817062306464183119929051500001000002104061438265235472601167955478271408448598391436201709873240000099999981153831490236839911047538107284004627953557749693249462795000009999999354639119610783792362613702008453558286531865860891428616400000999999362631357812074808720306259806294345743384526154997646266660000100000037248428305771166268375940220270715788112984530914987406935000010000002069169804787761302224138174614860922574356255452871171708400000999999812689677583141614705581435809156838759898601716470269654820000100000196317096559835259464221294530671117379230970971060011286429000010000000063187952164968761832508850154577900146821265253179189709400001000000171375323092986487265829223843095036182723513936580145988800000099999875686110979789268588850110602439979671686339669772766424104000010000001585544253956116909998273372820182741367895462208591703565700000999999866856515105557210870391446638267009035058392987440414770840000099999867993408689212988762056640862828185377760876817883643680045,
100000004844743558916582776893017222327350470981762022874907128392000009999999755240350942790412170592124587729825994723316784038783889900001000000854235536400923983569026289830161998837501689759772742560680000099999973308879772628767739715794527489086356610837123593188592466000010000000647554095204988411053915187749232786011952678159149452348000000999999833992864124020595704643101673371256819579292375273653752630000100000042508443869289624225524555633063649413539069931363662547897000010000005850785039879951751532806361123021733600078818281091954143200001000000039217354158696992845240218381830168667428193226705454527850000100000079626242595030167059805289843890087832670930791179600072901000010000000080382326294608636256110771310239514283988676806464483692500000999999843451451397809065258860957248809503767756949509441513909710000099999967458985727995845754340547872933626143027607134813688349934000010000001802561610747077811718754264014130329915973213740820461139700000999999616753335039020131584902148973481788417006495307240421527350000100000025722655143301834072191856139694306818034371337267906697170,
99999997780527841739495677155125715705201674765190902195443659567000009999999974920876888327488356212367093900776339491010628928407821200000999999745357757048128842722612661413420130738618211859205244274520000099999995721638866819688285217424836930727230903634217633188842114000009999999974745620938052010630672145500138923698385541247182522979300000999999984870350506329432027675315003575880459813182560361345606260000099999959764887101305866703083795912160840284307630235375787672866000010000000288481285199275079505226038474365125156047899153863412167000000999999994857685743646147478643889887866396218231116362475915535920000099999976254957257461437548157449320877215135427753986148002623247000010000000004418988350773633976121623154335701099383253112545434685600001000000004170854599722403422304874814509713722484837564366136159300000099999997162638364195315778110286690489097849720117653204573856190000009999998295161716949827950028218824465992720025632234343049926828900000999999979958139457153698822092104836538448727724788236772761508480000099999996822312426414241445302178879587476505451052846441864553504,
99999988102338254755259810838465524819759939758809919884492852647000009999998992489290156357324087639423883325989377599019117958024758800000999997489623463600014594111400401624438379032429115923401399993490000100000014714991456173525293445734941559237155343713894534327505249000010000000735538403345482047721386753160486158250736595510170676103300000999998707229849426047276185863677327173947749841150936044387330400000099999989972252009076056975704361669223359713907919456773784001011000009999999996511186832402420481182779672054240375454172805204625227600000999999998649634065520994009928272534867509888035458518571475223950000099999765495275597363738767976923392648861935751176298685813950654000009999999930416826044687744983976975216400282240866275698322184350100000999999807219112403043402165025814005390427623695285510420471255860000099999749404436174455446058504296798785629428885361555864695636863000009999999548375656816978615929418723567707851389338650866488177631900000999999995946841519873148900010016368225114508243089043310078007870000099999999864902168788003937655951039329095034527184400342178601417,
99999996355476560732274324893191161701445018299011115083455564815000009999999650001734603043053735574363530870620097543168965390542558000000999998291794663992166703646357412597024135501684058536501409433230000100000044214458596884242585144946476517389294204709965723291418328000010000003900273594509722216084765734043763590693754209805812792002000001000000362853481434819697826895144085282253168928326840217210313090000099999962012740820059074905172738221167093977985250715920797903212000009999998113563093197225525236310303284261133437161629960989464291200000999999925590447767044126573816889963808137896088083574790578353050000099999840375651619446519357355154776349139895412772878795315379713000009999999851481320030757575414471836192682440489022563683234160568600000999999006875173181990085168935337375717513052852185025669318851780000100000070561149393951084275140629388651253270029823554200154001074000009999998359555161418262681391056944696054948556745744918270510579300001000000120505553803636032795083312672252477396133923705999122294400000099999948667522814288009538532227901589204370655145175026004190669,
99999999210031274638613005129416096565733244291126038930821965894000009999999915383954703784480880772564804260272219536717611761743189000000999999593540981606976503452902543011153330507827923568258415394800000100000030195055110134017882486021227840844342918904859934998177773000009999999991846574646166451543954155946147934807793062119696769961000001000000013297416308061969621755372233114226746238493963932272536670000099999982650040529761314096026295325904599188872903701750242581289000010000000238275745448497993431424040843776415350211214371566077727200000999999995610313922104980462505043315549871969438877968300046551730000099999962034043750750768304253106301183723246762980424458928206134000009999999915086833804383438492551736836485011150057476656994332361800001000000001663825595129809318564920247310579933823373023321461647130000100000002602920441047512305204520428751154767996779814573967099936000009999999260441103516600829598431116842870765864354759398469393404200000999999984005588690197027964634289706503213717527669947351352182190000099999996989046362303667625714417490297325502477798192427251896073,
100000017726818368332183455220726997945489042730821390214033251549000010000000371314158181797659731895912386283718000463450589065564669800001000004694452565294143342968754251509441470231254303197434168130430000099999906205849911098062465424187060469710560948167896126949590225000009999997946107823242339675875033738628285783727325688262834006225000001000000197423586879732022510577203836269928207061247692266502135880000100000132646251707916113930628022162183268543239349247942628508990000010000005053282427369583848689257356223737907037641703027402849423000000999999979425218891457209207326467939276495741039798692874775669140000100000438282093890134612226431838073984678559741158468765875381186000010000000307569229999333666561749037303458783622930028450742085844800001000000537965421161796231148845707479175668717786615565308888301630000100000037431441012825747697764498245364549210088560387106451575431000010000005661203100491788415950661601174413567712208301777244928891400000999999675792945490703619200780723341844020328305973640085858929870000099999982709185705621346369270200502528441122764226415656466111485,
100000023379937558042401039882493951801337576156933726108170466803000010000000732468941750749892328416524903597765705240743893580480160200001000006379854761860864384129416861761070103341594346221916004657530000099999904672642532921004734699396505050663564913486027813805605355000009999996822556872044185930889858163464616669063753711503955759212900001000000755581380891850460698788805772950864292858607346743479830660000100000099634521978040723427444053419848637930414083435468763868220000010000005386468685890725540786178412122371995265286824880846055452400000999999917922563157562066917438494565185860402479284476199262519400000100000595724670769242716440325673694387870643153360138195508774948000010000000326026488929246732528475466110184543964656837679121477469600001000000825834456061415402601980975492944298380390933554827619997960000100000145533769475158617400771533114465570937596427417656258501181000010000004280668814032385452371007736854185374365518716005411558098800000999999656224413837826693358580230676985662194267487784390454892370000099999939526213110658586548486351312190674550776525800629102886896]

opaque power128 {X : Op} (h : Approx b64 X 85269222220185899899369559310930833385107738148734859257) :
    Approx b128 (X^2) 852699493042117034438503653181048680899303588870152413509 :=
  square_step (m:=5*D) empty_eq h (by decide +kernel)


end
end Metronome.Certified.HalfStep.Concrete.Rows
end

/- Power256 -/
section
namespace Metronome.Certified.HalfStep.Concrete.Rows
open ReturnPower
noncomputable section
def b256 : Pack := ![100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000,
99999999860402019219179165441444454208755509514927744734557772136000010000000035576380407094659050174360183427018729035679651708366988200001000000032781690332543447414677771128832021395460729213139215298910000099999987942307641809692575550731009159802240711361584143952776505000010000000109439179861689285635168826667758083773403902806179876374100000999999986543992144329574078279856722308998271153256985344721223050000100000008729970679651798202478214245804399556466658834300387624476000009999999538276922430455475409941882349845206747872802354108539698000001000000003976737610504480233119887309411047446211147606149140690410000100000003067798728447854683492416156436961973354632624036177602978000010000000032748178977588633187648826980727284115489648592662861012300000999999971897347440026386899717970259975438820245778457881696699630000099999997407577188046407929093381181816247660075064192130773904261000010000000370417785560854464684754013165211552634038377702327532283900001000000030288175719861029386203549250810604068732932293447424232580000100000002842843122102961519978936867206873670255917483998762501881,
100000000200938173764325599594093243590565768305174155028726088133000009999999909232266013376081066529176717204099691849588665101113216300001000000076806798753576801784886536707647591768550582651025968509800000100000005383473033500718701510813639714432292389936058711239317185000009999999890801552413332876854558765190286821626214340005913953066800000999999935976356344249222071776531652932735686885230240024433769770000099999997216307457558635964841439234574572856100526203693662908156000010000000518037920831571936288680050574889158908679159134962773708900000999999987704827220484577964231869304734871249013451981422740377820000100000007155984093185825992373150439480216127176535997833697740955000009999999985708152251937611366995076333981287857121315212031961374600001000000028351392634637046840535729974560050072421301430847936531100000099999987528032973911308624243138505547908194197110013075551854943000009999999881890379952891058338055881040293628864390185814350991833000000999999966097247411573868588785211127027161914396532095087402890730000099999991293903302555824322746867444865003904568148997311954592715,
100000000888576378443173319238504421998781080952967661489541745839000009999999923812775634657992189453621441072572836857372133180810306700001000000045381847557859273631692254551183673855346171532094405948530000100000005799735146454811117434612328820461019160227105828184178753000010000000174708873971298454455311188752717111638662460610434621671800000999999988548091311985356961401057269154325324271465276003663064170000100000002850823472383567106534419043438444703482738554759035011946000010000001372589999755098069027226986594357488532027193397078716517200001000000006934337211405163627743616860192618580179825091919525577860000100000004201920753240591499951801873867607263732638962972583215704000009999999984988673166282149653908096013743318523326063742886340467300000999999957283610335906331406782997918059126158162760219906712856150000099999997712536548420139949954787516643366500676600579725139817877000010000000119420857300995200805766957874561688776308077197057294992900000999999909964503867106698573216716156102822191865247547906889735350000100000004488212373102636221192981569134160116726358212436857285606,
100000001721031487904832871827926182077258289824962834794269414198000009999999964489630443270828552278845756094048399977245876915731528200001000000024768876660509501133126485743001679969210558867451786337660000100000028694021871938178697946043741301266108192572674699391576444000009999999868391512219443700976045035047113979923349369372377243388800001000000047207189816398415778243797912712089345968513580858564277670000100000015923013520445794249628658911639150356506982719470314568388000010000000349553576778755408767963294705401763299552702802888311191900000999999999502623229835815341816827259717603448087547436972019725920000100000002277129748114424922305701942334493678023969276850603078599000009999999927080121422464048447731998030443822193683084246998749007800001000000035415899624142546027299745258103739964090738118080198245330000100000009070830410062974842224363794438078024692496549637721140361000010000000672739851854436669301035038470610034719634125407595776019800000999999977870859837581641851708431925988589505761763672302870311960000099999999269120874166419641571622700665658260022800977360247852533,
99999999757591079258007079473744915984604300868899168374679975270000009999999988614669505466972889299586299853270865505837657758552852300000999999965477427058194035394292034860587154820989486649896485937900000099999996821273594507435932199976539337885370875275123528306732954000010000000051480476746037939015541612507678739446604513933243026184000000999999971175107871129846712451217392681232946831661501079718248580000100000002281076015327847997425862417765243332381101620855031233648000009999999906701257719910919089406457479056298205608647477556502204500001000000001073633098809268132537799076055957073793389311494749860780000099999996775601891453628833477363632621499386690730813582336509450000010000000008072740537118278284781064415459639943508947428548100907700000999999986767340190055138488133603173685036094899627383643014118100000099999994414941706464011819668504725263880593127947383298688004714000010000000096273760273967292839768916302815480686124055600430185495700001000000006037020665476627213412413590928941783122371552144009968160000100000000774986286393388962416804372578372738152509930830794960523,
99999999691080592893374398672674959846908016857436779441665612665000010000000005144854930808740525694376444100695512408565853435048154600000999999938179766076819912562462296835620776949771993702971292235830000099999992567355985661022031338717446461657532062433069521208797238000010000000483062511304261558590099655309879179605897003616352245939100001000000044515169608531801979101038216496842811313022375782011880750000100000003497264195404945355984376600801392656793468133943330665392000009999999197668345855848136290012137871105095158015768746143850103200000999999988245740801694581516894178791487836596800958693410571877390000099999994224231498297296459394906445270498307165550887285954759392000010000000017692503843883988443691031843456744690246880116593117673700000999999876779873519197821348360741840897784436545061792094425989260000100000008660446344353350324965345096502345292345173463793353467149000010000000146129392276796232346132889312931643542708182251749291205400001000000052413334141982549338478467297748688436201890524571492750930000099999991937120954110379715413312887589712643798262087692447340938,
99999999812403042858088869358496583321309466387941725634470447074000010000000008576488708590213641702629366163753314765419751149768702600000999999993610939357043549730042915199080323527787741439855825197210000099999995786702568630257291218265612233446756490648715959325370291000010000000039815456425192708751322107864791412401447236232362724455100000999999993869253901623009312675984254610802700845843695149727046910000100000000404296501461425908155923401215280046942412725646188217632000009999999867168458735481512731275952369541371852913817514062969177800001000000000791971372574141595963251893946022652866221536918765337510000099999999407273566784778557329865779839192048984289169165350853800000010000000010960966087647883825784855404532536039794244703895429391600000999999989650969295850624376101761920563506617227186417698639116860000099999998822298453971877636542405847661714363906192785389679043301000010000000017253087256079336106379156580391782051711028308492590837200001000000008640453772362619907995353611375052517220952434793889355640000100000000599766697042824176470474209614119036149119865142186257898,
99999999748670238517968001776834938791059945715173326630465061509000009999999918181324161981916562874183440257224420035740011080806592100000999999830243078364178815848766140461391430446524701847841666080860000100000026780539774983702702352003166729033099060712053521782285224000009999999809511958246162481292601748279844701026956511156955810772300001000000032812394802519237695782253315988257753521809686062385758470000099999973603759194412151909569039974728778472263825024703572887336000010000000870320654476134809445118979208136365099509895014973800501300000999999989226665721085054768452451798880947785684083211765951736830000099999984140323564454708353646374574375977436929112466489338358202000009999999925448627873093223438147703014621040873822624643395788084700001000000048450582567016051632525530785725024973234130963415851858490000100000006353966844278943754320237133798600666898289866903548679840000009999998879806611443901738898516895477274185577491134161270495158800000999999942658578481815006097695953233943510362754488565092506165870000099999992449359292548213749008514387232248436882171135244058393158,
100000000353327019767717793697628378117635378566412032501493677180000009999999894704126417048452703875429595800767962878077738505322815500001000000092979327346072257219280567285818444872514944828592429984080000100000008123776398802528073467001265745164041848437831486629886296000009999999844800292995382910269120393244254350406690621245502868272600000999999930535053918378440200457217268492616158981517247648126488270000099999996472530676973601211097850748110791324853201930349823820539000010000000745119979897016849757232056450917857377767586011613723228300000999999987553732982929861114392670179722414088190055445520627777400000100000008661876252977294285421916567957468826175737450544135288840000009999999978650478298106100396331446250391201410795313904660549110800001000000040292732275951825514907006062014263435925723403528371065550000099999986459023048333994175533407726492655061589091751257209718934000009999999850402510236091003847432047139821425188791695041077031945200000999999951244415513392553908870457266160440688650433982058794592840000099999991133502896694261323658432454445370220369937549541103703219,
99999999726279977456397035833844672446848691103266460622449560830000010000000020587462224312135859247005553718573299680004250031495187800000999999989389390071208786935366932012365891074847076741649527499570000099999997429580931366638559535860919730269973270887051155379173818000009999999960382483248329880027961148252394020859650693293828670412500001000000000270856527443596050123112895071801551173157830287994940570000099999999140087850065105106835325928102457646380967300980780976729000009999999635305038416088414548813925444248399713630146155401544958700000999999998378455793270341208956980521118315760606136691292378777120000099999999019284131630855086222814613627379116641647893143905417594000010000000006671572879274049472147288801327782213555572420308064361900001000000009586677474301212557955183453384284092320131490685276434100000100000000071652654534662243341440177651014115892418759552172497746000009999999963983225657038585874685523776195540880098848971583247182800001000000023902137899366777426254130917964692173463925060467842423710000099999998968045510502704609778642022683280857641863411904907398283,
99999997713976240172763752434950873753968870219265627903212153837000010000000043393739699238557929878362013067116940859760821516080961700000999999974358602159465399601678746626868904321971152272292729980380000099999961864089108049784172998558526973323832549594043565847704766000010000000161104249634978420557801284596273283739362540564150147054900000999999934492777675017384150269640677196712764217520016998479394130000099999977804431639752490623577130393381155502826519120105436496261000009999999615732405447184044860654462081110438026085651835792859964400001000000000569105804808780572996473242246177145336965943351999685430000099999997652931172261624621331912628405796781966395637288828798109000010000000096882633669869378981620288392850900376798454306912678138900000999999956466627621932260222509425980823326924079059243096068374280000099999987405640512704500374353470056318879930231191314255861226175000009999999062228277594256121924849532135657655294338767610608923920100001000000024130226433899236011710677403011887928679728396653084617240000100000000899875021331174458164195596801290980026457190901242525796,
99999998529248982321269728720455058924171117900942695856526275729000009999999960334639652074017073891745869820484949220839443073020060500000999999772707420964640892028368899678553403517673266379886985839180000099999981776354217975669807174933026024112477786151965354381146681000010000000341668647579725789932181747524930414482611642965511027062700000999999863344799570978642432179520572860842372908005018227371430340000100000013181566468828315363104233270184830341469610230653529206096000009999999148923354969428697023317596702770298483038258381557092916100001000000005671716214804545812055635019634053758670824721800490794410000099999978776887560170245639497166062986153921723433487519235509844000010000000046035904552141219093045800381757438902343526709044979512500000999999912041643260694022164793669956575867478693306976944764681250000099999973545063153024481329579262036067998767646919241327607399450000010000000556172114888567426010896546913151466675874517390306392323100001000000055346025001313412006191973118360499604371849018937870718540000100000004169450208859625556387469102539849896118607112681225183477,
99999999807198659873995505259324092248588075224800248682797835392000010000000006938688887123123107522577705869909040668500122348235921800000999999983114736889603859249495768840138580869764386200106175009160000099999995927596433601523419161749937225966538496241552728388916922000010000000120154771505101037929752668322560997868487975494747739909200001000000005904502829962408941788115727571821682872744197405329607320000100000000770298334463029692897426426325496735681577449126473379963000009999999729386925373166456728531596437585137855217607981091981119000000999999997645790207381100015735960904876317190249894637026308334540000099999998425573529526599364566092617290198082094805809008871943439000010000000010230700505060005526387590399242737807867488149708153942800000999999969200323200924235567890276534227775048917791516431053050140000100000001158454725913454555809529412663499788634254169752748306222000010000000032308401552801966123690971547689411268145078652532033329900001000000017662606873707130765333813659981689932776073875105030496390000099999998421074345459169455445047687532818534380833128742689504994,
100000002691837569474531643238138632257774878267437454173650941040000009999999853110969568358680174050886605930529752247541115030073591500001000000129306357502774195015817736365357740593508054451503300616400000100000057925213281170313124750061861786360216079126718184080279026000009999999423859592575250508852444882821811654726391527815969596279100001000000063246972400465679508518903646114176314828094289756658307180000099999992097071806615631041149523763265669412991610903281525605574000010000002262179025032921042419718536490589143536574389197462492006900000999999988639008399419817794068198656580209396250409700235560414440000100000012014997943945293831337213411282296244002797954322881455463000009999999849337484642861938995440151634243081827163935490814047108800001000000149910464583814034705852772057922999568616162335356786163590000100000012090773957734399951962722239317500138153234559803424128273000009999999663685011869796408418640343686825194421154117331650715870200000999999852579271333831176330223202438781287920044047393919174969800000099999991351156869311831254731808691808284177285613346069680593110,
100000003692412051405992816661162541955757219321999169718035884637000009999999845467695147614104415109826978472821398000399314497354782200001000000081758936910140810684927503710907749478582750347989577399290000100000084364522217550716344828569630355157440253210069031236750620000009999999292854860250180636320659315409779197638236327437912586230300001000000138784386172797841661801461684618096092475824866713492514230000099999996229730721114923628939572836191134328705705870586984594601000010000002226953472655505491155959716902121115398490357004582307644600000999999983543634893208617788006638148902029090410217388190844528740000100000007558328857417731692791307441092378208413648129424080037066000009999999780411792594793162085504070904112987670210091763728423742400001000000184131257146249495406794276616391809436126347347965790249300000100000026703514794140786410820085222721595897266903286129070193984000009999999837123857391095102350085231189446836191676563437830787214900000999999855410210153853422294140340626281055234859822330362856207920000099999987624000719970223482655954790686648485281049489549002177765]

opaque power256 {X : Op} (h : Approx b128 X 852699493042117034438503653181048680899303588870152413509) :
    Approx b256 (X^2) 3411525068593902421150841137778276873794769251713927280513 :=
  square_step (m:=2*D) empty_eq h (by decide +kernel)


end
end Metronome.Certified.HalfStep.Concrete.Rows
end

/- HitBound -/
section
namespace Metronome.Certified.HalfStep.Concrete
open ReturnPower
noncomputable section

/-- Errors at a moving transverse hit. A packed vector u approximates
the incoming field divided by the normal speed. This lemma uses
the residual before division, including the perturbation of the
normal speed, and tests the whole ambient operator. -/
opaque moving_projection_bound {e : E →L[ℝ] ℝ} (he : ∀ v, |e v| ≤ ‖v‖)
    {f f₀ u : E} {Q : E →L[ℝ] E}
    (hf : ‖f-f₀‖ ≤ 1/10^18) (hn : 11/100 ≤ |e f₀|)
    (hu : ‖u‖ ≤ 20) (hr : ‖e f₀ • u-f₀‖ ≤ 1/10^18)
    (hq : ∀ v, Q v=v-e v • u) :
    ‖hitProjection e f-Q‖ ≤ 1/10^15 := by
  have hd : |e f-e f₀| ≤ 1/10^18 := by rw [← map_sub]; exact (he _).trans hf
  have h0 : 1/10 ≤ |e f| := by
    have h₁ := abs_sub_abs_le_abs_sub (e f₀) (e f)
    rw [abs_sub_comm (e f₀) (e f)] at h₁
    linarith only [hn,h₁,hd]
  have hne : e f ≠ 0 := abs_pos.mp (by linarith only [h0])
  have hz : ‖e f • u - f‖ ≤ 1/10^16 := by
    have ha : ‖(e f-e f₀) • u‖ ≤ (1:ℝ)/10^18*20 := by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul hd hu (norm_nonneg _) (by norm_num)
    rw [show e f • u - f = (e f-e f₀) • u + (e f₀ • u-f₀) - (f-f₀) by
      rw [sub_smul]; abel]
    exact (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
      (add_le_add ha hr)) hf).trans (by norm_num))
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  have hm : e f • ((hitProjection e f-Q) v)= e v • (e f • u - f) := by
    rw [ContinuousLinearMap.sub_apply,hitProjection_apply,hq,sub_sub_sub_cancel_left,
      smul_sub,smul_sub,smul_comm (e f) (e v),smul_smul (e f) ((e f)⁻¹ * e v) f,mul_inv_cancel_left₀ hne]
  have hb : |e f| * ‖(hitProjection e f-Q) v‖ ≤ ‖v‖ * (1/10^16) := by
    rw [← Real.norm_eq_abs,← norm_smul,hm,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (he v) hz (norm_nonneg _) (norm_nonneg _)
  have hle := (mul_le_mul_of_nonneg_right h0 (norm_nonneg _)).trans hb
  linarith only [hle]

opaque lift_field_error {X Y : E} (h : ‖X-Y‖ ≤ 1/10^20) {f₀ : E}
    (hb : ‖L Y-f₀‖ ≤ 1/10^54) (hL : ‖L‖ ≤ 61) : ‖L X-f₀‖ ≤ 1/10^18 := by
  have he : ‖L X-L Y‖ ≤ (61:ℝ)*(1/10^20) := by
    rw [← map_sub]
    exact (L.le_opNorm _).trans (mul_le_mul hL h (norm_nonneg _) (by norm_num))
  exact (norm_sub_le_norm_sub_add_norm_sub _ (L Y) _).trans ((add_le_add he hb).trans (by norm_num))

end
end Metronome.Certified.HalfStep.Concrete
end

/- HitTests -/
section
namespace Metronome.Certified.HalfStep.Concrete.Rows
open ReturnPower
noncomputable section

def peg (a : ℕ) (i : Idx) := entry (col a) i 0

def lowerCheck (f : ℕ) (j : Idx) : Bool :=
  decide (11*D ≤ 100*(peg f j).natAbs)

def residualCheck (f u : ℕ) (j : Idx) : Bool :=
  (List.finRange 16).all fun i =>
    decide ((peg f j*peg u i - (D:ℤ)*peg f i).natAbs ≤ 10000*D)

def rankCheck (a : Pack) (u : ℕ) (j : Idx) : Bool :=
  (List.finRange 16).all fun i => (List.finRange 16).all fun k =>
    decide (entry a i k=entry iden i k - if k=j then peg u i else 0)

opaque lowerCheck_ok {f : ℕ} {j : Idx} (h : lowerCheck f j=true) :
    11/100 ≤ |coord (val f) j| := by
  have h₁ : 11*D ≤ 100*(peg f j).natAbs := of_decide_eq_true h
  rw [val_coord,mat,abs_div,abs_of_pos Dpos,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  rw [div_le_div_iff₀ (by norm_num) Dpos,mul_comm _ (100:ℝ)]
  exact_mod_cast h₁

opaque residualCheck_ok {f u : ℕ} {j : Idx} (h : residualCheck f u j=true) :
    ‖coord (val f) j • val u - val f‖ ≤ 1/10^18 := by
  apply norm_le_coord
  intro i
  have h₁ : (peg f j*peg u i - (D:ℤ)*peg f i).natAbs ≤ 10000*D :=
    of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))
  have h₂ : |(peg f j:ℝ)*(peg u i:ℝ)-(D:ℝ)*(peg f i:ℝ)| ≤ (10000:ℝ)*D := by
    have ht : |((peg f j*peg u i - (D:ℤ)*peg f i:ℤ):ℝ)| ≤ (10000:ℝ)*D := by
      rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
      exact_mod_cast h₁
    simpa using ht
  rw [coord_sub,coord_smul,val_coord,val_coord,val_coord]
  change |(peg f j:ℝ)/D*((peg u i:ℝ)/D)-(peg f i:ℝ)/D| ≤ _
  have hd := Dpos
  rw [show (peg f j:ℝ)/D*((peg u i:ℝ)/D)-(peg f i:ℝ)/D =
      ((peg f j:ℝ)*peg u i-(D:ℝ)*peg f i)/((D:ℝ)^2) by field_simp,
    abs_div,abs_of_pos (pow_pos hd 2)]
  exact (div_le_div_of_nonneg_right h₂ (pow_nonneg hd.le 2)).trans (by norm_num [D])

opaque rankCheck_ok {a : Pack} {u : ℕ} {j : Idx} (h : rankCheck a u j=true) (v : E) :
    rep a v = v - coord v j • val u := by
  have he (i k : Idx) : mat a i k=mat iden i k - if k=j then coord (val u) i else 0 := by
    have h₁ : entry a i k=entry iden i k - if k=j then peg u i else 0 :=
      of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange i))
        k (List.mem_finRange k))
    rw [val_coord]
    unfold mat
    rw [h₁]
    by_cases hk : k=j <;> simp [hk,peg,sub_div]
  apply inj;funext i
  have hi : (∑ k, mat iden i k * coord v k) = coord v i := by
    rw [← op_coord]
    change coord (rep iden v) i = _
    rw [iden_eq,ContinuousLinearMap.one_apply]
  rw [rep,op_coord,coord_sub,coord_smul]
  simp only [he,sub_mul,Finset.sum_sub_distrib,hi,ite_mul,zero_mul,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  rw [mul_comm]

opaque checked_hit {f₀ u : ℕ} {j : Idx} {e : E →L[ℝ] ℝ}
    (he : ∀ v, e v = coord v j) {a : Pack} {f : E}
    (hf : ‖f-val f₀‖ ≤ 1/10^18)
    (hl : lowerCheck f₀ j=true) (hv : vecTest u (20*D)=true)
    (hr : residualCheck f₀ u j=true) (hq : rankCheck a u j=true) :
    Approx a (hitProjection e f) (10^45) := by
  unfold Approx
  rw [show ((↑(10^45:ℕ)):ℝ)/D=1/10^15 by norm_num [D]]
  refine moving_projection_bound (u:=val u) (fun v => by rw [he];exact coord_le _ _) hf
    ?_ ?_ ?_ ?_
  · rw [he];exact lowerCheck_ok hl
  · exact (vecTest_ok hv).trans (by norm_num [D])
  · rw [he];exact residualCheck_ok hr
  · intro v;rw [he];exact rankCheck_ok hq v

end
end Metronome.Certified.HalfStep.Concrete.Rows
end

/- MovingFields -/
section
namespace Metronome.Certified.HalfStep.Concrete.Rows
open ReturnPower
noncomputable section

def rankPack (u : ℕ) (j : Idx) : Pack :=
  fun i => ((iden i:ℤ) - peg u i * (radix:ℤ)^j.val).toNat
def centeredY : ℕ := 99999581438943095719116887509001986766876893759894603718719068649000009999991369837454580629098788237452707894972672257920146479018377700001000001537605282968756237779333866558696607408187751732233581110230000100000060849117336320702872281992132471559165953140979268795965498000009999983860304840869582347937480527591107486231095423262041899425800000999998772142585562117695132089290940654747232737855383217850191590000099999896248373026499354319722088316716182992814072277485345635699000010000006334668349238154897135074941202448575413409657797762886205900001000003008832430373633459636817804178662394483912491766605972227100000099999900584561479958813172876189295131061908526814835499004030625000009999979613582136523272517311900373046832384455665905329553359052100000999998491433692146598092133991911478278867313568151072187279653330000100000037622428646441865551191390293500535125609678812556785585466000010000016860553793371705104337484920969320689390368086358783785678700001000002102718063844226779514450918459682842407840023977364128862090000099999044872851614051439095439883395515371700944918825527750839028
def fPush : ℕ := 100003277948768937157095777261730901157580453440060945626156978407000009999958143894309571911688750900198676687689375989460371871906864900000999999047232225126296533173243496206859672578119181560161636971860000100000064918809203688693860472371899387566266701454454592371424605000010000014525890271083653745593649659596429396208661044865820323253700000999999336131171905449134978438231593990056512560479598993259974630000099999791209539221097177121752468709615908921237873865370137356219000009999964928428449086223342270502941615584991756553775092619239098000001000006721613035342443940833116192631037102408503297639250734217700000100000153760528296875623777933386655869660740818775173223358111023000010000006084911733632070287228199213247155916595314097926879596549800000999998386030484086958234793748052759110748623109542326204189942580000099999877214258556211769513208929094065474723273785538321785019159000009999989624837302649935431972208831671618299281407227748534563569900001000000633466834923815489713507494120244857541340965779776288620590000100000300883243037363345963681780417866239448391249176660597222710
def uPush : ℕ := 100010894421157678445618817221370908699308089227241464000239670104000009999860889209821397585340022301574641987484829093927846080029263900000999996833430252693102533995219863443461333087865068515291653381960000100000215760799931377861568833106169278307388254322532255079882336000010000048277498355997993787435408054877507958583873554058949722139800000999997793599864874786750957200374725531832219399336020724605548930000099999306074812704091147965997522191154503576693814723959141930142000009999883437936932371378458277272444665070624878320281740943321432000001000022339605780265275595200891386590675431170615810973067461294410000100000511030547080954630129861065151074870416605354311708881849690000010000020223498232091485155212376513939277943375552587194212651868600000999994635894310296898692573181604138523057003164745567125296014720000099999591915654044778977982155874867908967401175651936152918332046000009999965517645341047828239264933389482756048867448946654248988978800001000002105357641486044085803021326427096106421758686727201051567320000100001000000000000000000000000000000000000000000000000000000000000
def qPush : Pack := rankPack uPush 0
def fWait : ℕ := 100000732087350711093589557356403353390800654199364989041205578867000010000059981548276414394935895319519140224646853653338612545693307200000999999657557749871374145385830398824477151508829372034279717562610000100000119221300242933244135770036350897733558285988897961537610096000010000024090426911502255200736126497223328676470366827440061961198400001000000595711282813763614183509465341560858726852330448264608951080000099999939331194367201128095372240275051181996619663369871264842758000009999978178370746394613624651868971030018852829745293390546052301300000999997398480624631706413378301270079323904423274480254103493884710000100000121567387352333180350886991125979548898783958477588226809044000010000007286958953070199247791986786818105412354809493444202849363000000999998792815911897242078692776030236461200202769466845309755056330000099999862585236681503273179969442993875920286711729306639704401652000009999984466264074945341540723844410737431508535506407895789536771200000999999694599928880091184300495367927787511085055772598059380120830000100000204051698304769654574845075696894999527883867086058985349507
def uWait : ℕ := 99994672425778485833882969895482776911277494262054924948326842103000009999563499970251445514597767416314523003134428778484953161085942300001000002492033911486797169537795250842151017175151708706632743358720000099999132398169135546951222584592957729470359275749770442381506331000009999824688218865784990390740900063338051596747597675413306657863000000999995664866944223176911571907666342400497857932181297838808797630000100000441501365411386927433166475868548169205420136688532297480425000010000158801199570003436218913339375811271304273919100154352398247900001000018931876841635660209236783072663409337013526066747373065332030000099999115325133802638576998609059463320823420461332093018211971254000009999946971062081730941135628298883336935927997260851225958087347400001000008784966469030513524207614223556728290805771450119834330903100000100001000000000000000000000000000000000000000000000000000000000000000010000113042700434238847976427653586196766666080322530973476894472400001000002222469141922252331350637410128488942766900860750848902049920000099998515067134149018637438395300121250026586119086379934854724955
def qWait : Pack := rankPack uWait 3

opaque hit_push_approx {X : E} (hy : ‖Y X-val Y0‖≤1/10^20) :
    Approx qPush (hitProjection (angle 0) (field pushModes (Y X))) (10^45) := by
  have hY := vaddTest_ok (show vaddTest centeredY J Y0=true by decide +kernel)
  rw [val_one] at hY
  have hfy := colTest_ok (show colTest generator centeredY Z fPush=true by decide +kernel)
  rw [generator_eq,val_zero,add_zero] at hfy
  have hy' : ‖Y X-e0-val centeredY‖ ≤ 1/10^20 := by
    rw [show Y X-e0-val centeredY = Y X-val Y0 by rw [←hY]; abel]; exact hy
  rw [field_push_eq]
  exact checked_hit (u:=uPush) (j:=0) (fun v => rfl)
    (lift_field_error hy' hfy L_norm) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

opaque hit_wait_approx {X : E} {s : ℝ} (hv : ‖V X s-val V0‖≤1/10^20) :
    Approx qWait (hitProjection (angle 3) (field waitModes (V X s))) (10^45) := by
  have hfv := colTest_ok (show colTest generator V0 Z fWait=true by decide +kernel)
  rw [generator_eq,val_zero,add_zero] at hfv
  rw [field_wait_eq]
  exact checked_hit (u:=uWait) (j:=3) (fun v => rfl)
    (lift_field_error hv hfv L_norm) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)


end
end Metronome.Certified.HalfStep.Concrete.Rows
end

/- PowerBridge -/
section
namespace Metronome.Certified.HalfStep.Concrete.Rows
open ReturnPower
noncomputable section
def pushMat : Pack := ![100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000,
100000001688804323843779164651210251820106640103309399122631146978000010000001653764066807087239414807452403970676604193991179752443184500000999999996960570150643342076070743511274950653945170682677449967240000099999999696057015064334207607074351127495065394517068267744996724000009999999969605701506433420760707435112749506539451706826774499672400000999999996960570150643342076070743511274950653945170682677449967240000099999999696057015064334207607074351127495065394517068267744996724000010000018690836729692518783280723315555169751143132423815935086357200000999999602811702118471293995454410594366702079694543431222669422720000099999999549442767536724536548526987873555916190986451086598241456000009999999954944276753672453654852698787355591619098645108659824145600000999999995494427675367245365485269878735559161909864510865982414560000099999999549442767536724536548526987873555916190986451086598241456000009999999954944276753672453654852698787355591619098645108659824145600001000009803894835635427342501969987779869997835621926157414104732370000099999793047535271001276958524235458886008450528531344636264356898,
100000002876816601879376207307436262324684083093213123102550245505000010000002817126801377301725719967897451408001061880273355818919520500000999999994822442051204857403852967658769386202914698553903656587590000099999999482244205120485740385296765876938620291469855390365658759000009999999948224420512048574038529676587693862029146985539036565875900000999999994822442051204857403852967658769386202914698553903656587590000100000186694554486981339365585455570301141066328277025281971525606000009999999948224420512048574038529676587693862029146985539036565875900001000000640374570017297274806166562215716972305009227731514853380430000099999999232492179143024861616435365189093736145323434132665006940000009999999923249217914302486161643536518909373614532343413266500694000000999999992324921791430248616164353651890937361453234341326650069400000099999999232492179143024861616435365189093736145323434132665006940000010000098007253297514903457526490715530253760351652959878747723872100000999999992324921791430248616164353651890937361453234341326650069400000100000337449233683432985316512507714124464617388814239126569535737,
100000003012142696016358546600131521380060106486525186257236511342000010000002949645073995010130748898750564435030067732936917085708230700000999999994578888571319972132384337640251304756062032700060088717290000099999999457888857131997213238433764025130475606203270006008871729000009999999945788885713199721323843376402513047560620327000600887172900001000001866701991389928508384385925684493329216430104398976147385770000099999999457888857131997213238433764025130475606203270006008871729000009999999945788885713199721323843376402513047560620327000600887172900001000000758563020532710834077799886162180425657061918254023151345000000099999999196388440187851741831255588435743221999451237938889781283000009999999919638844018785174183125558843574322199945123793888978128300000999999991963884401878517418312555884357432219994512379388897812830000100000980036429236193861455479727378549187089370657402593702013064000009999999919638844018785174183125558843574322199945123793888978128300000999999991963884401878517418312555884357432219994512379388897812830000100000399461854975118269037073916298497590551499220946977050127250,
100000003286655296396165184136681989205008973998153035592355061478000010000003218461933345905883390865189122159230184943781822981313866700000999999994084833825107656199042304644049574923696809066498946937590000099999999408483382510765619904230464404957492369680906649894693759000010000018662079366437161924510438926882915993840648807654150056060700000999999994084833825107656199042304644049574923696809066498946937590000099999999408483382510765619904230464404957492369680906649894693759000009999999940848338251076561990423046440495749236968090664989469375900001000000998311452590499874761946312786603733336399116570133128516270000099999999123151040355812948893836618245618679378960253490357446409000009999999912315104035581294889383661824561867937896025349035744640900001000009799631918363618226625423084083590625467501664181451696781900000099999999123151040355812948893836618245618679378960253490357446409000009999999912315104035581294889383661824561867937896025349035744640900000999999991231510403558129488938366182456186793789602534903574464090000100000525256115392603596973235511327673754864248732806917318650137,
100000001706561171596062572238201999489489238196028703896993323674000010000001671152485546833980760441259120193654379561465157890400482500000999999996928612219030558994308121534911600416544614539657875199390000100000186905171503763909524630970957915362487691268623857393386786000009999999969286122190305589943081215349116004165446145396578751993900000999999996928612219030558994308121534911600416544614539657875199390000099999999692861221903055899430812153491160041654461453965787519939000009999999969286122190305589943081215349116004165446145396578751993900000999999618319829617933004772003138141521011476550783840263337946580000099999999544705406276107216973685718782272903480217204528391114174000010000098038474620228211693062215750889571677085142336918320334595500000999999995447054062761072169736857187822729034802172045283911141740000099999999544705406276107216973685718782272903480217204528391114174000009999999954470540627610721697368571878227290348021720452839111417400000999999995447054062761072169736857187822729034802172045283911141740000099999801184537096250430082212875545854666301902828209037907028307,
100000001045992571692190162354008347503888215719993374169098212228000010000001024289732557373270992709219131205501352814328095416558776600001000001870240575044537851897133303347437450256307730465833202626140000099999999811747222592931564513171530319542579593965876691714395767000009999999981174722259293156451317153031954257959396587669171439576700000999999998117472225929315645131715303195425795939658766917143957670000099999999811747222592931564513171530319542579593965876691714395767000009999999981174722259293156451317153031954257959396587669171439576700000999999041405378789641520239153702526995627018005885179484634616030000100000980560979739834547305494564488067492551425838210521102301665000009999999972093894382853759184609269795404868405463204586629006988400000999999997209389438285375918460926979540486840546320458662900698840000099999999720938943828537591846092697954048684054632045866290069884000009999999972093894382853759184609269795404868405463204586629006988400000999999997209389438285375918460926979540486840546320458662900698840000099999498481716296939728313394496358600418058134804863258317995547,
100000020811635293051511211124433196780229333553796770946301462674000010000011569223335999737096668984744859682859321699299871057440937700000999999977348323897591542207676702713315771783300082700969201403790000099999997734832389759154220767670271331577178330008270096920140379000009999999773483238975915422076767027133157717833000827009692014037900000999999977348323897591542207676702713315771783300082700969201403790000099999997734832389759154220767670271331577178330008270096920140379000009999999773483238975915422076767027133157717833000827009692014037900001000004480225661257011505752750450251672524484384331077023736148120000099999997017403472494234686565260112584453499041878837532347471519000009999999701740347249423468656526011258445349904187883753234747151900000999999970174034724942346865652601125844534990418788375323474715190000099999997017403472494234686565260112584453499041878837532347471519000009999999701740347249423468656526011258445349904187883753234747151900000999999970174034724942346865652601125844534990418788375323474715190000099997618647108702424922948086638412148909051756675061933271616930,
100000028083943757188283096694524061374793384290575499496807590773000010000018690641875095652135985219616300766203156534225937343900407400000999999964259968362524206152272274057081299533210635998672425964500000099999996425996836252420615227227405708129953321063599867242596450000009999999642599683625242061522722740570812995332106359986724259645000000999999964259968362524206152272274057081299533210635998672425964500000099999996425996836252420615227227405708129953321063599867242596450000010000086493865146314191815375560391316705235307018546258709130812300001000002146445280173596511902061624112258451741784966915598296224420000099999995077219444682724622112104790528121079022171974480951889903000009999999507721944468272462211210479052812107902217197448095188990300000999999950772194446827246221121047905281210790221719744809518899030000099999995077219444682724622112104790528121079022171974480951889903000009999999507721944468272462211210479052812107902217197448095188990300000999998078649091628218709969119459861039186329853648045893460230560000100001138364606389877550267930865478507502292480808008584235299231,
100000027074903362268939767557531319214195359408630933440824445134000010000017702537614871834124384183431458115311525924218056320284700600000999999966075991363071771628915886422859438985208705341887460455820000099999996607599136307177162891588642285943898520870534188746045582000009999999660759913630717716289158864228594389852087053418874604558200000999999966075991363071771628915886422859438985208705341887460455820000100000865120253763196674701419965149744866298269992396908594757255000009999999660759913630717716289158864228594389852087053418874604558200001000001265189366127472725448771607989503935093246835009923043855830000099999995346422004955518487291119640228041984474883113840816615078000009999999534642200495551848729111964022804198447488311384081661507800000999999953464220049555184872911196402280419844748831138408166150780000099999995346422004955518487291119640228041984474883113840816615078000009999980813411172309466486209096083580383953843807594394921074823100000999999953464220049555184872911196402280419844748831138408166150780000100000675976031021650868131888748120106612036972785203923604894274,
100000026062462251450852623109342865614087807406870214028461281460000010000016711103198705519644819742268206320166457303737552127364726000000999999967898134810651529715862992898275344318154254984737011559720000099999996789813481065152971586299289827534431815425498473701155972000009999999678981348106515297158629928982753443181542549847370115597200001000008653024681079546505101146757972864568315645473611935498676440000099999996789813481065152971586299289827534431815425498473701155972000009999999678981348106515297158629928982753443181542549847370115597200001000000380963401513652666836920382661534191977949219403305339490740000099999995616531844492167203816596895045207835971970280440723618229000009999999561653184449216720381659689504520783597197028044072361822900000999999956165318444921672038165968950452078359719702804407236182290000099999808404221562631313578616438090621005389935163110549117751381000009999999561653184449216720381659689504520783597197028044072361822900000999999956165318444921672038165968950452078359719702804407236182290000100000212029091699344900763051131335073668496734729405077820174975,
100000024557732544181112713246579129151914986755583766893116194288000010000015237594465333733380478094998094275250319384483165846839745400000999999970606275903682282527796582908630024670759476628170580643250000099999997060627590368228252779658290863002467075947662817058064325000010000086557328221725772579130803479832192486682506952553690677599700000999999970606275903682282527796582908630024670759476628170580643250000099999997060627590368228252779658290863002467075947662817058064325000009999999706062759036822825277965829086300246707594766281705806432500000999999066792075718169915545574227727455634328570344413606811305540000099999996017979687170383345679367764482070500657621662520754867437000009999999601797968717038334567936776448207050065762166252075486743700000999998088056694053095297204792089600578680546208144926291490005900000099999996017979687170383345679367764482070500657621662520754867437000009999999601797968717038334567936776448207050065762166252075486743700000999999960179796871703833456793677644820705006576216625207548674370000099999522492945116908530428648524721348940049888346703941289222968,
100000025128923343411290239147596685068046968917768014476298212826000010000015796933878266850272946225477023469207884579796996680625956200000999999969578273819398962761284374221674726474392058876451752921750000100000865470482008829393814656813929626395047188327750365024003847000009999999695782738193989627612843742216747264743920588764517529217500000999999969578273819398962761284374221674726474392058876451752921750000099999996957827381939896276128437422167472647439205887645175292175000009999999695782738193989627612843742216747264743920588764517529217500000999999565647495585242820814527757037673745544275659645949254536700000099999995865591312699688043072832781777186715229563401037420517124000009999980865328103083883441787267397735298426919275623114581465027600000999999958655913126996880430728327817771867152295634010374205171240000099999995865591312699688043072832781777186715229563401037420517124000009999999586559131269968804307283278177718671522956340103742051712400000999999958655913126996880430728327817771867152295634010374205171240000099999784238759505828135640783175571776460779314155594383684640002,
100000026267859598035791828949261741984338852044787638072937303631000010000016912238846218887470448283379175110520941626713694569460107700001000008652655016686002076736897744310763429251090983672387279433390000099999996752847041710710135161397923617420525359976504518879231667000009999999675284704171071013516139792361742052535997650451887923166700000999999967528470417107101351613979236174205253599765045188792316670000099999996752847041710710135161397923617420525359976504518879231667000009999999675284704171071013516139792361742052535997650451887923166700001000000560349308479079706935171821076242799760911057070135953696720000099999808349423467478419467123945129208615582311827663755698459221000009999999556173374933927309232410393363281802834863483364730432606900000999999955617337493392730923241039336328180283486348336473043260690000099999995561733749339273092324103933632818028348634833647304326069000009999999556173374933927309232410393363281802834863483364730432606900000999999955617337493392730923241039336328180283486348336473043260690000100000306151573762528848278898783973670031268094677690608768504198,
100000131939499840210281571712386990566911375548165645458358360354000010000032663238047576548929763459097066918681523008060513475327280000001000000123644684940552267851307093890654831208980673929131090407030000100000012364468494055226785130709389065483120898067392913109040703000010000001236446849405522678513070938906548312089806739291310904070300001000000123644684940552267851307093890654831208980673929131090407030000100000012364468494055226785130709389065483120898067392913109040703000010000001236446849405522678513070938906548312089806739291310904070300001000002727969926387687936680234746459336775687181926204339828256850000100000018358469233113302385875710180568368939565141960875471273439000010000001835846923311330238587571018056836893956514196087547127343900001000000183584692331133023858757101805683689395651419608754712734390000100000018358469233113302385875710180568368939565141960875471273439000010000001835846923311330238587571018056836893956514196087547127343900001000000183584692331133023858757101805683689395651419608754712734390000100001382812800372563547759585912524196023023599642713055854725419,
100000112724958884466323480554404196692854730865784402420525250819000009999412063232849203106315357235206506411158048002818731672973017500001000001124836010875782579404680173484408152108628694539705585994530000100000112483601087578257940468017348440815210862869453970558599453000010000011248360108757825794046801734844081521086286945397055859945300001000001124836010875782579404680173484408152108628694539705585994530000100000112483601087578257940468017348440815210862869453970558599453000010000011248360108757825794046801734844081521086286945397055859945300000999980729138469750113691766285170224783869982743865004848833498030000100000154779029245465288586644237791343914920477951379481677723547000010000015477902924546528858664423779134391492047795137948167772354700001000001547790292454652885866442377913439149204779513794816777235470000100000154779029245465288586644237791343914920477951379481677723547000010000015477902924546528858664423779134391492047795137948167772354700001000001547790292454652885866442377913439149204779513794816777235470000099989469094536499267666824569863087067519939296906088928918144789]
def waitMat : Pack := ![100000011651415063655530880659513725261624762714146617704403276786000010000008304354139222955639636225507646560075453728276253487932127300000999999984267077898529727150726447574023408738301884786184543674400000099999998426707789852972715072644757402340873830188478618454367440000009999999842670778985297271507264475740234087383018847861845436744000001000003764706484823749383399923225168697722362788190142825177973480000099999998426707789852972715072644757402340873830188478618454367440000009999999842670778985297271507264475740234087383018847861845436744000001000002530132614222783371607139557632474993239691992839059478563400000099999997798204635899269705388591853979343957402447124143097615396000009999999779820463589926970538859185397934395740244712414309761539600000999999977982046358992697053885918539793439574024471241430976153960000100001427912439049537991167063617107318453526346627568168289193645000009999999779820463589926970538859185397934395740244712414309761539600000999999977982046358992697053885918539793439574024471241430976153960000100000960881632380003158105418536262786254457052807158117326928484,
100000003646748024591789124069834989491881680930346123125094345979000010000002599159577379320717240630608933558241342335625948145277610300000999999995075791027858841101414288815140235666796963306643718028070000099999999507579102785884110141428881514023566679696330664371802807000009999999950757910278588411014142888151402356667969633066437180280700000999999429265031631458969017269523787137199595645978457943574193160000099999999507579102785884110141428881514023566679696330664371802807000010000025409413273521124855578273988735918201681870713595186529170700000999999995075791027858841101414288815140235666796963306643718028070000099999999310865431304054445732252449836746845505531778029239204688000009999999931086543130405444573225244983674684550553177802923920468800000999999993108654313040544457322524498367468455055317780292392046880000099999785268545505506047126798514814889684291453250247764881372239000009999999931086543130405444573225244983674684550553177802923920468800001000009623942931754079428457621968586436573451558918120034685177750000099999999310865431304054445732252449836746845505531778029239204688,
99999999388450616116764448857315582360857991918577020256104050053000009999999564128251406001084566624227238518768319748580774570411634300001000000000825775990750640655873754296163692713783159095373621522790000100000000082577599075064065587375429616369271378315909537362152279000010000000008257759907506406558737542961636927137831590953736215227900000999997122910624305196390150603724698556948794410405305255203498260000100000254669131231500428511228686435461527721517326714824855641179000010000000008257759907506406558737542961636927137831590953736215227900001000000000825775990750640655873754296163692713783159095373621522790000100000000115565928344012755787991617491867199955196569423569271194000010000000011556592834401275578799161749186719995519656942356927119400001000000001155659283440127557879916174918671999551965694235692711940000099998911420051771777504815519590579552362410078255687669724502267000010000096319899367244790115581793602629877769960555660339779858428200001000000001155659283440127557879916174918671999551965694235692711940000100000000115565928344012755787991617491867199955196569423569271194,
100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000,
100000000569707945841681130402055649205149277056891030313716347240000010000000406049952932862387567116775535963587785365075306553536547900000999999999230722561719151660621415526865370613052334296818739884760000099999999923072256171915166062141552686537061305233429681873988476000010000025450962588859727961170345255853169551144424423496936747737600000999997762696385434823840893361636942714811273035110877848363872980000099999999923072256171915166062141552686537061305233429681873988476000009999999992307225617191516606214155268653706130523342968187398847600000999999999230722561719151660621415526865370613052334296818739884760000099999999892340946812685905071188275078698434929084350426019659464000009999999989234094681268590507118827507869843492908435042601965946400001000009629757686909165743051011326838856089345794443844002489725520000099999153826778985720281751750896459485204975215202329090753276231000009999999989234094681268590507118827507869843492908435042601965946400000999999998923409468126859050711882750786984349290843504260196594640000099999999892340946812685905071188275078698434929084350426019659464,
100000007175258925256823822016577314906950377635492180880861157138000010000005114047592538378088464290880030617097419469469876226876428800000999999990311237809982597024695728438943896251715289486025254336010000100000253617677413423624148110883849739548075310539753890018922501000009999999903112378099825970246957284389438962517152894860252543360100001000001340356692549978678220804039980963580466096229348452511644170000099999999031123780998259702469572843894389625171528948602525433601000009999999903112378099825970246957284389438962517152894860252543360100000999999990311237809982597024695728438943896251715289486025254336010000099999998644074410572389712627228795833554501965725295585553676895000010000096172750215467627811265717320464046500161608532955978298998300000999999986440744105723897126272287958335545019657252955855536768950000100000509356987410130889931343450114220379509571224832350429968687000009999999864407441057238971262722879583355450196572529558555367689500000999999986440744105723897126272287958335545019657252955855536768950000099999998644074410572389712627228795833554501965725295585553676895,
100000008836910416324210401833256199535170065157110174879030051070000010000006298362318466796674043883609882603666982168043560647298316800001000002533933043795395055744343406878143051398528852173624461936070000099999998806750747114141128793029681969146689713874412074952704706000009999999880675074711414112879302968196914668971387441207495270470600001000002240330760175274281766573244059557004541331572234772449751200000099999998806750747114141128793029681969146689713874412074952704706000009999999880675074711414112879302968196914668971387441207495270470600000999999988067507471141411287930296819691466897138744120749527047060000100000961413495956305092589685295036868971010432478359943751322467000009999999833006821220120418965535062806206051078211832596952200937900000999999983300682122012041896553506280620605107821183259695220093790000100000850345770788612509718664411148227071189703757358229993566962000009999999833006821220120418965535062806206051078211832596952200937900000999999983300682122012041896553506280620605107821183259695220093790000099999998330068212201204189655350628062060510782118325969522009379,
100000028546490546344868085135059778631084222653644198600536567451000010000007688900829326436837569221131750915686414647943211054883786200000999999982897668326653581594860199300087816629684168081970742001460000099999998289766832665358159486019930008781662968416808197074200146000009999999828976683266535815948601993000878166296841680819707420014600000999995163096389421104855834579657307358387480508108468292644535980000099999998289766832665358159486019930008781662968416808197074200146000009999999828976683266535815948601993000878166296841680819707420014600001000008086212623973140278921311777353085970925353703589988074198940000099999998306118183709876741853874998295444042069213375405840720933000009999999830611818370987674185387499829544404206921337540584072093300000999999983061181837098767418538749982954440420692133754058407209330000099998175008433956540767512766797225281225815150680974204970560766000009999999830611818370987674185387499829544404206921337540584072093300000999999983061181837098767418538749982954440420692133754058407209330000099999743719564551284512296212563992450285591930202570118347232033,
100000029977405909286779144492707190117134569008840716627620363284000010000008708762181119722133757533144381781641155931171416159125515100000999999980965501305225795181737340372901126824037088907768176744700000099999998096550130522579518173734037290112682403708890776817674470000009999999809655013052257951817373403729011268240370889077681767447000000999995938100490183009441422443152864781002447424301845901524929720000099999998096550130522579518173734037290112682403708890776817674470000010000080842804569517124925081889184258992811197066244157855089421800000999999980965501305225795181737340372901126824037088907768176744700000099999998035714735258908457335669182349865138302156471848824026678000009999999803571473525890845733566918234986513830215647184882402667800000999999980357147352589084573356691823498651383021564718488240266780000099998468647678617714650076178657162708650259676848813803841267492000009999999803571473525890845733566918234986513830215647184882402667800000999997434491611028335440116943581765047066881631456665613305377780000099999998035714735258908457335669182349865138302156471848824026678,
100000035353193485669310044690222640126608209442367469610694190050000010000012540266214545635464187937289631225520974526865658697248546300000999999973706567801337489155966937106759639834418458939220837828100000099999997370656780133748915596693710675963983441845893922083782810000009999999737065678013374891559669371067596398344184589392208378281000000999998849703457360386621875810681245815401908489396435718463710450000100000807702152344782418648241851515975779413008799444723817002558000009999999737065678013374891559669371067596398344184589392208378281000000999999973706567801337489155966937106759639834418458939220837828100000099999997019839487539787741877772062269174881881032823492420886540000009999999701983948753978774187777206226917488188103282349242088654000000999999970198394875397877418777720622691748818810328234924208865400000099999571817191133439118110007990183952509005276337099646920819720000009999974243328585511442329623646105642401643174202201820492739763900000999999970198394875397877418777720622691748818810328234924208865400000099999997019839487539787741877772062269174881881032823492420886540,
100000039455984051397624495483600753431320105382277689391044600032000010000015464462600197468020649256824650868467691921936888493028524800000999999968166563946303672566256189007790821245506558726355958699090000099999996816656394630367256625618900779082124550655872635595869909000009999999681665639463036725662561890077908212455065587263559586990900001000009175148103801016599986434005476302701140672918925216059144470000099999996816656394630367256625618900779082124550655872635595869909000009999999681665639463036725662561890077908212455065587263559586990900000999999968166563946303672566256189007790821245506558726355958699090000099999996244525485065084805198441214196918179494476829681427246577000009999999624452548506508480519844121419691817949447682968142724657700000999999962445254850650848051984412141969181794944768296814272465770000100000159167452161071149430666046554960105200647253900770499062499000009999999624452548506508480519844121419691817949447682968142724657700000999999962445254850650848051984412141969181794944768296814272465770000099999996244525485065084805198441214196918179494476829681427246577,
100000045643378498879598803349705928049365133495577323018801568063000010000019874426060449591967095277721879111007638503659657107992479300000999999959811716546097658591410579914334961685137246433976779776950000099999995981171654609765859141057991433496168513724643397677977695000010000080631266721925843559178621579673331159808067819419941119744300001000004423013933558282331861768922172118641190846593886189224301970000099999995981171654609765859141057991433496168513724643397677977695000009999999598117165460976585914105799143349616851372464339767797769500000999999959811716546097658591410579914334961685137246433976779776950000099999995075278974156375160237224785305271302420214012214033327455000009999999507527897415637516023722478530527130242021401221403332745500000999997404887253417310107145959137794601128522812032069265398385550000100001683473989960795539496513079160024107988149400715252500537355000009999999507527897415637516023722478530527130242021401221403332745500000999999950752789741563751602372247853052713024202140122140333274550000099999995075278974156375160237224785305271302420214012214033327455,
100000041491349131876061355656602657365361043018887777917332857428000010000016915135530357248258493023194835137534041207857973030396591700000999999965418207623550432801559568296892013067323596820714540115110000100000806873316327003713012801114634989016736299313232873187231259000009999999654182076235504328015595682968920130673235968207145401151100001000002174215808073185592768963809291458646475125618238148244166750000099999996541820762355043280155956829689201306732359682071454011511000009999999654182076235504328015595682968920130673235968207145401151100000999999965418207623550432801559568296892013067323596820714540115110000099999995859897748951810205402855228317028378379749369941073503808000009999974127334411652644575976154422247186992824073856465358001490800000999999958598977489518102054028552283170283783797493699410735038080000100000831432842934949520831778872403601563609725621108701455671698000009999999585989774895181020540285522831702837837974936994107350380800000999999958598977489518102054028552283170283783797493699410735038080000099999995859897748951810205402855228317028378379749369941073503808,
100000036254845013091022391995280587627179933428977873251584673786000010000013182903486754528589759334479995377380722956922339256360791200001000008075804022125787610241087335129511148561913926404931867534120000099999997248906647930091291463575707651299426624439089691453533664000009999999724890664793009129146357570765129942662443908969145353366400000999999338050741418744661828917120419728963527187692730597764030170000099999997248906647930091291463575707651299426624439089691453533664000009999999724890664793009129146357570765129942662443908969145353366400000999999972489066479300912914635757076512994266244390896914535336640000099999742262898641006490467999308125995043857126260506216390613470000009999999684945227343185491364061913184020230726527131150388410237000000999999968494522734318549136406191318402023072652713115038841023700000099999756845796120506714228198451351562486361565246224116897595997000009999999684945227343185491364061913184020230726527131150388410237000000999999968494522734318549136406191318402023072652713115038841023700000099999996849452273431854913640619131840202307265271311503884102370,
100000142325508146388157554078518030935707229596517024390157544311000009999999562722314638794886427630923835386971568597568455601664098900001000000189829332972739406342173674437908510871553125115656319490260000100000018982933297273940634217367443790851087155312511565631949026000010000001898293329727394063421736744379085108715531251156563194902600001000011302533156386302762892779314472457111841334793579831778412700000100000018982933297273940634217367443790851087155312511565631949026000010000001898293329727394063421736744379085108715531251156563194902600001000000189829332972739406342173674437908510871553125115656319490260000100000026686711359744523663848863285232222554998321733774707894418000010000002668671135974452366384886328523222255499832173377470789441800001000000266867113597445236638488632852322225549983217337747078944180000100004230546159966156238864166540777940213980271760942094682704512000010000002668671135974452366384886328523222255499832173377470789441800001000000266867113597445236638488632852322225549983217337747078944180000100000026686711359744523663848863285232222554998321733774707894418,
99999724843886130451445849565555963839583293950821444961042446328000009999493188392761235462171833196265250606142862016302819209968002400001000001040674861708076133926248597105934074384899283785500989874420000100000104067486170807613392624859710593407438489928378550098987442000010000010406748617080761339262485971059340743848992837855009898744200001000014603962464470506744490140642558970545219569228502402602974460000100000104067486170807613392624859710593407438489928378550098987442000010000010406748617080761339262485971059340743848992837855009898744200001000001040674861708076133926248597105934074384899283785500989874420000100000123423111150256953806925967407503536807887517636197067126931000010000012342311115025695380692596740750353680788751763619706712693100001000001234231111502569538069259674075035368078875176361970671269310000100005254321553967245880812015562448964756472865232484436007545525000010000012342311115025695380692596740750353680788751763619706712693100001000001234231111502569538069259674075035368078875176361970671269310000100000123423111150256953806925967407503536807887517636197067126931]
def bothMat : Pack := ![100000031418947112470360311716065855831103999879028938927557845179000010000009136860759278800746957134858911532121331640963891609372368800000999999980326912847495629141456359476366749540292528076926013632690000099999998032691284749562914145635947636674954029252807692601363269000009999999803269128474956291414563594763667495402925280769260136326900001000005941036275727742087042262794128971828852455735070939885869570000099999998032691284749562914145635947636674954029252807692601363269000009999999803269128474956291414563594763667495402925280769260136326900001000002358267062917918605272990861060410878155324606873405399444570000099999997951555198126209773153516931501286075045827619469412392797000009999999795155519812620977315351693150128607504582761946941239279700000999999979515551981262097731535169315012860750458276194694123927970000100001329890379698242690305650968735042231305718203032578012291967000009999999795155519812620977315351693150128607504582761946941239279700000999999979515551981262097731535169315012860750458276194694123927970000100000037691858810455165765856935690405406108309945345717326245637,
100000010400254740295353172877324359995889471721027218060038157123000010000003414484428782618053754289207105333685657789175009182398620800000999999992822981557860275149214794219335472693163236183841292872750000099999999282298155786027514921479421933547269316323618384129287275000009999999928229815578602751492147942193354726931632361838412928727500000999999100695604784058516042470351768132960519648602284257119883540000099999999282298155786027514921479421933547269316323618384129287275000010000040069501518554205281680810582584497553003865526630289214804800000999999976508141614627317995542380662779444912083350166222065309690000099999999207721334854994587583326113721319872518748196223623086244000009999999920772133485499458758332611372131987251874819622362308624400000999999992077213348549945875833261137213198725187481962236230862440000099999799859117471656920000010370228747671884653860986347666385378000009999999920772133485499458758332611372131987251874819622362308624400001000008961767730211159318811576639847259560951571402688289607856800000099999990660073879723197974236228392567899292700828465068312969451,
99999998255906540357067550047081781986538636609439448454155797127000009999999427400567678472146688250510612844704065168722932834921998600001000000001203565800765869043382062494739591714755492578823979815970000100000000120356580076586904338206249473959171475549257882397981597000010000000012035658007658690433820624947395917147554925788239798159700000999995463525813631906144295124275493923816172594878809930982318890000100000401533073609832612206224832653385387432197880905801160842370000010000000012035658007658690433820624947395917147554925788239798159700001000000003939518558717815090843611032530075567482067310922403000210000100000000132862903130658837068570848471716446280003121552921474330000010000000013286290313065883706857084847171644628000312155292147433000001000000001328629031306588370685708484717164462800031215529214743300000099998986174824817597689527597796522437176224382613541142107992536000010000089710191458939159613064290871947635266891839519415825917376600001000000001328629031306588370685708484717164462800031215529214743300000100000001566279333217597100394039472874196013048107977963314727279,
100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000,
100000001624764783409218181688399639534331725526749276209703706871000010000000533422900872867498567782100661626068827674515133093532358000000999999998878780654334630379595052428800327183358522854783942295210000099999999887878065433463037959505242880032718335852285478394229521000010000040130059509518948833984613164679146097905818393339715709029400000999996472481521305494156193473778266785173714662673992147607157400000099999999887878065433463037959505242880032718335852285478394229521000009999999988787806543346303795950524288003271833585228547839422952100000999999996330018335656061930740881451334620750818959950180695437300000099999999876227409239640163873155732184797788255150787674345879787000009999999987622740923964016387315573218479778825515078767434587978700001000008968452790955005774574474936031894340108935428602796835792240000099999211891923127049647265805989316556747439629652528241133015750000009999999987622740923964016387315573218479778825515078767434587978700000999999998762274092396401638731557321847977882551507876743458797870000099999998540883524605024910499239134263109805867565072245816972298,
100000020463305977550277063517857949357751090821608151129085212288000010000006718262327849041822916328837633407385999058995626994447378900000999999985878660854430607291120851029917935369062325963072416491640000100000400000583115199086030998711506903221797628564244226004509937000009999999858786608544306072911208510299179353690623259630724164916400001000002114527665951894334711977679567425381857607611686361213078570000099999998587866085443060729112085102991793536906232596307241649164000009999999858786608544306072911208510299179353690623259630724164916400000999999953777950817048008672127815498978978040319278749648390122180000099999998441130419475963092781168105886268881806510820767744017499000010000089541018210573690038635550597689090510444490289337308171693500000999999984411304194759630927811681058862688818065108207677440174990000100000474094291984269982409908283641878652046989962636494100458425000009999999844113041947596309278116810588626888180651082076774401749900000999999984411304194759630927811681058862688818065108207677440174990000099999981622972631003984661465056334065423073375297478461922024897,
100000025202212718612240687389063134329115351923955572260708871246000010000008274082226578708958349223999366157909255524911919073809265900001000003996735601534978988739511060923392411647021307440082112846350000099999998260843123741873572064479688427812903979799096089448423862000009999999826084312374187357206447968842781290397979909608944842386200001000003533805848519605883125509641659597820380665017899470660522080000099999998260843123741873572064479688427812903979799096089448423862000009999999826084312374187357206447968842781290397979909608944842386200000999999943073816270113428575115927726766637078205393456927986143580000100000895049177995663668022504848739390688162744835735951189739888000009999999808012630940273072893051086838605194010644366334585204045100000999999980801263094027307289305108683860519401064436633458520404510000100000791606102093119787899166429633166503718683378786396500364673000009999999808012630940273072893051086838605194010644366334585204045100000999999980801263094027307289305108683860519401064436633458520404510000099999977367207752388761827510012056589432903832156275545979612303,
100000011845835531313036823050237946443549419706058383508619866538000009999981455124082406046303785579223350362840253943344176521458861500001000000031005813019698472066399100997917626389625606763173253648890000100000003100581301969847206639910099791762638962560676317325364889000010000000310058130196984720663991009979176263896256067631732536488900000999992431509691546011977075961334167207913296009297384016248146180000100000003100581301969847206639910099791762638962560676317325364889000010000000310058130196984720663991009979176263896256067631732536488900001000001709514870999792256108891688293419376267144081070993505938590000100000005706388536064448275631723481979688417547727364733415152443000010000000570638853606444827563172348197968841754772736473341515244300001000000057063885360644482756317234819796884175477273647334151524430000099998307575626807762151105133649159698831947355489548542044762716000010000000570638853606444827563172348197968841754772736473341515244300001000000057063885360644482756317234819796884175477273647334151524430000099997046153815272492777028397187334706699898741482167533555900984,
100000021687881883264742008593131478940626218477965438353078987663000009999988436549276332086675756080213521448481680409975717075197791800001000000017820984188623329175710516671094194712176436204812989741350000100000001782098418862332917571051667109419471217643620481298974135000010000000178209841886233291757105166710941947121764362048129897413500000999993643338885490662974741192491502495715797887388058263028070650000100000001782098418862332917571051667109419471217643620481298974135000010000065790351988726965503001341369576719873742263670433537895710700001000000170670992850975603896279086742991386675712222691620793749240000100000003858483713182109911322177744885168853403846967080791884807000010000000385848371318210991132217774488516885340384696708079188480700001000000038584837131821099113221777448851688534038469670807918848070000099998579460869863715606788599792536299181677203233751795354530093000010000000385848371318210991132217774488516885340384696708079188480700000999996024457666834260846094355513409737405926815153191620290240340000100000083939440198540690001580303329572264156100587879316725761565,
100000037019229112924709438666330240994175740631531489802342623917000009999993469949678065598145136283268416146558896213402267428384046300001000000007241112391464583126108566785692388912435313959678580006380000100000000724111239146458312610856678569238891243531395967858000638000010000000072411123914645831261085667856923889124353139596785800063800000999998234998485770144832333829432327217473743358525326063497122760000100000656845532707553780425053218707227018157448524479821937983610000010000000072411123914645831261085667856923889124353139596785800063800001000000136040895130319231343934300283871428345011601260797009743580000100000002690560463097888811773189437138343487478379161368931273178000010000000269056046309788881177318943713834348747837916136893127317800001000000026905604630978888117731894371383434874783791613689312731780000099999606677499411856791074628735342684075157365324630149597024442000009999960127784343334186350988656303322691522675604751345016841240500001000000026905604630978888117731894371383434874783791613689312731780000100000070171157206919658763003214559981226899093893106982495634772,
100000048720083337540728002897955326731973813036576377676971698329000009999997311431021653545273062276320666780159120764572898918828230900000999999999166574925233940062597355044920693491771970960787548151760000099999999916657492523394006259735504492069349177197096078754815176000009999999991665749252339400625973550449206934917719709607875481517600001000008300558328214190591636013013572254291612683236609373589568780000099999999916657492523394006259735504492069349177197096078754815176000009999999991665749252339400625973550449206934917719709607875481517600001000000109611272270450405289569468187727218963061817729152766031440000100000001799203722554069067155350562792536846769388155371313448080000010000000179920372255406906715535056279253684676938815537131344808000001000000017992037225540690671553505627925368467693881553713134480800000099999989234505290187998522468199583032582062849059846416298644247000010000000179920372255406906715535056279253684676938815537131344808000001000000017992037225540690671553505627925368467693881553713134480800000100000059663230552140550012714956415085840752982844999931520960715,
100000066366073134081396834370247879024720831913044602016439145076000010000003104746560099096661464557403910271729906095571279854113004000000999999986989412215084281973099058512590198493193347164899027410100000099999998698941221508428197309905851259019849319334716489902741010000010000065482036268991575030975226787991679911552432780034398272398200001000007024227251456201328431330660445331093153685185142174720686290000099999998698941221508428197309905851259019849319334716489902741010000009999999869894122150842819730990585125901984931933471648990274101000001000000069752912670472721958650861010887654699437472456484993981100000100000000454953837308604562388176963552624737258987276400372317528000010000000045495383730860456238817696355262473725898727640037231752800000999995990422368075525792605015505596411964765366556284816094567550000100001572947374571170284951841887010348978529490546963340400520914000010000000045495383730860456238817696355262473725898727640037231752800001000000004549538373086045623881769635526247372589872764003723175280000100000043816287844065336138252488096465963556265439077181576546853,
100000054524793502248924911606574621422672651518860188508956632030000009999999217162464384481751277070867791565199133500998776878627125500000999999995160854590137268496516623616354972467471668238774396337180000100000655637506927421048962094024390293276512952159907731519616690000009999999951608545901372684965166236163549724674716682387743963371800001000003477824936863046659094933354524079255831005397810953183961060000099999999516085459013726849651662361635497246747166823877439633718000009999999951608545901372684965166236163549724674716682387743963371800001000000096499725239864329411322012098934360126513309798866346310590000100000001357008013344156883116512623771756975745698508272168988762000009999959994429098358813158122988621986032871502336686035340612798900001000000013570080133441568831165126237717569757456985082721689887620000100000779568999485096363325712222789454830248564830836487669523430000010000000135700801334415688311651262377175697574569850827216898876200001000000013570080133441568831165126237717569757456985082721689887620000100000054450323229982525900624903399294508344014369825825440567326,
100000039590672357406044437857582269124683284731926143728614429766000009999994314174472268132142600281474091232901015566907975568063176800001000006566680822887957294554716077806755531750897209280307858851790000100000000546660820388407343029245752017773908884727844176705902206000010000000054666082038840734302924575201777390888472784417670590220600000999999005132504863678287854855797520344669710413921843355238365750000100000000546660820388407343029245752017773908884727844176705902206000010000000054666082038840734302924575201777390888472784417670590220600001000000130232577732926013240216136900165915763144206094751329719160000099999601081954037158096828028036895733009064789398120500491846001000010000000249467106691412212991466329964443732551172976841925470677400001000000024946710669141221299146632996444373255117297684192547067740000099999778966941631282523724504262400347174499418092489179640113622000010000000249467106691412212991466329964443732551172976841925470677400001000000024946710669141221299146632996444373255117297684192547067740000100000067861878201196141799492172808338572738148464239595564049803,
100000060833878289939855676343951739721470926476104207891645907744000009999949642934649614271904916621140501307955268681341255707368060000001000000311151026190465773557400934278995349286985105599931300351930000100000031115102619046577355740093427899534928698510559993130035193000010000003111510261904657735574009342789953492869851055999313003519300001000017832817318684124647289328101339620848847160070814122152779470000100000031115102619046577355740093427899534928698510559993130035193000010000003111510261904657735574009342789953492869851055999313003519300001000001016908445727261665844409464714865002562438571839954827713470000100000035663902891610775811896241510336862417499546766964507690467000010000003566390289161077581189624151033686241749954676696450769046700001000000356639028916107758118962415103368624174995467669645076904670000100003950934080337466825181396207824687347571648498949341636514073000010000003566390289161077581189624151033686241749954676696450769046700001000000356639028916107758118962415103368624174995467669645076904670000100000405423314080088594967353446495931677988260644016147904347169,
99999371305960716093660336939380245067721642971190226470362956324000010000047399280333569200910634420274388250121683067005093435647781100001000000101818917374941831173383227960048419864190132295922625471080000100000010181891737494183117338322796004841986419013229592262547108000010000001018189173749418311733832279600484198641901322959226254710800001000021487379351731828914767870213303552302371416132074651410043650000100000010181891737494183117338322796004841986419013229592262547108000010000001018189173749418311733832279600484198641901322959226254710800000999996744008949523587833318969514911259763204128098625630389651610000099999952357619981255113447872172582851923336251892304043057702750000009999995235761998125511344787217258285192333625189230404305770275000000999999523576199812551134478721725828519233362518923040430577027500000100004731026817240986557254116232613644453922505032310812004670773000009999995235761998125511344787217258285192333625189230404305770275000000999999523576199812551134478721725828519233362518923040430577027500000099998193138655750746930797255551410970778614263558081283124135001]

opaque product_step {a b e : Pack} {X Y : Op} {i j m n k : ℕ}
    (ha : Approx a X i) (hb : Approx b Y j)
    (hc : stepTest a b empty e i j m n k=true) : Approx e (X*Y) k := by
  have ht := approx_step ha hb hc
  rwa [empty_eq,add_zero] at ht

opaque push_mul {X Y : Op} (hq : Approx qPush X (10^45)) (hF : Approx Fp12 Y (10^22)) :
    Approx pushMat (X*Y) (10^46) :=
  product_step (m:=12*D) (n:=8*D) hq hF (by decide +kernel)

opaque wait_mul {X Y : Op} (hq : Approx qWait X (10^45)) (hG : Approx Gp12 Y (10^36)) :
    Approx waitMat (X*Y) (10^46) :=
  product_step (m:=7*D) (n:=8*D) hq hG (by decide +kernel)

opaque both_mul {X Y : Op} (hq : Approx waitMat X (10^46)) (hG : Approx pushMat Y (10^46)) :
    Approx bothMat (X*Y) (5*10^47) :=
  product_step (m:=14*D) (n:=21*D) hq hG (by decide +kernel)

opaque shift_mul {X : Op} (hq : Approx bothMat X (5*10^47)) :
    Approx b1 (signedShift 3*X) (10^48) := by
  rw [← backward_eq]
  exact product_step (m:=D) (n:=11*D) (Approx.zero backward) hq (by decide +kernel)

opaque ambient_bound {X : E} {s : ℝ}
    (hy : ‖Y X-val Y0‖≤1/10^20) (hv : ‖V X s-val V0‖≤1/10^20)
    (hf : ‖U P-rep Fp12‖≤1/10^38) (hg : ‖U (s-P)-rep Gp12‖≤1/10^24) :
    Approx b1 (B X s) (10^48) := by
  have hF : Approx Fp12 (U P) (10^22) := by
    apply le_trans hf
    norm_num [D]
  have hG : Approx Gp12 (U (s-P)) (10^36) := by
    apply le_trans hg
    norm_num [D]
  exact shift_mul (both_mul (wait_mul (hit_wait_approx hv) hG) (push_mul (hit_push_approx hy) hF))


end
end Metronome.Certified.HalfStep.Concrete.Rows
end

/- PowerFinal -/
section
namespace Metronome.Certified.HalfStep.Concrete.Rows
open ReturnPower
noncomputable section

opaque geometric_bound {X : Op} (h : Approx b1 X (10^48)) : ‖X^256‖<1 := by
  have hc := power256 (power128 (power64 (power32 (power16 (power8 (power4 (power2 h)))))))
  have hct : Approx b256 (X^256) 3411525068593902421150841137778276873794769251713927280513 := by
    simpa only [←pow_mul] using hc
  exact final_contraction (m:=D/4) hct (by decide +kernel) (by decide +kernel)

opaque return_power {X : E} {s : ℝ}
    (hy : ‖Y X-val Y0‖≤1/10^20) (hv : ‖V X s-val V0‖≤1/10^20)
    (hf : ‖U P-rep Fp12‖≤1/10^38) (hg : ‖U (s-P)-rep Gp12‖≤1/10^24) :
    ‖B X s^256‖<1 :=
  geometric_bound (ambient_bound hy hv hf hg)


end
end Metronome.Certified.HalfStep.Concrete.Rows
end

/- LinearEnergy -/
section
namespace Metronome.Certified.HalfStep.Concrete
open Set Filter
open scoped Topology BigOperators
noncomputable section

def res (X : E) (i : Fin 7) := -(3/5)*X.2.2 i-X.2.1 i
def acc (X : E) := (-X.1.2-35*X.1.1-∑ i, res X i)*(32/25)
def localEnergy (X : E) (i : Fin 7) :=
  (X.2.1 i)^2+(X.2.2 i+X.1.2/32)^2
def energy (X : E) : ℝ :=
  (∑ i, localEnergy X i)+25/1024*X.1.2^2+35/32*X.1.1^2

opaque generator_formula (X : E) :
    L X = ((X.1.2,acc X),(X.2.2,fun i => res X i-acc X/32)) := by
  have hr (i : Fin 7) : affineResid c τ X waitModes i = res X i := by
    have hw : driveSign (waitModes i)=0 := by fin_cases i <;> rfl
    simp [affineResid,hw,res,c]
  have hg : affineBeamNumerator c d K τ X waitModes / (1-μ*(↑(7:ℕ):ℝ))=acc X := by
    simp only [affineBeamNumerator,hr,acc,μ,d,K]
    push_cast
    ring
  rw [← field_wait_eq]
  simp only [field,coupledAffineField,hg,hr]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext i
  unfold μ
  ring

opaque velocity_deriv (X : E) (i : Fin 7) (t : ℝ) :
    HasDerivAt (fun s => (U s X).2.2 i) (res (U t X) i-acc (U t X)/32) t := by
  have h := U_deriv X t
  rw [generator_formula] at h
  exact hasDerivAt_pi.mp h.snd.snd i

opaque angle_deriv (X : E) (i : Fin 7) (t : ℝ) :
    HasDerivAt (fun s => (U s X).2.1 i) ((U t X).2.2 i) t := by
  have h := U_deriv X t
  rw [generator_formula] at h
  exact hasDerivAt_pi.mp h.snd.fst i

opaque energy_deriv (X : E) (t : ℝ) :
    HasDerivAt (fun s => energy (U s X))
      (-(6/5)* (∑ i, ((U t X).2.2 i)^2) - ((U t X).1.2)^2/16) t := by
  let Z := U t X
  have h := U_deriv X t
  rw [generator_formula] at h
  have hz : HasDerivAt (fun s => (U s X).1.1) (Z.1.2) t := h.fst.fst
  have hw : HasDerivAt (fun s => (U s X).1.2) (acc Z) t := h.fst.snd
  have hp (i : Fin 7) : HasDerivAt (fun s => localEnergy (U s X) i)
      (-(6/5)*(Z.2.2 i)^2+Z.1.2/16*res Z i) t := by
    have hu := (angle_deriv X i t).pow 2
    have hv := ((velocity_deriv X i t).add (hw.div_const 32)).pow 2
    convert hu.add hv using 1 <;> try rfl
    dsimp only [Z,res,Pi.add_apply]
    ring
  have ha := HasDerivAt.fun_sum (u:=Finset.univ) (A:=fun i s => localEnergy (U s X) i)
    (A':=fun i => -(6/5)*(Z.2.2 i)^2+Z.1.2/16*res Z i) (fun i _ => hp i)
  have hb := (ha.add ((hw.pow 2).const_mul (25/1024))).add ((hz.pow 2).const_mul (35/32))
  convert hb using 1 <;> try rfl
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  dsimp only [Z,acc]
  ring

opaque linear_decay (X : E) {t : ℝ} (ht : 0≤t) : energy (U t X) ≤ energy X := by
  have h : Antitone (fun s => energy (U s X)) := by
    apply antitone_of_hasDerivAt_nonpos (energy_deriv X)
    intro s
    have hm : 0 ≤ ∑ i, ((U s X).2.2 i)^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    change -(6/5)* (∑ i, ((U s X).2.2 i)^2) - ((U s X).1.2)^2/16 ≤ 0
    linarith only [hm,sq_nonneg ((U s X).1.2)]
  simpa only [U,zero_smul,NormedSpace.exp_zero,ContinuousLinearMap.one_apply] using h ht

opaque energy_bounds {Z : E} (hz : energy Z ≤ 36) (i : Fin 7) :
    |Z.2.1 i| ≤ 6 ∧ |Z.2.2 i| ≤ 7 := by
  have hs : localEnergy Z i ≤ ∑ j, localEnergy Z j :=
    Finset.single_le_sum (f:=localEnergy Z) (fun j _ => by unfold localEnergy; positivity)
      (Finset.mem_univ i)
  have h : (Z.2.1 i)^2+(Z.2.2 i+Z.1.2/32)^2+25/1024*Z.1.2^2 ≤ 36 := by
    unfold energy at hz
    change (Z.2.1 i)^2+(Z.2.2 i+Z.1.2/32)^2 ≤ _ at hs
    linarith only [hz,hs,sq_nonneg Z.1.1]
  constructor
  · rw [abs_le]
    constructor <;> nlinarith only [h,sq_nonneg (Z.2.2 i+Z.1.2/32),sq_nonneg Z.1.2,
      sq_nonneg (Z.2.1 i-6),sq_nonneg (Z.2.1 i+6)]
  · have hv : (Z.2.2 i)^2 ≤ (26/25)*36 := by
      nlinarith only [h,sq_nonneg (Z.2.1 i),sq_nonneg (Z.2.2 i+26*Z.1.2/32)]
    rw [abs_le]
    constructor <;> nlinarith only [hv,sq_nonneg (Z.2.2 i-7),sq_nonneg (Z.2.2 i+7)]

end
end Metronome.Certified.HalfStep.Concrete
end

/- SeedExact -/
section
namespace Metronome.Certified.HalfStep.Concrete
open Set Filter
open scoped Topology BigOperators
noncomputable section

/-- Rational evaluations of the linear generator at rounded nominal data.
The constants below are definitions only. Their values and the actual energy
bound at each nominal vector are verified by rational arithmetic in Lean. -/
def Xder1 : E :=
  ((-74976935345500/125000000000000,-251510918838752/125000000000000),
   (![17176845414750/125000000000000,15089801101250/125000000000000,-9108698691375/125000000000000,-15195923419000/125000000000000,-25506462288125/125000000000000,3817500889000/125000000000000,19417169906375/125000000000000],
    ![122553608964861/125000000000000,-25113033639414/125000000000000,-9902662530339/125000000000000,9280528126611/125000000000000,37518992192086/125000000000000,32277036567061/125000000000000,12583600704011/125000000000000]))

opaque Xder1_eq : L (Xseed-e0) = Xder1 := by
  have h : acc (Xseed-e0) = Xder1.1.2 := by
    norm_num [acc,res,Xseed,e0,Xder1,Fin.sum_univ_succ]
  rw [generator_formula,h]
  refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ ?_)
  · norm_num [Xseed,e0,Xder1]
  · funext i
    fin_cases i <;> norm_num [Xseed,e0,Xder1]
  · funext i
    fin_cases i <;> norm_num [res,Xseed,e0,Xder1]

def Xder2 : E :=
  ((-31438864854844000/15625000000000000,478226036972008512/15625000000000000),
   (![15319201120607625/15625000000000000,-3139129204926750/15625000000000000,-1237832816292375/15625000000000000,1160066015826375/15625000000000000,4689874024010750/15625000000000000,4034629570882625/15625000000000000,1572950088001375/15625000000000000],
    ![-26283190004583591/15625000000000000,-14947311270075466/15625000000000000,-13063276629177966/15625000000000000,-13741112837496091/15625000000000000,-14570180283766091/15625000000000000,-17842529009029841/15625000000000000,-18315479946472966/15625000000000000]))

opaque Xder2_eq : L Xder1 = Xder2 := by
  have h : acc Xder1 = Xder2.1.2 := by
    norm_num [acc,res,Xder1,Xder2,Fin.sum_univ_succ]
  rw [generator_formula,h]
  refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ ?_)
  · norm_num [Xder1,Xder2]
  · funext i
    fin_cases i <;> norm_num [Xder1,Xder2]
  · funext i
    fin_cases i <;> norm_num [res,Xder1,Xder2]

opaque energyX : energy (L (L (Xseed-e0))) ≤ 30 := by
  rw [Xder1_eq,Xder2_eq]
  norm_num [energy,localEnergy,Xder2,Fin.sum_univ_succ]


def Yder1 : E :=
  ((-52320132113000/125000000000000,569743596115808/125000000000000),
   (![37610405379625/125000000000000,7918335436500/125000000000000,-12968953371750/125000000000000,-15348217680500/125000000000000,-20174618948875/125000000000000,7606139667000/125000000000000,19220066037125/125000000000000],
    ![-45979837058144/125000000000000,-48839464438519/125000000000000,-31098807597319/125000000000000,-13298360351069/125000000000000,13157362838831/125000000000000,3114851150556/125000000000000,-16909597185894/125000000000000]))

opaque Yder1_eq : L Yseed = Yder1 := by
  have h : acc Yseed = Yder1.1.2 := by
    norm_num [acc,res,Yseed,Yder1,Fin.sum_univ_succ]
  rw [generator_formula,h]
  refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ ?_)
  · norm_num [Yseed,Yder1]
  · funext i
    fin_cases i <;> norm_num [Yseed,Yder1]
  · funext i
    fin_cases i <;> norm_num [res,Yseed,Yder1]

def Yder2 : E :=
  ((71217949514476000/15625000000000000,192225899643741152/15625000000000000),
   (![-5747479632268000/15625000000000000,-6104933054814875/15625000000000000,-3887350949664875/15625000000000000,-1662295043883625/15625000000000000,1644670354853875/15625000000000000,389356393819500/15625000000000000,-2113699648236750/15625000000000000],
    ![-7259872256959236/15625000000000000,-3333891460540486/15625000000000000,-2053529622599236/15625000000000000,-3091155127474236/15625000000000000,-4472034208169861/15625000000000000,-7191440658533611/15625000000000000,-7141347829565486/15625000000000000]))

opaque Yder2_eq : L Yder1 = Yder2 := by
  have h : acc Yder1 = Yder2.1.2 := by
    norm_num [acc,res,Yder1,Yder2,Fin.sum_univ_succ]
  rw [generator_formula,h]
  refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ ?_)
  · norm_num [Yder1,Yder2]
  · funext i
    fin_cases i <;> norm_num [Yder1,Yder2]
  · funext i
    fin_cases i <;> norm_num [res,Yder1,Yder2]

opaque energyY : energy (L (L Yseed)) ≤ 30 := by
  rw [Yder1_eq,Yder2_eq]
  norm_num [energy,localEnergy,Yder2,Fin.sum_univ_succ]


end
end Metronome.Certified.HalfStep.Concrete
end

/- SeedTransfer -/
section
namespace Metronome.Certified.HalfStep.Concrete
open Set Filter
open scoped Topology BigOperators
noncomputable section

opaque shifted_square {x y : ℝ} (h : |x-y| ≤ 1/1000) :
    x^2 ≤ 11/10*y^2+1/1000 := by
  have h' : (x-y)^2 ≤ (1/1000:ℝ)^2 := by
    rw [← sq_abs (x-y)]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  nlinarith only [h',sq_nonneg (10*(x-y)-y)]

opaque energy_near {X Z : E} (h : ‖X-Z‖ ≤ 1/10000)
    (hz : energy Z ≤ 30) : energy X ≤ 36 := by
  have hw : |X.1.2-Z.1.2| ≤ 1/10000 := (coordBounds h).1.2
  have hv : |X.1.1-Z.1.1| ≤ 1/10000 := (coordBounds h).1.1
  have hsum : ∑ i, localEnergy X i ≤ ∑ i, (11/10*localEnergy Z i+2/1000) := by
    refine Finset.sum_le_sum ?_
    intro i _
    have ha : |X.2.1 i-Z.2.1 i| ≤ 1/1000 := ((coordBounds h).2.1 i).trans (by norm_num)
    have hb : |(X.2.2 i+X.1.2/32)-(Z.2.2 i+Z.1.2/32)| ≤ 1/1000 := by
      rw [abs_le]
      constructor <;> linarith only [speedDiff h i,abs_le.mp hw]
    unfold localEnergy
    linarith only [shifted_square ha,shifted_square hb]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at hsum
  have hw' := shifted_square (hw.trans (show (1:ℝ)/10000 ≤ 1/1000 by norm_num))
  have hv' := shifted_square (hv.trans (show (1:ℝ)/10000 ≤ 1/1000 by norm_num))
  unfold energy at hz ⊢
  norm_num only [Nat.cast_ofNat] at hsum
  linarith only [hsum,hw',hv',hz]

opaque energy_transfer {X Z : E} (h : ‖X-Z‖ ≤ 10^(-8:ℤ)) (hL : ‖L‖ ≤ 61)
    (hz : energy (L (L Z)) ≤ 30) : energy (L (L X)) ≤ 36 := by
  refine energy_near ?_ hz
  rw [← map_sub,← map_sub]
  have hb {u : E} {b : ℝ} (hu : ‖u‖ ≤ b) : ‖L u‖ ≤ 61*b :=
    (L.le_opNorm u).trans (mul_le_mul hL hu (norm_nonneg _) (by norm_num))
  exact (hb (hb h)).trans (by norm_num)

end
end Metronome.Certified.HalfStep.Concrete
end

/- Chord -/
section
namespace Metronome.Certified.HalfStep.Concrete
open Set Filter
open scoped Topology
noncomputable section

/-- A positive margin at the two endpoints and an upper bound on the
second derivative suffice throughout a whole flight. -/
opaque above_chord {f g h : ℝ → ℝ} {t m M : ℝ}
    (ht : 0<t) (hm : M*t^2/8 < m) (hM : 0 ≤ M)
    (hf : ∀ s, HasDerivAt f (g s) s) (hg : ∀ s, HasDerivAt g (h s) s)
    (hh : ∀ s, 0 ≤ s → h s ≤ M) (h₀ : m ≤ f 0) (h₁ : m ≤ f t)
    (e : Frame) : 0 < f ((e:ℝ)*t) := by
  let F := fun s => f s + M/2*s*(t-s)
  let G := fun s => g s + M/2*(t-2*s)
  have hF (s : ℝ) : HasDerivAt F (G s) s := by
    have hi := hasDerivAt_id' s
    have ha := (hf s).add ((hi.const_mul (M/2)).mul (hi.const_sub t))
    rw [show G s = g s + ((M/2*1)*(t-s)+(M/2*s)*(-1)) by unfold G; ring]
    exact ha
  have hG (s : ℝ) : HasDerivAt G (h s-M) s := by
    have hi := hasDerivAt_id' s
    have ha := (hg s).add (((hi.const_mul 2).const_sub t).const_mul (M/2))
    rw [show h s-M = h s + M/2*(-(2*1)) by ring]
    exact ha
  have hc : ConcaveOn ℝ (Icc 0 t) F := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (f':=G) (f'':=fun s => h s-M) (convex_Icc _ _)
    · exact fun s _ => (hF s).continuousAt.continuousWithinAt
    · exact fun s _ => (hF s).hasDerivWithinAt
    · exact fun s _ => (hG s).hasDerivWithinAt
    · exact fun s hs => sub_nonpos.mpr (hh s (interior_subset hs).1)
  have h0 := e.property.1
  have h1 := sub_nonneg.mpr e.property.2
  have h2 := hc.2 (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le)
    h1 h0 (sub_add_cancel _ _)
  simp only [F,smul_eq_mul,mul_zero,zero_mul,zero_add,add_zero,sub_self] at h2
  have h3 : m ≤ (1-e.val)*f 0 + e.val*f t := by
    nlinarith only [mul_le_mul_of_nonneg_left h₀ h1, mul_le_mul_of_nonneg_left h₁ h0]
  have h4 : M/2*(e.val*t)*(t-e.val*t) ≤ M*t^2/8 := by
    nlinarith only [mul_nonneg hM (sq_nonneg (t-2*e.val*t))]
  linarith only [h2,h3,h4,hm]

opaque below_chord {f g h : ℝ → ℝ} {t m M : ℝ}
    (ht : 0<t) (hm : M*t^2/8 < m) (hM : 0 ≤ M)
    (hf : ∀ s, HasDerivAt f (g s) s) (hg : ∀ s, HasDerivAt g (h s) s)
    (hh : ∀ s, 0 ≤ s → -M ≤ h s) (h₀ : f 0 ≤ -m) (h₁ : f t ≤ -m)
    (e : Frame) : f ((e:ℝ)*t) < 0 := by
  have h₂ := above_chord (f:=fun s => -f s) (g:=fun s => -g s) (h:=fun s => -h s)
    ht hm hM (fun s => (hf s).neg) (fun s => (hg s).neg)
    (fun s hs => by linarith [hh s hs]) (by linarith) (by linarith) e
  exact neg_pos.mp h₂

end
end Metronome.Certified.HalfStep.Concrete
end

/- ClosedSigns -/
section
namespace Metronome.Certified.HalfStep.Concrete
open Set Filter
open scoped Topology BigOperators
noncomputable section

def motion (Z g : E) (t : ℝ) := U t Z + g

opaque motion_angle (Z g : E) (i : Fin 7) (t : ℝ) :
    HasDerivAt (fun s => (motion Z g s).2.1 i) ((U t (L Z)).2.1 i) t :=
  (hasDerivAt_pi.mp (U_deriv_right Z t).snd.fst i).add_const _

opaque motion_speed (Z g : E) (i : Fin 7) (t : ℝ) :
    HasDerivAt (fun s => (motion Z g s).2.2 i) ((U t (L Z)).2.2 i) t :=
  (hasDerivAt_pi.mp (U_deriv_right Z t).snd.snd i).add_const _

opaque motion_angle_second (Z : E) (i : Fin 7) (t : ℝ) :
    HasDerivAt (fun s => (U s (L Z)).2.1 i) ((U t (L (L Z))).2.1 i) t :=
  hasDerivAt_pi.mp (U_deriv_right (L Z) t).snd.fst i

opaque motion_speed_second (Z : E) (i : Fin 7) (t : ℝ) :
    HasDerivAt (fun s => (U s (L Z)).2.2 i) ((U t (L (L Z))).2.2 i) t :=
  hasDerivAt_pi.mp (U_deriv_right (L Z) t).snd.snd i

/-- Interpolate the actual linear orbit, using the decreasing mechanical
energy of its second derivative. No discretization of time occurs here. -/
opaque continuous_signs {Z g : E} {t : ℝ}
    (ht : 0<t) (ht' : t≤281/1000) (he : energy (L (L Z))≤36)
    (h₀ : Margin (motion Z g 0)) (h₁ : Margin (motion Z g t)) (e : Frame) :
    Signs (motion Z g ((e:ℝ)*t)) := by
  have hb : t^2 ≤ (281/1000:ℝ)^2 := pow_le_pow_left₀ ht.le ht' 2
  have ha : 6*t^2/8 < 3/50 := by linarith only [hb]
  have hv : 7*t^2/8 < 2/25 := by linarith only [hb]
  have hu (i : Fin 7) (s : ℝ) (hs : 0≤s) :=
    energy_bounds ((linear_decay (L (L Z)) hs).trans he) i
  have ha' (i : Fin 7) (s : ℝ) (hs : 0≤s) := abs_le.mp (hu i s hs).1
  have hv' (i : Fin 7) (s : ℝ) (hs : 0≤s) := abs_le.mp (hu i s hs).2
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact above_chord ht hv (by norm_num) (motion_speed Z g 0) (motion_speed_second Z 0)
      (fun s hs => (hv' 0 s hs).2) h₀.v0 h₁.v0 e
  · exact below_chord ht hv (by norm_num) (motion_speed Z g 3) (motion_speed_second Z 3)
      (fun s hs => (hv' 3 s hs).1) h₀.v3 h₁.v3 e
  · exact above_chord ht ha (by norm_num) (motion_angle Z g 1) (motion_angle_second Z 1)
      (fun s hs => (ha' 1 s hs).2) h₀.a1 h₁.a1 e
  · exact above_chord ht ha (by norm_num) (motion_angle Z g 2) (motion_angle_second Z 2)
      (fun s hs => (ha' 2 s hs).2) h₀.a2 h₁.a2 e
  · exact below_chord ht ha (by norm_num) (motion_angle Z g 4) (motion_angle_second Z 4)
      (fun s hs => (ha' 4 s hs).1) h₀.a4 h₁.a4 e
  · exact below_chord ht ha (by norm_num) (motion_angle Z g 5) (motion_angle_second Z 5)
      (fun s hs => (ha' 5 s hs).1) h₀.a5 h₁.a5 e
  · exact below_chord ht ha (by norm_num) (motion_angle Z g 6) (motion_angle_second Z 6)
      (fun s hs => (ha' 6 s hs).1) h₀.a6 h₁.a6 e

end
end Metronome.Certified.HalfStep.Concrete
end

/- SignTransfer -/
section
namespace Metronome.Certified.HalfStep.Concrete
open Set Filter
open scoped Topology BigOperators
noncomputable section

/-- Reduce all closed-time guard inequalities to the two end states
and elementary rational estimates at fixed nominal vectors. -/
opaque AffineInput.mk' (X : E) (s : ℝ)
    (hes : P<s) (hst : s-P≤281/1000) (hX0 : X.2.1 0=0)
    (hx : ‖X-Xseed‖≤10^(-8:ℤ)) (hy : ‖Y X-Yseed‖≤10^(-8:ℤ))
    (hclose : V X s=signedShift 4 X) (hp : ‖B X s^256‖<1) (hL : ‖L‖≤61) :
    AffineInput X s := by
  have heX : energy (L (L (X-e0))) ≤ 36 := by
    apply energy_transfer (Z:=Xseed-e0) _ hL energyX
    rwa [sub_sub_sub_cancel_right]
  have heY := energy_transfer hy hL energyY
  obtain ⟨hb,hY⟩ := marginY hy
  have hX := marginX hx
  have hV : Margin (V X s) := by rw [hclose]; exact marginV hx
  refine ⟨hes,hX0,hb,hclose,?_,?_,hp⟩
  · intro e
    rw [push_eq]
    refine continuous_signs (g:=e0) P_pos (by norm_num [P]) heX ?_ ?_ e
    · simpa [motion,U] using hX
    · rw [motion,← push_eq]
      exact hY
  · intro e
    have h := continuous_signs (g:=0) (sub_pos.mpr hes) hst heY
      (by simpa [motion,U] using hY)
      (by simpa only [V,wait_eq,motion,add_zero] using hV) e
    simpa only [wait_eq,motion,add_zero] using h

end
end Metronome.Certified.HalfStep.Concrete
end

/- HalfStepArcs -/
section
namespace Metronome.Certified.HalfStep
open Set Filter
open scoped Topology ContDiff
noncomputable section

structure Arc (a : Parameters) (q : Modes 7) (y : ℝ → State 7) (t : ℝ) : Prop where
  positive : 0<t
  ode : ∀ s ∈ Icc (0:ℝ) t, HasDerivAt y (General.field a (y s) q) s
  signs : ∀ s ∈ Icc (0:ℝ) t, Signs (y s)
  bounded : ∀ s ∈ Icc (0:ℝ) t, ∀ i, |(y s).2.1 i| < Real.pi

opaque exists_physical_arc {μ c d K τ : ℝ} {q : Modes 7} {X : State 7} {t : ℝ}
    (C : FlightChart μ c d K τ q X t) (hμ : 0<μ) (ht : 0<t) (b : ℝ)
    (hs : ∀ s : Frame, Signs (coupledAffineFlight μ c d K τ q X (s*t))) :
    ∀ᶠ p in 𝓝 (((0:ℝ),X),t), 0<p.1.1 →
      ∃ y : ℝ → State 7, y 0=scaleState p.1.1 μ p.1.2 ∧
        y p.2=scaleState p.1.1 μ (C.endpoint p) ∧
        Arc (resonantParams 7 p.1.1 μ c d K τ b) q y p.2 := by
  let p₀ : FlightData 7 := ((0,X),t)
  let Y := fun z : FlightData 7 × Frame => C.family z.1 z.2
  have hc (s : Frame) : ContinuousAt Y (p₀,s) := by
    have hg : ContinuousAt (fun z : FlightData 7 × Frame => (C.family z.1,z.2)) (p₀,s) :=
      (C.smooth.continuousAt.comp (f:=fun z : FlightData 7 × Frame => z.1) (continuousAt_fst (p:=(p₀,s)))).prodMk continuousAt_snd
    exact continuous_eval.continuousAt.comp hg
  have hu : ∀ᶠ p in 𝓝 p₀, ∀ s ∈ (univ : Set Frame),
      Signs (C.family p s) ∧ ∀ i, |p.1.1 * (C.family p s).2.1 i| < Real.pi := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro s _
    have hy : Signs (Y (p₀,s)) := by
      change Signs (C.family ((0,X),t) s)
      rw [C.affine.self_of_nhds s]
      exact hs s
    apply Filter.Eventually.and
    · exact (hc s).tendsto.eventually (signs_open.eventually_mem hy)
    · apply Filter.eventually_all.mpr
      intro i
      have hA : ContinuousAt (fun z : FlightData 7 × Frame =>
          |z.1.1.1 * (Y z).2.1 i|) (p₀,s) := by
        have h := hc s
        fun_prop
      apply hA.eventually_lt continuousAt_const
      simpa [p₀] using Real.pi_pos
  have ht' : ∀ᶠ p in 𝓝 p₀, 0<p.2 :=
    continuousAt_const.eventually_lt continuousAt_snd ht
  filter_upwards [hu,ht',C.solves] with p hp hp' hS
  intro ha
  obtain ⟨y,hx,hz,hd⟩ := hS.physical b ha.ne' hμ.ne' hp'
  have he : y p.2=scaleState p.1.1 μ (C.endpoint p) := by
    simpa only [FlightChart.endpoint,one_mul] using hz ⟨1,zero_le_one,le_rfl⟩
  have hw (s : ℝ) (h : s∈Icc (0:ℝ) p.2) : Signs (y s) ∧ ∀ i, |(y s).2.1 i|<Real.pi := by
    let u : Frame := ⟨s/p.2,div_nonneg h.1 hp'.le,(div_le_one hp').mpr h.2⟩
    have hu := hz u
    rw [show (u:ℝ)*p.2=s from div_mul_cancel₀ s hp'.ne'] at hu
    rw [hu]
    exact ⟨signs_under_scale _ μ ha (hp u trivial).1, (hp u trivial).2⟩
  exact ⟨y,hx,he,hp',hd,fun s h => (hw s h).1,fun s h => (hw s h).2⟩

namespace Arc
variable {a : Parameters} {q : Modes 7} {y : ℝ → State 7} {t : ℝ}
  (H : Arc a q y t)
include H

opaque angle_derivative (s : ℝ) (hs : s∈Icc (0:ℝ) t) (i : Fin 7) :
    HasDerivAt (fun u => (y u).2.1 i) ((y s).2.2 i) s := by
  let P := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 7 => ℝ) i)
  exact P.hasFDerivAt.comp_hasDerivAt s (H.ode s hs).snd.fst

opaque strict0 : StrictMonoOn (fun u => (y u).2.1 0) (Icc (0:ℝ) t) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact fun s hs => (H.angle_derivative s hs 0).continuousAt.continuousWithinAt
  · intro s hs
    have hm := interior_subset hs
    rw [(H.angle_derivative s hm 0).deriv]
    exact (H.signs s hm).v0

opaque strict3 : StrictAntiOn (fun u => (y u).2.1 3) (Icc (0:ℝ) t) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · exact fun s hs => (H.angle_derivative s hs 3).continuousAt.continuousWithinAt
  · intro s hs
    have hm := interior_subset hs
    rw [(H.angle_derivative s hm 3).deriv]
    exact (H.signs s hm).v3

end Arc
end
end Metronome.Certified.HalfStep
end

/- HalfStepLegality -/
section
namespace Metronome.Certified.HalfStep
open Set Filter
open scoped Topology ContDiff
noncomputable section

/-- A smooth flight is followed immediately by the transverse physical
reset. This declaration is stated directly in the official predicates. -/
structure Legal (a : Parameters) (q r : Modes 7) (y : ℝ → State 7) (t : ℝ) : Prop where
  positive : 0<t
  ode : ∀ s ∈ Icc (0:ℝ) t, HasDerivAt y (General.field a (y s) q) s
  closed : ∀ s ∈ Icc (0:ℝ) t, General.Admissible a (y s) q
  right : ∀ s ∈ Ico (0:ℝ) t, General.RightAdmissible a (y s) q
  reset : ∀ i, General.Reset a ((y t).2.1 i) ((y t).2.2 i) (q i) (r i)
  bounded : ∀ s ∈ Icc (0:ℝ) t, ∀ i, |(y s).2.1 i| < Real.pi

opaque push_closed {a : Parameters} {x : State 7} (h : Signs x)
    (hl : 0≤x.2.1 0) (hu : x.2.1 0≤a.escapementAngle) (h3 : 0<x.2.1 3) :
    General.Admissible a x pushModes := by
  intro i
  fin_cases i
  · exact ⟨hl,hu⟩
  · exact h.a1.le
  · exact h.a2.le
  · exact h3.le
  · exact h.a4.le
  · exact h.a5.le
  · exact h.a6.le

opaque push_right {a : Parameters} {x : State 7} (h : Signs x)
    (hl : 0≤x.2.1 0) (hu : x.2.1 0<a.escapementAngle) (h3 : 0<x.2.1 3) :
    General.RightAdmissible a x pushModes := by
  intro i
  fin_cases i
  · rcases hl.eq_or_lt with he | he
    · exact Or.inr (Or.inl ⟨he.symm,h.v0⟩)
    · exact Or.inl ⟨he,hu⟩
  · exact Or.inl h.a1
  · exact Or.inl h.a2
  · exact Or.inl h3
  · exact Or.inl h.a4
  · exact Or.inl h.a5
  · exact Or.inl h.a6

opaque wait_closed {a : Parameters} {x : State 7} (h : Signs x)
    (hl : 0<x.2.1 0) (h3 : 0≤x.2.1 3) : General.Admissible a x waitModes := by
  intro i
  fin_cases i
  · exact hl.le
  · exact h.a1.le
  · exact h.a2.le
  · exact h3
  · exact h.a4.le
  · exact h.a5.le
  · exact h.a6.le

opaque wait_right {a : Parameters} {x : State 7} (h : Signs x)
    (hl : 0<x.2.1 0) (h3 : 0<x.2.1 3) : General.RightAdmissible a x waitModes := by
  intro i
  fin_cases i
  · exact Or.inl hl
  · exact Or.inl h.a1
  · exact Or.inl h.a2
  · exact Or.inl h3
  · exact Or.inl h.a4
  · exact Or.inl h.a5
  · exact Or.inl h.a6

opaque push_reset {a : Parameters} {x : State 7} (h : Signs x)
    (he : x.2.1 0=a.escapementAngle) :
    ∀ i, General.Reset a (x.2.1 i) (x.2.2 i) (pushModes i) (waitModes i) := by
  intro i
  fin_cases i <;> first | exact Or.inl rfl | exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl,he,h.v0⟩))

opaque wait_reset {a : Parameters} {x : State 7} (h : Signs x)
    (he : x.2.1 3=0) :
    ∀ i, General.Reset a (x.2.1 i) (x.2.2 i) (waitModes i) (endModes i) := by
  intro i
  fin_cases i <;> first | exact Or.inl rfl |
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,he,h.v3⟩))))

/-- The signs on the two fixed-mode flights and three exact guard
equalities already imply all legalities and a strict positive excursion.
Initial angles on the positive side of zero are also allowed for nearby
points whose first motion starts in the middle of a push. -/
opaque legal_pair {a : Parameters} {y z : ℝ → State 7} {t u : ℝ}
    (H : Arc a pushModes y t) (G : Arc a waitModes z u)
    (hx : 0≤(y 0).2.1 0) (h₁ : (y t).2.1 0=a.escapementAngle)
    (hj : y t=z 0) (h₂ : (z u).2.1 3=0) :
    Legal a pushModes waitModes y t ∧ Legal a waitModes endModes z u ∧
    a.escapementAngle < (z u).2.1 0 := by
  have h0t : 0∈Icc (0:ℝ) t := ⟨le_rfl,H.positive.le⟩
  have htt : t∈Icc (0:ℝ) t := ⟨H.positive.le,le_rfl⟩
  have h0u : 0∈Icc (0:ℝ) u := ⟨le_rfl,G.positive.le⟩
  have huu : u∈Icc (0:ℝ) u := ⟨G.positive.le,le_rfl⟩
  have ht0 : 0<(y t).2.1 0 := hx.trans_lt (H.strict0 h0t htt H.positive)
  have ht3 : 0<(y t).2.1 3 := by
    rw [hj]
    exact h₂.symm.trans_lt (G.strict3 h0u huu G.positive)
  have hy0 (s : ℝ) (hs : s∈Icc (0:ℝ) t) : 0≤(y s).2.1 0 :=
    hx.trans (H.strict0.monotoneOn h0t hs hs.1)
  have hy3 (s : ℝ) (hs : s∈Icc (0:ℝ) t) : 0<(y s).2.1 3 :=
    ht3.trans_le (H.strict3.antitoneOn hs htt hs.2)
  have hz0 (s : ℝ) (hs : s∈Icc (0:ℝ) u) : 0<(z s).2.1 0 := by
    rw [hj] at ht0
    exact ht0.trans_le (G.strict0.monotoneOn h0u hs hs.1)
  refine ⟨⟨H.positive,H.ode,?_,?_,push_reset (H.signs t htt) h₁,H.bounded⟩,
    ⟨G.positive,G.ode,?_,?_,wait_reset (G.signs u huu) h₂,G.bounded⟩,?_⟩
  · intro s hs
    exact push_closed (H.signs s hs) (hy0 s hs)
      ((H.strict0.monotoneOn hs htt hs.2).trans_eq h₁) (hy3 s hs)
  · intro s hs
    have h : s∈Icc (0:ℝ) t := ⟨hs.1,hs.2.le⟩
    exact push_right (H.signs s h) (hy0 s h) ((H.strict0 h htt hs.2).trans_eq h₁) (hy3 s h)
  · intro s hs
    exact wait_closed (G.signs s hs) (hz0 s hs)
      (h₂.symm.trans_le (G.strict3.antitoneOn hs huu hs.2))
  · intro s hs
    have h : s∈Icc (0:ℝ) u := ⟨hs.1,hs.2.le⟩
    exact wait_right (G.signs s h) (hz0 s h) (h₂.symm.trans_lt (G.strict3 h huu hs.2))
  · rw [← h₁,hj]
    exact G.strict0 h0u huu G.positive

end
end Metronome.Certified.HalfStep
end

/- RightGerm -/
section
namespace Metronome.Certified.Hybrid
open Set Filter
open scoped Topology ContDiff
noncomputable section

variable {n : ℕ} {a : Parameters} {p : Path n}

opaque physical_field_C1 (ha : a.Physical) (q : Modes n) :
    ContDiff ℝ 1 (fun y => General.field a y q) := by
  have hm := ha.1
  have hM := ha.2.1
  have hl := ha.2.2.1
  have hd (y : State n) : General.denominator a y ≠ 0 := by
    unfold General.denominator
    exact ne_of_gt (add_pos_of_pos_of_nonneg hM (mul_nonneg hm.le
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _))))
  have hℓ : a.mass * a.pendulumLength^2≠0 := by positivity
  unfold General.field General.baseAcceleration General.residual
  unfold General.denominator at hd ⊢
  fun_prop (disch := first | exact hd | exact fun _ => hℓ | exact hℓ | exact hl.ne')

opaque locate_right (h : General.IsSolution a p) {t : ℝ} (ht : 0≤t) :
    ∃ k, t∈Ico (p.knots k) (p.knots (k+1)) := by
  have he := h.2.2.1 t
  have hp := Nat.find_spec he
  have hm (k : ℕ) (hk : k<Nat.find he) : ¬ t < p.knots k := Nat.find_min he hk
  cases hx : Nat.find he with
  | zero => rw [hx,h.1] at hp; exact (ht.not_gt hp).elim
  | succ k =>
    rw [hx] at hp hm
    exact ⟨k,not_lt.mp (hm k (Nat.lt_succ_self k)),hp⟩

/-- In each solution, the right-hand mode determines a nonempty
interval of continuous dynamics, also at a partition knot. -/
opaque right_segment (h : General.IsSolution a p) {t : ℝ} (ht : 0≤t) :
    ∃ u, t<u ∧ (∀ x∈Ico t u, p.controller x=p.controller t) ∧
      (∀ x∈Icc t u, General.Admissible a (p.mechanical x) (p.controller t)) ∧
      (∀ x∈Ioo t u, HasDerivAt p.mechanical
        (General.field a (p.mechanical x) (p.controller t)) x) := by
  obtain ⟨k,hk⟩ := locate_right h ht
  obtain ⟨_,_,_,_,m,A,D,_⟩ := h
  refine ⟨p.knots (k+1),hk.2,?_,?_,?_⟩
  · intro x hx
    exact (m k x ⟨hk.1.trans hx.1,hx.2⟩).trans (m k t hk).symm
  · intro x hx
    rw [m k t hk]
    exact A k x ⟨hk.1.trans hx.1,hx.2⟩
  · intro x hx
    rw [m k t hk]
    exact D k x ⟨hk.1.trans_lt hx.1,hx.2⟩

opaque right_derivative (ha : a.Physical) (h : General.IsSolution a p)
    {t : ℝ} (ht : 0≤t) :
    HasDerivWithinAt p.mechanical (General.field a (p.mechanical t) (p.controller t))
      (Ici t) t := by
  obtain ⟨u,hu,_,_,D⟩ := right_segment h ht
  have hi : Ioo t u ⊆ Ici 0 := fun _ hx => ht.trans hx.1.le
  have hc : ContinuousWithinAt p.mechanical (Ioo t u) t :=
    (h.2.2.2.1 t ht).mono hi
  have hU := Ioo_mem_nhdsGT hu
  have he : (fun x => deriv p.mechanical x) =ᶠ[𝓝[>] t]
      (fun x => General.field a (p.mechanical x) (p.controller t)) :=
    Filter.Eventually.mono hU (fun x hx => (D x hx).deriv)
  have hP : Tendsto p.mechanical (𝓝[>] t) (𝓝 (p.mechanical t)) :=
    (h.2.2.2.1 t ht).mono (fun _ hx => ht.trans hx.le)
  exact hasDerivWithinAt_Ici_of_tendsto_deriv
    (fun x hx => (D x hx).differentiableAt.differentiableWithinAt) hc hU
    (((physical_field_C1 ha (p.controller t)).continuous.tendsto _).comp hP |>.congr' he.symm)

/-- The possible incoming controller is obtained from a whole interval
immediately preceding t. Extra partition points require no special treatment. -/
opaque left_reset (h : General.IsSolution a p) {t : ℝ} (ht : 0<t) :
    ∃ q : Modes n, (∀ᶠ x in 𝓝[<] t, p.controller x=q) ∧
      ∀ i, General.Reset a ((p.mechanical t).2.1 i) ((p.mechanical t).2.2 i)
        (q i) (p.controller t i) := by
  obtain ⟨k,hk⟩ := locate_right h ht.le
  obtain ⟨h0,hK,_,_,m,_,_,R⟩ := h
  rcases hk.1.eq_or_lt with he | hl
  · cases k with
    | zero => rw [h0] at he; exact (ht.ne he).elim
    | succ j =>
      have hr : p.knots j<t := he ▸ hK (Nat.lt_succ_self j)
      refine ⟨p.controller (p.knots j),?_,?_⟩
      · filter_upwards [Ioo_mem_nhdsLT hr] with x hx
        exact m j x ⟨hx.1.le,hx.2.trans_eq he.symm⟩
      · rw [← he]
        exact R j
  · refine ⟨p.controller t,?_,fun i => Or.inl rfl⟩
    filter_upwards [Ioo_mem_nhdsLT hl] with x hx
    exact (m k x ⟨hx.1.le,hx.2.trans hk.2⟩).trans (m k t hk).symm

end
end Metronome.Certified.Hybrid
end

/- HybridChain -/
section
namespace Metronome.Certified.Hybrid
open Set Filter HalfStep
open scoped Topology ContDiff
noncomputable section

/-- A forward assembly of flights; the first duration may be arbitrarily
short across initial data, but each chain has its own non-Zeno bound. -/
structure Chain (a : Parameters) where
  len : ℕ → ℝ
  mode : ℕ → Modes 7
  arc : ℕ → ℝ → State 7
  law : ∀ k, Legal a (mode k) (mode (k+1)) (arc k) (len k)
  join : ∀ k, arc k (len k) = arc (k+1) 0
  lower : ∃ m : ℝ, 0<m ∧ ∀ k, m ≤ len k

namespace Chain
variable {a : Parameters} (C : Chain a)

def time : ℕ → ℝ
  | 0 => 0
  | k+1 => time k + C.len k

opaque time_zero : C.time 0=0 := rfl

opaque time_succ (k : ℕ) : C.time (k+1)=C.time k+C.len k := rfl

opaque progress : StrictMono C.time := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [C.time_succ]
  exact lt_add_of_pos_right _ (C.law k).positive

opaque advance (t : ℝ) : ∃ k : ℕ, t<C.time k := by
  obtain ⟨m,hm,h⟩ := C.lower
  have lo (k : ℕ) : (k:ℝ)*m≤C.time k := by
    induction k with
    | zero => simp [time_zero]
    | succ k ih =>
      rw [time_succ,Nat.cast_succ,add_mul,one_mul]
      exact add_le_add ih (h k)
  obtain ⟨k,hk⟩ := exists_nat_gt (t/m)
  exact ⟨k,((div_lt_iff₀ hm).mp hk).trans_le (lo k)⟩

def idx (t : ℝ) := Nat.find (C.advance t) - 1

opaque interval {t : ℝ} (ht : 0≤t) :
    t∈Ico (C.time (C.idx t)) (C.time (C.idx t+1)) := by
  have hp := Nat.find_spec (C.advance t)
  have hm (k : ℕ) (hk : k<Nat.find (C.advance t)) : ¬ t < C.time k :=
    Nat.find_min (C.advance t) hk
  unfold idx
  cases hx : Nat.find (C.advance t) with
  | zero => rw [hx,C.time_zero] at hp; exact (ht.not_gt hp).elim
  | succ k =>
    rw [hx] at hp hm
    exact ⟨not_lt.mp (hm k (Nat.lt_succ_self k)),hp⟩

opaque idx_of {k : ℕ} {t : ℝ} (ht : t∈Ico (C.time k) (C.time (k+1))) :
    C.idx t=k := by
  have ht0 : 0≤t := by rw [← C.time_zero]; exact (C.progress.monotone (Nat.zero_le k)).trans ht.1
  have h := C.interval ht0
  apply le_antisymm
  · exact Nat.le_of_lt_succ (C.progress.lt_iff_lt.mp (h.1.trans_lt ht.2))
  · exact Nat.le_of_lt_succ (C.progress.lt_iff_lt.mp (ht.1.trans_lt h.2))

def path : Path 7 where
  mechanical := fun t => C.arc (C.idx t) (t - C.time (C.idx t))
  controller := fun t => C.mode (C.idx t)
  knots := C.time

opaque ctrl_on {k : ℕ} {t : ℝ} (ht : t∈Ico (C.time k) (C.time (k+1))) :
    C.path.controller t=C.mode k := congrArg C.mode (C.idx_of ht)

opaque ctrl_at (k : ℕ) : C.path.controller (C.time k)=C.mode k :=
  C.ctrl_on ⟨le_rfl,C.progress (Nat.lt_succ_self k)⟩

opaque mech_on {k : ℕ} {t : ℝ} (ht : t∈Ico (C.time k) (C.time (k+1))) :
    C.path.mechanical t=C.arc k (t-C.time k) := by
  change C.arc (C.idx t) (t-C.time (C.idx t))=_
  rw [C.idx_of ht]

opaque mech_at (k : ℕ) : C.path.mechanical (C.time k)=C.arc k 0 := by
  rw [C.mech_on (k:=k) ⟨le_rfl,C.progress (Nat.lt_succ_self k)⟩,sub_self]

opaque mech_closed {k : ℕ} {t : ℝ} (ht : t∈Icc (C.time k) (C.time (k+1))) :
    C.path.mechanical t=C.arc k (t-C.time k) := by
  rcases ht.2.eq_or_lt with he | hl
  · rw [he,C.mech_at,← C.join,show C.time (k+1)-C.time k=C.len k by
      rw [C.time_succ,add_sub_cancel_left]]
  · exact C.mech_on ⟨ht.1,hl⟩

opaque offset_mem {k : ℕ} {t : ℝ} (ht : t∈Icc (C.time k) (C.time (k+1))) :
    t-C.time k∈Icc (0:ℝ) (C.len k) := by
  refine ⟨sub_nonneg.mpr ht.1,?_⟩
  rw [sub_le_iff_le_add',← C.time_succ]
  exact ht.2

opaque shifted_deriv {k : ℕ} {t : ℝ} (ht : t∈Icc (C.time k) (C.time (k+1))) :
    HasDerivAt (fun s => C.arc k (s-C.time k))
      (General.field a (C.path.mechanical t) (C.mode k)) t := by
  have h := ((C.law k).ode _ (C.offset_mem ht)).scomp t ((hasDerivAt_id t).sub_const (C.time k))
  rw [C.mech_closed ht]
  simpa only [one_smul,id_eq,Function.comp_def] using h

opaque continuous : ContinuousOn C.path.mechanical (Ici 0) := by
  intro t ht
  obtain ⟨k,hk⟩ : ∃ k, t∈Ico (C.time k) (C.time (k+1)) := ⟨_,C.interval ht⟩
  have hr : ContinuousWithinAt C.path.mechanical (Ici t) t := by
    have hi : t∈Icc (C.time k) (C.time (k+1)) := ⟨hk.1,hk.2.le⟩
    apply (C.shifted_deriv hi).continuousAt.continuousWithinAt.congr_of_eventuallyEq _ (C.mech_on hk)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hk.2)] with s hs hl
    exact C.mech_on ⟨hk.1.trans hs,hl⟩
  rcases (show 0≤t from ht).eq_or_lt with e|hp
  · rwa [← e] at hr ⊢
  obtain ⟨j,hj⟩ : ∃ j, t∈Ioc (C.time j) (C.time (j+1)) := by
    rcases hk.1.eq_or_lt with he|hl
    · cases k with
      | zero => rw [C.time_zero] at he; exact (hp.ne he).elim
      | succ j => exact ⟨j,(C.progress (Nat.lt_succ_self j)).trans_eq he,he.symm.le⟩
    · exact ⟨k,hl,hk.2.le⟩
  have hl : ContinuousWithinAt C.path.mechanical (Iic t) t := by
    have hi : t∈Icc (C.time j) (C.time (j+1)) := ⟨hj.1.le,hj.2⟩
    apply (C.shifted_deriv hi).continuousAt.continuousWithinAt.congr_of_eventuallyEq _ (C.mech_closed hi)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hj.1)] with s hs hg
    exact C.mech_closed ⟨(show C.time j<s from hg).le,(show s≤t from hs).trans hj.2⟩
  exact (continuousAt_iff_continuous_left_right.mpr ⟨hl,hr⟩).continuousWithinAt

opaque solution : General.IsSolution a C.path := by
  refine ⟨C.time_zero,C.progress,C.advance,C.continuous,?_,?_,?_,?_⟩
  · intro k t ht
    exact (C.ctrl_on ht).trans (C.ctrl_at k).symm
  · intro k t ht
    change General.Admissible a _ (C.path.controller (C.time k))
    rw [C.ctrl_at,C.mech_closed (k:=k) ht]
    exact (C.law k).closed _ (C.offset_mem ht)
  · intro k t ht
    change HasDerivAt C.path.mechanical (General.field a _ (C.path.controller (C.time k))) t
    rw [C.ctrl_at]
    refine (C.shifted_deriv (k:=k) ⟨ht.1.le,ht.2.le⟩).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact C.mech_on (k:=k) ⟨hs.1.le,hs.2⟩
  · intro k i
    change General.Reset a ((C.path.mechanical (C.time (k+1))).2.1 i)
      ((C.path.mechanical (C.time (k+1))).2.2 i) (C.path.controller (C.time k) i)
        (C.path.controller (C.time (k+1)) i)
    rw [C.ctrl_at,C.ctrl_at,C.mech_at,← C.join]
    exact (C.law k).reset i

opaque regular : General.Regular a C.path := by
  intro t ht
  have hu := C.interval ht
  rw [C.ctrl_on hu,C.mech_on hu]
  apply (C.law _).right
  refine ⟨sub_nonneg.mpr hu.1,?_⟩
  rw [sub_lt_iff_lt_add',← C.time_succ]
  exact hu.2

end Chain
end
end Metronome.Certified.Hybrid
end

/- HybridStream -/
section
namespace Metronome.Certified.Hybrid
open Set HalfStep
noncomputable section

opaque rotateLegal {a : Parameters} {q r : Modes 7} {y : ℝ → State 7} {t : ℝ}
    (H : Legal a q r y t) (j : ℕ) :
    Legal a ((shiftModes 4)^[j] q) ((shiftModes 4)^[j] r)
      (fun s => (signedShift 4)^[j] (y s)) t := by
  induction j with
  | zero => exact H
  | succ j ih =>
    simp only [Function.iterate_succ_apply']
    refine ⟨ih.positive,?_,fun u hu => signedShift_admissible 4 (ih.closed u hu),
      fun u hu => signedShift_rightAdmissible 4 (ih.right u hu),
      signedShift_reset 4 ih.reset,?_⟩
    · intro u hu
      rw [signedShift_field]
      exact (signedShift 4).hasFDerivAt.comp_hasDerivAt u (ih.ode u hu)
    · intro u hu i
      simp only [signedShift_apply,abs_neg]
      exact ih.bounded u hu (i+4)

opaque shift_push : shiftModes 4 pushModes = endModes := by
  funext i
  fin_cases i <;> rfl

opaque two_cases (k : ℕ) : ∃ j, k=2*j ∨ k=2*j+1 := by exact ⟨k/2,by omega⟩

/-- Two alternating flights in the co-rotating frame. The physical
placements of successive pairs differ by a signed permutation. -/
structure Stream (a : Parameters) where
  t : ℕ → ℝ
  u : ℕ → ℝ
  y : ℕ → ℝ → State 7
  z : ℕ → ℝ → State 7
  push : ∀ j, Legal a pushModes waitModes (y j) (t j)
  wait : ∀ j, Legal a waitModes endModes (z j) (u j)
  meet : ∀ j, y j (t j) = z j 0
  step : ∀ j, z j (u j) = signedShift 4 (y (j+1) 0)
  lower : ∃ m : ℝ, 0<m ∧ ∀ j, m≤t j ∧ m≤u j

namespace Stream
variable {a : Parameters} (S : Stream a)

def len (k : ℕ) := if k%2=0 then S.t (k/2) else S.u (k/2)
def arc (k : ℕ) (s : ℝ) :=
  (signedShift 4)^[k/2] (if k%2=0 then S.y (k/2) s else S.z (k/2) s)
def mode (k : ℕ) :=
  (shiftModes 4)^[k/2] (if k%2=0 then pushModes else waitModes)

opaque len_push (j : ℕ) : S.len (2*j) = S.t j := by simp [len]
opaque len_wait (j : ℕ) : S.len (2*j+1) = S.u j := by
  simp [len,show (2*j+1)/2=j by omega,show (2*j+1)%2=1 by omega]
opaque arc_push (j : ℕ) :
    S.arc (2*j) = fun s => (signedShift 4)^[j] (S.y j s) := by
  funext s
  simp [arc]
opaque arc_wait (j : ℕ) :
    S.arc (2*j+1) = fun s => (signedShift 4)^[j] (S.z j s) := by
  funext s
  simp [arc,show (2*j+1)/2=j by omega,show (2*j+1)%2=1 by omega]
opaque mode_push (j : ℕ) : mode (2*j)=(shiftModes 4)^[j] pushModes := by
  simp [mode]
opaque mode_wait (j : ℕ) : mode (2*j+1)=(shiftModes 4)^[j] waitModes := by
  simp [mode,show (2*j+1)/2=j by omega,show (2*j+1)%2=1 by omega]

def chain : Chain a where
  len := S.len
  arc := S.arc
  mode := mode
  law k := by
    obtain ⟨j,rfl|rfl⟩ := two_cases k
    · rw [mode_push,mode_wait,S.arc_push,S.len_push]
      exact rotateLegal (S.push j) j
    · rw [show 2*j+1+1=2*(j+1) by omega,mode_wait,mode_push,S.arc_wait,S.len_wait,
        Function.iterate_succ_apply,shift_push]
      exact rotateLegal (S.wait j) j
  join k := by
    obtain ⟨j,rfl|rfl⟩ := two_cases k
    · simp only [S.arc_push,S.arc_wait,S.len_push,S.meet]
    · simp only [show 2*j+1+1=2*(j+1) by omega,S.arc_wait,S.arc_push,S.len_wait,S.step,
        Function.iterate_succ_apply]
  lower := by
    obtain ⟨m,hm,h⟩ := S.lower
    refine ⟨m,hm,fun k => ?_⟩
    obtain ⟨j,rfl|rfl⟩ := two_cases k
    · rw [S.len_push]; exact (h j).1
    · rw [S.len_wait]; exact (h j).2

opaque initial : S.chain.path.mechanical 0=S.y 0 0 ∧
    S.chain.path.controller 0=pushModes := by
  rw [← S.chain.time_zero,S.chain.mech_at,S.chain.ctrl_at]
  exact ⟨rfl,rfl⟩

end Stream

end
end Metronome.Certified.Hybrid
end

/- ChainPrefix -/
section
namespace Metronome.Certified.Hybrid
open Set HalfStep
noncomputable section
namespace Chain
variable {a : Parameters} (C : Chain a)

def rotate (j : ℕ) : Chain a where
  len := C.len
  mode := fun k => (shiftModes 4)^[j] (C.mode k)
  arc := fun k s => (signedShift 4)^[j] (C.arc k s)
  law := fun k => rotateLegal (C.law k) j
  join := fun k => congrArg _ (C.join k)
  lower := C.lower

opaque rotate_time (j k : ℕ) : (C.rotate j).time k=C.time k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [time_succ,time_succ,ih]; rfl

opaque rotate_mech (j : ℕ) {t : ℝ} (ht : 0≤t) :
    (C.rotate j).path.mechanical t=(signedShift 4)^[j] (C.path.mechanical t) := by
  have hi := C.interval ht
  have h : t∈Ico ((C.rotate j).time (C.idx t)) ((C.rotate j).time (C.idx t+1)) := by
    rwa [C.rotate_time,C.rotate_time]
  rw [(C.rotate j).mech_on h,C.mech_on hi,C.rotate_time]
  rfl

opaque start : C.path.mechanical 0=C.arc 0 0 ∧ C.path.controller 0=C.mode 0 :=
  ⟨C.mech_at 0,C.ctrl_at 0⟩

variable {q : Modes 7} {y : ℝ → State 7} {u : ℝ}
    (h : Legal a q (C.mode 0) y u) (e : y u=C.arc 0 0)

def pre (h : Legal a q (C.mode 0) y u) (e : y u=C.arc 0 0) : Chain a where
  len := fun n => Nat.casesOn n u C.len
  mode := fun n => Nat.casesOn n q C.mode
  arc := fun n => Nat.casesOn n y C.arc
  law k := by cases k with
              | zero => exact h
              | succ k => exact C.law k
  join k := by cases k with
               | zero => exact e
               | succ k => exact C.join k
  lower := by
    obtain ⟨m,hm,hb⟩ := C.lower
    refine ⟨_,lt_min h.positive hm,fun k => ?_⟩
    cases k with
    | zero => exact min_le_left _ _
    | succ k => exact (min_le_right _ _).trans (hb k)

opaque pre_time (k : ℕ) : (C.pre h e).time (k+1)=C.time k+u := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [time_succ,ih,C.time_succ]
    change _ + C.len k = _
    rw [add_right_comm]

opaque pre_mech_first {t : ℝ} (ht : t∈Icc (0:ℝ) u) :
    (C.pre h e).path.mechanical t=y t := by
  have hh : t∈Icc ((C.pre h e).time 0) ((C.pre h e).time (0+1)) := by
    rwa [C.pre_time,time_zero,time_zero,zero_add]
  rw [(C.pre h e).mech_closed hh,time_zero,sub_zero]
  rfl

opaque pre_mech_rest {t : ℝ} (ht : u≤t) :
    (C.pre h e).path.mechanical t=C.path.mechanical (t-u) := by
  obtain ⟨k,hk⟩ : ∃ k, t-u∈Ico (C.time k) (C.time (k+1)) := ⟨_,C.interval (sub_nonneg.mpr ht)⟩
  have hi : t∈Ico ((C.pre h e).time (k+1)) ((C.pre h e).time (k+1+1)) := by
    rw [C.pre_time,C.pre_time]
    exact ⟨le_sub_iff_add_le.mp hk.1,sub_lt_iff_lt_add.mp hk.2⟩
  rw [(C.pre h e).mech_on hi,C.mech_on hk,C.pre_time,add_comm (C.time k),← sub_sub]
  rfl

end Chain
end
end Metronome.Certified.Hybrid
end

/- HybridCycle -/
section
namespace Metronome.Certified.Hybrid
open Set HalfStep
noncomputable section

/-- One reference pair closes after the label permutation and sign flip. -/
structure Cycle (a : Parameters) where
  t : ℝ
  u : ℝ
  y : ℝ → State 7
  z : ℝ → State 7
  push : Legal a pushModes waitModes y t
  wait : Legal a waitModes endModes z u
  meet : y t=z 0
  step : z u=signedShift 4 (y 0)
  over : a.escapementAngle < (z u).2.1 0

namespace Cycle
variable {a : Parameters} (R : Cycle a)

def stream : Stream a where
  t := fun _ => R.t
  u := fun _ => R.u
  y := fun _ => R.y
  z := fun _ => R.z
  push := fun _ => R.push
  wait := fun _ => R.wait
  meet := fun _ => R.meet
  step := fun _ => R.step
  lower := ⟨_,lt_min R.push.positive R.wait.positive,
    fun _ => ⟨min_le_left _ _,min_le_right _ _⟩⟩

abbrev chain := R.stream.chain
abbrev orbit := R.chain.path
def period := R.chain.time 28

opaque time_pair (j : ℕ) : R.chain.time (2*j)=(j:ℝ)*(R.t+R.u) := by
  induction j with
  | zero => simp [Chain.time_zero]
  | succ j ih =>
    rw [show 2*(j+1)=2*j+1+1 by omega,Chain.time_succ,Chain.time_succ,ih]
    change _ + R.stream.len (2*j) + R.stream.len (2*j+1) = _
    rw [Stream.len_push,Stream.len_wait,Nat.cast_succ]
    change _ + R.t + R.u = _
    ring

opaque time_period (k : ℕ) :
    R.chain.time (k+28)=R.chain.time k+R.period := by
  obtain ⟨j,rfl|rfl⟩ := two_cases k
  · unfold period
    rw [show 2*j+28=2*(j+14) by omega,R.time_pair,R.time_pair j,R.time_pair 14]
    push_cast
    ring
  · rw [show 2*j+1+28=2*(j+14)+1 by omega,Chain.time_succ,Chain.time_succ]
    unfold period
    rw [R.time_pair,R.time_pair j,R.time_pair 14]
    change _ + R.stream.len (2*(j+14)) = _ + R.stream.len (2*j) + _
    rw [Stream.len_push,Stream.len_push]
    change _ + R.t = _ + R.t + _
    push_cast
    ring

opaque half_period : R.period/2=R.chain.time 14 := by
  unfold period
  rw [R.time_pair 14,R.time_pair 7]
  norm_num
  ring

opaque arc_period (k : ℕ) : R.chain.arc (k+28)=R.chain.arc k := by
  change R.stream.arc (k+28)=R.stream.arc k
  obtain ⟨j,rfl|rfl⟩ := two_cases k
  · rw [show 2*j+28=2*(j+14) by omega,Stream.arc_push,Stream.arc_push]
    funext s
    simp only [Function.iterate_add_apply,signedShift_fourteen]
    rfl
  · rw [show 2*j+1+28=2*(j+14)+1 by omega,Stream.arc_wait,Stream.arc_wait]
    funext s
    simp only [Function.iterate_add_apply,signedShift_fourteen]
    rfl

opaque mode_period (k : ℕ) : Stream.mode (k+28)=Stream.mode k := by
  obtain ⟨j,rfl|rfl⟩ := two_cases k
  · rw [show 2*j+28=2*(j+14) by omega,Stream.mode_push,Stream.mode_push,
      Function.iterate_add_apply,shiftModes_fourteen]
  · rw [show 2*j+1+28=2*(j+14)+1 by omega,Stream.mode_wait,Stream.mode_wait,
      Function.iterate_add_apply,shiftModes_fourteen]

opaque periodic : Periodic R.orbit R.period := by
  refine ⟨R.chain.progress (show 0<28 by decide),fun s hs => ?_⟩
  obtain ⟨k,hk⟩ : ∃ k, s∈Ico (R.chain.time k) (R.chain.time (k+1)) := ⟨_,R.chain.interval hs⟩
  have hl : s+R.period∈Ico (R.chain.time (k+28)) (R.chain.time (k+28+1)) := by
    rw [show k+28+1=k+1+28 by omega,R.time_period,R.time_period]
    exact ⟨add_le_add_left hk.1 _,add_lt_add_left hk.2 _⟩
  unfold orbit
  rw [R.chain.mech_on hl,R.chain.mech_on hk,R.chain.ctrl_on hl,R.chain.ctrl_on hk,
    R.arc_period,R.time_period,add_sub_add_right_eq_sub]
  exact ⟨rfl,mode_period k⟩

opaque mode0 (k : ℕ) (hk : k<28) (h : Stream.mode k=pushModes) : k=0 := by
  have h0 : Stream.mode k 0=.pushPositive := congrFun h 0
  have hc : ∀ j : Fin 28, Stream.mode j.val 0=.pushPositive → j.val=0 := by decide
  exact hc ⟨k,hk⟩ h0

opaque primitive : General.Primitive R.orbit R.period := by
  intro d hd hu h
  have hi := R.chain.interval hd.le
  have hl : R.chain.idx d<28 := R.chain.progress.lt_iff_lt.mp (hi.1.trans_lt hu)
  have he : Stream.mode (R.chain.idx d)=pushModes := by
    have hh := (h.2 0 le_rfl).2
    rw [zero_add] at hh
    exact (R.chain.ctrl_on hi).symm.trans (hh.trans R.stream.initial.2)
  rw [mode0 _ hl he] at hi
  have hb : R.chain.time 1-d∈Ico (R.chain.time 0) (R.chain.time (0+1)) :=
    ⟨sub_nonneg.mpr hi.2.le,sub_lt_self _ hd⟩
  have hs := (h.2 _ (sub_nonneg.mpr hi.2.le)).2
  rw [sub_add_cancel] at hs
  unfold orbit at hs
  rw [R.chain.ctrl_at,R.chain.ctrl_on hb] at hs
  exact (show (Stream.mode 1) 0≠(Stream.mode 0) 0 by decide) (congrFun hs 0)

opaque no_pair : ¬ General.PairedAntiphase R.orbit R.period := by
  rintro ⟨f,hf,_,h⟩
  have h0 := ((h (f 0)).2 0 le_rfl).2.2
  rw [zero_add,R.half_period,hf 0,R.stream.initial.2] at h0
  unfold orbit at h0
  rw [R.chain.ctrl_at] at h0
  exact (show ∀ i : Fin 7, Stream.mode 14 i ≠ .pushPositive by decide) (f 0) h0

end Cycle
end
end Metronome.Certified.Hybrid
end

/- HybridTracking -/
section
namespace Metronome.Certified.Hybrid
open Set HalfStep
noncomputable section

opaque shiftPairNorm (k : Fin 7) (v : Fin 7 → ℝ) :
    ‖fun i => -v (i+k)‖≤‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  simpa only [norm_neg] using (norm_neg (v (i+k))).le.trans (norm_le_pi_norm v (i+k))

opaque shiftNorm (k : Fin 7) (x : State 7) : ‖signedShift k x‖ ≤ ‖x‖ := by
  rw [signedShift_apply,Prod.norm_def,Prod.norm_def x,norm_neg]
  exact max_le_max le_rfl (by rw [Prod.norm_def,Prod.norm_def x.2]
                              exact max_le_max (shiftPairNorm k _) (shiftPairNorm k _))

opaque shiftDistance (k : Fin 7) (x y : State 7) :
    ‖signedShift k x-signedShift k y‖ ≤ ‖x-y‖ := by rw [← map_sub]; exact shiftNorm k _

opaque rotateDistance (j : ℕ) (x y : State 7) :
    ‖(signedShift 4)^[j] x-(signedShift 4)^[j] y‖ ≤ ‖x-y‖ := by
  induction j with
  | zero => exact le_rfl
  | succ k h =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact (shiftDistance 4 _ _).trans h

opaque rotateMod (j : ℕ) (x : State 7) :
    (signedShift 4)^[j%14] x = (signedShift 4)^[j] x := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j<14
    · rw [Nat.mod_eq_of_lt hj]
    · obtain ⟨k,rfl⟩ : ∃ k, j=k+14 := ⟨j-14,by omega⟩
      rw [Nat.add_mod_right,Function.iterate_add_apply,signedShift_fourteen,ih k (by omega)]

opaque normalized {r t : ℝ} (ht : 0<t) (hr : r∈Icc (0:ℝ) t) :
    ∃ e : Frame, r=e*t :=
  ⟨⟨r/t,div_nonneg hr.1 ht.le,(div_le_one ht).mpr hr.2⟩,(div_mul_cancel₀ r ht.ne').symm⟩

opaque scaledFrame (e : Frame) {t : ℝ} (ht : 0<t) : (e:ℝ)*t ∈ Icc (0:ℝ) t :=
  ⟨mul_nonneg e.property.1 ht.le,mul_le_of_le_one_left ht.le e.property.2⟩

namespace Chain
variable {a : Parameters} (C : Chain a)

opaque visit {j : ℕ} {s : ℝ} (hj : j<28) (hs : s∈Icc (0:ℝ) (C.len j)) :
    ∃ r ∈ Icc (0:ℝ) (C.time 28), C.path.mechanical r=C.arc j s := by
  have hi : C.time j+s∈Icc (C.time j) (C.time (j+1)) :=
    ⟨le_add_of_nonneg_right hs.1,by rw [C.time_succ]; exact add_le_add_right hs.2 _⟩
  refine ⟨_,⟨(C.progress.monotone (Nat.zero_le _)).trans hi.1,
    hi.2.trans (C.progress.monotone hj)⟩,?_⟩
  rw [C.mech_closed hi,add_sub_cancel_left]

end Chain

namespace Cycle
variable {a : Parameters} (R : Cycle a)

def Near (x : State 7) (δ : ℝ) : Prop :=
  ∃ r ∈ Icc (0:ℝ) R.period, ‖x-R.orbit.mechanical r‖≤δ

opaque visit_push (j : ℕ) (e : Frame) :
    ∃ r ∈ Icc (0:ℝ) R.period,
      R.orbit.mechanical r=(signedShift 4)^[j] (R.y (e*R.t)) := by
  have h := R.chain.visit (j:=2*(j%14)) (s:=e*R.t) (by omega) (by
    change _ ∈ Icc _ (R.stream.len _)
    rw [Stream.len_push]; exact scaledFrame e R.push.positive)
  obtain ⟨r,hr,he⟩ := h
  refine ⟨r,hr,he.trans ?_⟩
  change R.stream.arc _ _=_
  rw [Stream.arc_push]
  exact rotateMod j _

opaque visit_wait (j : ℕ) (e : Frame) :
    ∃ r ∈ Icc (0:ℝ) R.period,
      R.orbit.mechanical r=(signedShift 4)^[j] (R.z (e*R.u)) := by
  have h := R.chain.visit (j:=2*(j%14)+1) (s:=e*R.u) (by omega) (by
    change _ ∈ Icc _ (R.stream.len _)
    rw [Stream.len_wait]; exact scaledFrame e R.wait.positive)
  obtain ⟨r,hr,he⟩ := h
  refine ⟨r,hr,he.trans ?_⟩
  change R.stream.arc _ _=_
  rw [Stream.arc_wait]
  exact rotateMod j _

opaque near_push {x : State 7} {δ : ℝ} (j : ℕ) (e : Frame)
    (h : ‖x-R.y (e*R.t)‖≤δ) : R.Near ((signedShift 4)^[j] x) δ := by
  obtain ⟨r,hr,he⟩ := R.visit_push j e
  exact ⟨r,hr,by rw [he]; exact (rotateDistance j _ _).trans h⟩

opaque near_wait {x : State 7} {δ : ℝ} (j : ℕ) (e : Frame)
    (h : ‖x-R.z (e*R.u)‖≤δ) : R.Near ((signedShift 4)^[j] x) δ := by
  obtain ⟨r,hr,he⟩ := R.visit_wait j e
  exact ⟨r,hr,by rw [he]; exact (rotateDistance j _ _).trans h⟩

end Cycle
end
end Metronome.Certified.Hybrid
end

/- ChainDelay -/
section
namespace Metronome.Certified.Hybrid
open Set HalfStep
noncomputable section

namespace Cycle
variable {a : Parameters} {R : Cycle a} {x : State 7}
opaque Near.mono {d e : ℝ} (h : R.Near x d) (he : d≤e) : R.Near x e := by
  obtain ⟨r,hr,hb⟩ := h
  exact ⟨r,hr,hb.trans he⟩
end Cycle

/-- The entrance arcs consume a bounded delay before exponential decay. -/
def Follows {a : Parameters} (R : Cycle a) (C : Chain a) (M ρ D δ : ℝ) : Prop :=
  ∀ j : ℕ, ∀ t : ℝ, 0≤t →
    R.Near ((signedShift 4)^[j] (C.path.mechanical t)) (M*Real.exp (-ρ*(t-D))*δ)
namespace Follows
variable {a : Parameters} {R : Cycle a} {C : Chain a} {M ρ D δ : ℝ}

opaque rotate (h : Follows R C M ρ D δ) (k : ℕ) : Follows R (C.rotate k) M ρ D δ := by
  intro j t ht
  rw [C.rotate_mech k ht,← Function.iterate_add_apply]
  exact h _ t ht

opaque mono {T ε : ℝ} (h : Follows R C M ρ D δ) (hM : 1≤M) (hr : 0<ρ)
    (hd : 0≤δ) (hT : D≤T) (he : δ≤ε) : Follows R C M ρ T ε := by
  intro j t ht
  apply (h j _ ht).mono
  have hm : 0≤M := zero_le_one.trans hM
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (sub_le_sub_left hT t) (neg_nonpos.mpr hr.le))) hm)
    he hd (by positivity)

opaque pre {q : Modes 7} {y : ℝ → State 7} {u : ℝ}
    (h : Follows R C M ρ D δ) (hM : 1≤M) (hr : 0<ρ) (hd : 0≤δ) (hD : 0≤D)
    (hy : Legal a q (C.mode 0) y u) (e : y u=C.arc 0 0)
    (hf : ∀ s ∈ Icc (0:ℝ) u, ∀ j : ℕ, R.Near ((signedShift 4)^[j] (y s)) δ) :
    Follows R (C.pre hy e) M ρ (u+D) δ := by
  intro j t ht
  rcases le_total t u with h₁|h₂
  · have hi : t∈Icc (0:ℝ) u := ⟨ht,h₁⟩
    rw [C.pre_mech_first hy e hi]
    apply (hf _ hi j).mono
    have hu := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hr.le)
      (sub_nonpos.mpr (h₁.trans (le_add_of_nonneg_right hD)))
    exact le_mul_of_one_le_left hd (one_le_mul_of_one_le_of_one_le hM
      (Real.one_le_exp_iff.mpr hu))
  · rw [C.pre_mech_rest hy e h₂,← sub_sub]
    exact h j _ (sub_nonneg.mpr h₂)

opaque final {T L z : ℝ} (h : Follows R C M ρ T (L*z))
    (t : ℝ) (ht : 0≤t) :
    R.Near (C.path.mechanical t) (M*Real.exp (ρ*T)*L * Real.exp (-ρ*t)*z) := by
  have hh := h 0 t ht
  rw [show -ρ*(t-T)=ρ*T+(-ρ*t) by ring,Real.exp_add] at hh
  apply Cycle.Near.mono hh
  exact le_of_eq (by ring)

end Follows
end
end Metronome.Certified.Hybrid
end

/- HybridResetUnique -/
section
namespace Metronome.Certified.Hybrid
open Set Filter
open scoped Topology ContDiff
noncomputable section

variable {n : ℕ} {a : Parameters} {p : Path n}

/-- Viability of the outgoing closed region. Only a weak one-sided
velocity inequality is needed, so no regularity of an arbitrary competing
path has to be assumed. -/
def Inward (a : Parameters) (x w : ℝ) (q : Mode) : Prop :=
  match q with
  | .waitPositive => x=0 → w≤0
  | .pushPositive => (x=0 → 0≤w) ∧ (x=a.escapementAngle → w≤0)
  | .waitNegative => x=0 → 0≤w
  | .pushNegative => (x=0 → w≤0) ∧ (x= -a.escapementAngle → 0≤w)

opaque no_alternative {x w : ℝ} {q r : Mode} (h : Inward a x w q)
    (hr : General.Reset a x w q r) : q=r := by
  rcases hr with h0 | ⟨rfl,_,hx,hw⟩ | ⟨rfl,_,hx,hw⟩ | ⟨rfl,_,hx,hw⟩ |
    ⟨rfl,_,hx,hw⟩ | ⟨rfl,_,hx,hw⟩ | ⟨rfl,_,hx,hw⟩
  · exact h0
  · exact (hw.not_ge (h hx)).elim
  · exact (hw.not_ge (h.2 hx)).elim
  · exact (hw.not_ge (h.1 hx)).elim
  · exact (hw.not_ge (h hx)).elim
  · exact (hw.not_ge (h.2 hx)).elim
  · exact (hw.not_ge (h.1 hx)).elim

opaque outgoing_unique {x w : ℝ} {q r r' : Mode}
    (h : Inward a x w r) (h' : Inward a x w r')
    (hr : General.Reset a x w q r) (hr' : General.Reset a x w q r') : r=r' := by
  by_cases e : q=r
  · subst r; exact no_alternative h hr'
  by_cases f : q=r'
  · subst r'; exact (no_alternative h' hr).symm
  cases q <;> simp only [General.Reset,e,f,false_or,reduceCtorEq,false_and,true_and,or_false] at hr hr'
  · exact hr.1.trans hr'.1.symm
  · rcases hr with ⟨rfl,_,hw⟩|⟨rfl,_,hw⟩ <;> rcases hr' with ⟨rfl,_,hv⟩|⟨rfl,_,hv⟩ <;>
      first | rfl | exact (lt_asymm hw hv).elim
  · exact hr.1.trans hr'.1.symm
  · rcases hr with ⟨rfl,_,hw⟩|⟨rfl,_,hw⟩ <;> rcases hr' with ⟨rfl,_,hv⟩|⟨rfl,_,hv⟩ <;>
      first | rfl | exact (lt_asymm hw hv).elim

opaque inward_of_derivative {x : ℝ→ℝ} {w t : ℝ} {q : Mode}
    (hd : HasDerivWithinAt x w (Ici t) t)
    (h : ∀ᶠ s in 𝓝[>] t, General.ModeAdmissible a (x s) q) :
    Inward a (x t) w q := by
  have hm : HasDerivWithinAt x w (Ioi t) t := hd.mono Ioi_subset_Ici_self
  have hs := (hasDerivWithinAt_iff_tendsto_slope' (show t∉Ioi t from lt_irrefl t)).mp hm
  have hL (hh : ∀ᶠ s in 𝓝[>] t, x t≤x s) : 0≤w := by
    apply ge_of_tendsto hs
    filter_upwards [hh,self_mem_nhdsWithin] with s h₁ h₂
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr (le_of_lt h₂))
  have hU (hh : ∀ᶠ s in 𝓝[>] t, x s≤x t) : w≤0 := by
    apply le_of_tendsto hs
    filter_upwards [hh,self_mem_nhdsWithin] with s h₁ h₂
    rw [slope_def_field]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₁) (sub_nonneg.mpr (le_of_lt h₂))
  cases q with
  | waitPositive => intro e; apply hU; rw [e]; exact h
  | waitNegative => intro e; apply hL; rw [e]; exact h
  | pushPositive =>
    constructor
    · intro e; apply hL; rw [e]; exact h.mono (fun _ h => h.1)
    · intro e; apply hU; rw [e]; exact h.mono (fun _ h => h.2)
  | pushNegative =>
    constructor
    · intro e; apply hU; rw [e]; exact h.mono (fun _ h => h.2)
    · intro e; apply hL; rw [e]; exact h.mono (fun _ h => h.1)

opaque right_inward (ha : a.Physical) (h : General.IsSolution a p)
    {t : ℝ} (ht : 0≤t) (i : Fin n) :
    Inward a ((p.mechanical t).2.1 i) ((p.mechanical t).2.2 i) (p.controller t i) := by
  let K := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n => ℝ) i)
  have hd : HasDerivWithinAt (fun s => (p.mechanical s).2.1 i)
      ((p.mechanical t).2.2 i) (Ici t) t :=
    K.hasFDerivAt.comp_hasDerivWithinAt t (right_derivative ha h ht).snd.fst
  apply inward_of_derivative hd
  obtain ⟨u,hu,_,hA,_⟩ := right_segment h ht
  filter_upwards [Ioo_mem_nhdsGT hu] with s hs
  exact hA s ⟨hs.1.le,hs.2.le⟩ i

end
end Metronome.Certified.Hybrid
end

/- HybridUniqueness -/
section
namespace Metronome.Certified.Hybrid
open Set Filter
open scoped Topology ContDiff
noncomputable section

variable {n : ℕ} {a : Parameters} {p r : Path n}

def Match (p r : Path n) (t : ℝ) : Prop :=
  p.mechanical t = r.mechanical t ∧ p.controller t = r.controller t

def UpTo (p r : Path n) (t : ℝ) : Prop := ∀ s∈Ico (0:ℝ) t, Match p r s

opaque closed_upTo : IsClosed {t | UpTo p r t} := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro t ht
  change ¬ ∀ s∈Ico (0:ℝ) t, Match p r s at ht
  simp only [not_forall] at ht
  obtain ⟨s,hs,hne⟩ := ht
  exact mem_of_superset (Ioi_mem_nhds hs.2) (fun _ hu he => hne (he s ⟨hs.1,hu⟩))

opaque match_at_endpoint (ha : a.Physical) (hp : General.IsSolution a p)
    (hr : General.IsSolution a r) (h0 : Match p r 0)
    {t : ℝ} (ht : 0≤t) (h : UpTo p r t) : Match p r t := by
  rcases ht.eq_or_lt with e | ht
  · rwa [← e]
  have he : ∀ᶠ u in 𝓝[<] t, Match p r u := by
    filter_upwards [Ioo_mem_nhdsLT ht] with u hu
    exact h u ⟨hu.1.le,hu.2⟩
  have hm : 𝓝[<] t ≤ 𝓝[Ici 0] t :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (mem_of_superset
      (Ioo_mem_nhdsLT ht) (fun _ h => h.1.le)))
  have hx : p.mechanical t = r.mechanical t :=
    tendsto_nhds_unique_of_eventuallyEq
      ((hp.2.2.2.1 t ht.le).tendsto.mono_left hm)
      ((hr.2.2.2.1 t ht.le).tendsto.mono_left hm)
      (he.mono fun _ h => h.1)
  obtain ⟨q,hq,hR⟩ := left_reset hp ht
  obtain ⟨q',hq',hR'⟩ := left_reset hr ht
  obtain ⟨s,hs,h₁,h₂⟩ := (he.and (hq.and hq')).exists
  have hqq : q=q' := h₁.symm.trans (hs.2.trans h₂)
  rw [← hqq] at hR'
  refine ⟨hx,?_⟩
  funext i
  have hi := right_inward ha hp ht.le i
  rw [hx] at hR hi
  exact outgoing_unique hi (right_inward ha hr ht.le i) (hR i) (hR' i)

opaque match_interval (ha : a.Physical) (hp : General.IsSolution a p)
    (hr : General.IsSolution a r) {t : ℝ} (ht : 0≤t) (h : Match p r t) :
    ∃ u, t<u ∧ ∀ s ∈ Ico t u, Match p r s := by
  obtain ⟨u,hu,hpC,_⟩ := right_segment hp ht
  obtain ⟨v,hv,hrC,_⟩ := right_segment hr ht
  let b := min u v
  have hpu (s : ℝ) (hs : s∈Ico t b) : p.controller s = p.controller t :=
    hpC s ⟨hs.1,hs.2.trans_le (min_le_left _ _)⟩
  have hrv (s : ℝ) (hs : s∈Ico t b) : r.controller s = p.controller t :=
    (hrC s ⟨hs.1,hs.2.trans_le (min_le_right _ _)⟩).trans h.2.symm
  have hI : Icc t b ⊆ Ici 0 := fun _ hm => ht.trans hm.1
  have hc := hp.2.2.2.1.mono hI
  have hd := hr.2.2.2.1.mono hI
  let B := p.mechanical '' Icc t b ∪ r.mechanical '' Icc t b
  have hB : IsCompact B := (isCompact_Icc.image_of_continuousOn hc).union
    (isCompact_Icc.image_of_continuousOn hd)
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hB
    (physical_field_C1 ha (p.controller t)).locallyLipschitz.locallyLipschitzOn
  have he : EqOn p.mechanical r.mechanical (Icc t b) := by
    refine ODE_solution_unique_of_mem_Icc_right (v := fun _ x => General.field a x (p.controller t))
      (s := fun _ => B) (fun _ _ => hK) hc ?_ ?_ hd ?_ ?_ h.1
    · intro s hs
      have H := right_derivative ha hp (ht.trans hs.1)
      rw [hpu s hs] at H
      exact H
    · intro s hs
      exact Or.inl ⟨s,⟨hs.1,hs.2.le⟩,rfl⟩
    · intro s hs
      have H := right_derivative ha hr (ht.trans hs.1)
      rw [hrv s hs] at H
      exact H
    · intro s hs
      exact Or.inr ⟨s,⟨hs.1,hs.2.le⟩,rfl⟩
  exact ⟨b,lt_min hu hv,fun s hs =>
    ⟨he ⟨hs.1,hs.2.le⟩,(hpu s hs).trans (hrv s hs).symm⟩⟩

/-- The official solution predicate permits arbitrary refinements of
the event partition. Nevertheless both observable components are unique,
even against competitors not assumed regular or close for positive times. -/
opaque solution_unique (ha : a.Physical) (hp : General.IsSolution a p)
    (hr : General.IsSolution a r) (hx : p.mechanical 0=r.mechanical 0)
    (hq : p.controller 0=r.controller 0) (T : ℝ) (hT : 0≤T) :
    p.mechanical T = r.mechanical T ∧ p.controller T = r.controller T := by
  have h0 : Match p r 0 := ⟨hx,hq⟩
  let S := {t | UpTo p r t}
  have hs : Icc (0:ℝ) T ⊆ S := by
    have hs0 : 0∈S := fun s h => (h.2.not_ge h.1).elim
    apply ((closed_upTo (p:=p) (r:=r)).inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset hs0
    intro t ht hi
    have ht' : UpTo p r t := hi ⟨ht.1,le_rfl⟩
    have hm := match_at_endpoint ha hp hr h0 ht.1 ht'
    obtain ⟨u,hu,h⟩ := match_interval ha hp hr ht.1 hm
    apply mem_of_superset (Ioo_mem_nhdsGT hu)
    intro w hw s hs
    rcases lt_or_ge s t with h₁|h₁
    · exact ht' s ⟨hs.1,h₁⟩
    · exact h s ⟨h₁,hs.2.trans hw.2⟩
  exact match_at_endpoint ha hp hr h0 hT (hs ⟨hT,le_rfl⟩)

end
end Metronome.Certified.Hybrid
end

/- HybridEntrance -/
section
namespace Metronome.Certified.Hybrid
open Set HalfStep
noncomputable section

def back (k : ℕ) (z : State 7) := (signedShift 3)^[k] z

opaque back_cancel (k : ℕ) (z : State 7) : (signedShift 4)^[k] (back k z)=z := by
  induction k with
  | zero => rfl
  | succ j ih =>
    change (signedShift 4)^[j+1] ((signedShift 3)^[j+1] z)=_
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply' (signedShift 3),
      signedShift_right]
    exact ih

opaque back_dist (k : ℕ) (z x : State 7) :
    ‖back k z - x‖ ≤ ‖z-(signedShift 4)^[k] x‖ := by
  induction k generalizing z with
  | zero => exact le_rfl
  | succ j ih =>
    have h := shiftDistance 3 z (signedShift 4 ((signedShift 4)^[j] x))
    rw [signedShift_left] at h
    rw [Function.iterate_succ_apply']
    exact (ih (signedShift 3 z)).trans h

opaque back_right {a : Parameters} {q : Modes 7} {z : State 7} {j : ℕ}
    (h : General.RightAdmissible a z ((shiftModes 4)^[j] q)) :
    General.RightAdmissible a (back j z) q := by
  induction j generalizing z with
  | zero => exact h
  | succ j ih =>
    rw [Function.iterate_succ_apply'] at h
    have h₁ := signedShift_rightAdmissible 3 h
    have hm (r : Modes 7) : shiftModes 3 (shiftModes 4 r)=r := by
      funext i
      simp [shiftModes,flip_twice,add_assoc,show (3:Fin 7)+4=0 by decide]
    rw [hm] at h₁
    exact ih h₁

namespace Cycle
variable {a : Parameters} (R : Cycle a)

def Tracks (M ρ T L δ : ℝ) (x : State 7) (q : Modes 7) :=
  ∀ z : State 7, General.RightAdmissible a z q → ‖z-x‖<δ →
    ∃ C : Chain a, C.arc 0 0=z ∧ C.mode 0=q ∧ Follows R C M ρ T (L*‖z-x‖)

variable {R : Cycle a} {M ρ T L δ : ℝ} {x : State 7} {q : Modes 7}

opaque Tracks.rotate (h : R.Tracks M ρ T L δ x q) (hm : 1≤M) (hr : 0<ρ)
    (hl : 1≤L) (j : ℕ) :
    R.Tracks M ρ T L δ ((signedShift 4)^[j] x) ((shiftModes 4)^[j] q) := by
  intro z hz he
  have hb := back_dist j z x
  obtain ⟨C,hx,hq,hf⟩ := h (back j z) (back_right hz) (hb.trans_lt he)
  have hL := zero_le_one.trans hl
  refine ⟨C.rotate j,?_,?_,(hf.rotate j).mono hm hr (by positivity) le_rfl
    (mul_le_mul_of_nonneg_left hb hL)⟩
  · exact (congrArg _ hx).trans (back_cancel j _)
  · exact congrArg _ hq

opaque cover (R : Cycle a) (hm : 1≤M) (hr : 0<ρ) (hl : 1≤L)
    (hp : ∀ e : Frame, R.Tracks M ρ T L δ (R.y (e*R.t)) pushModes)
    (hw : ∀ e : Frame, R.Tracks M ρ T L δ (R.z (e*R.u)) waitModes)
    (s : ℝ) (hs : 0≤s) :
    R.Tracks M ρ T L δ (R.orbit.mechanical s) (R.orbit.controller s) := by
  obtain ⟨k,hk⟩ : ∃ k, s∈Ico (R.chain.time k) (R.chain.time (k+1)) := ⟨_,R.chain.interval hs⟩
  have hi := R.chain.offset_mem (k:=k) (t:=s) ⟨hk.1,hk.2.le⟩
  unfold orbit
  rw [R.chain.mech_on hk,R.chain.ctrl_on hk]
  change _ ∈ Icc _ (R.stream.len k) at hi
  change R.Tracks _ _ _ _ _ (R.stream.arc k _) (Stream.mode k)
  obtain ⟨j,rfl|rfl⟩ := two_cases k
  · rw [Stream.len_push] at hi
    obtain ⟨e,he⟩ := normalized R.push.positive hi
    rw [Stream.arc_push,Stream.mode_push,he]
    exact (hp e).rotate hm hr hl j
  · rw [Stream.len_wait] at hi
    obtain ⟨e,he⟩ := normalized R.wait.positive hi
    rw [Stream.arc_wait,Stream.mode_wait,he]
    exact (hw e).rotate hm hr hl j

opaque attracting (R : Cycle a) (ha : a.Physical) (hm : 1≤M) (hr : 0<ρ)
    (hT : 0<T) (hl : 1≤L) (hd : 0<δ)
    (hp : ∀ e : Frame, R.Tracks M ρ T L δ (R.y (e*R.t)) pushModes)
    (hw : ∀ e : Frame, R.Tracks M ρ T L δ (R.z (e*R.u)) waitModes) :
    General.Attracting a R.orbit R.period := by
  refine ⟨δ,M*Real.exp (ρ*T)*L,ρ,hd,one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hm (Real.one_le_exp_iff.mpr (mul_pos hr hT).le)) hl,hr,?_⟩
  intro s hs z hz he
  obtain ⟨C,hx,hq,hf⟩ := R.cover hm hr hl hp hw _ hs.1 z hz he
  have hx' := C.start.1.trans hx
  have hq' := C.start.2.trans hq
  refine ⟨⟨C.path,C.solution,hx',hq'⟩,?_⟩
  intro w hW hZ hQ t ht
  rw [(solution_unique ha hW C.solution (hZ.trans hx'.symm)
    (hQ.trans hq'.symm) _ ht).1]
  exact hf.final t ht

end Cycle
end
end Metronome.Certified.Hybrid
end

/- HybridStreamTracking -/
section
namespace Metronome.Certified.Hybrid
open Set HalfStep
noncomputable section
namespace Stream
variable {a : Parameters} (S : Stream a) (R : Cycle a) {T : ℝ}

opaque time_upper (h : ∀ j, S.t j + S.u j ≤ T) (j : ℕ) :
    S.chain.time (2*j) ≤ j*T := by
  induction j with
  | zero => simp [Chain.time_zero]
  | succ j ih =>
    rw [show 2*(j+1)=2*j+1+1 by omega,Chain.time_succ,Chain.time_succ,Nat.cast_succ,add_mul,one_mul]
    change _ + S.len _ + S.len _ ≤ _
    rw [S.len_push,S.len_wait,add_assoc]
    exact add_le_add ih (h j)

opaque within_pair {t : ℝ} {k j : ℕ} (h : ∀ i, S.t i + S.u i ≤ T)
    (hk : t ∈ Ico (S.chain.time k) (S.chain.time (k+1))) (hj : k≤2*j+1) :
    t≤((j:ℝ)+1)*T := by
  rw [← Nat.cast_succ]
  exact hk.2.le.trans ((S.chain.progress.monotone
    (show k+1≤2*(j+1) by omega)).trans (S.time_upper h (j+1)))

opaque tracking (h : ∀ i, S.t i + S.u i ≤ T) {d : ℝ → ℝ}
    (hb : ∀ (j : ℕ) (t : ℝ), t≤((j:ℝ)+1)*T → ∀ e : Frame,
      ‖S.y j (e*S.t j)-R.y (e*R.t)‖≤d t ∧ ‖S.z j (e*S.u j)-R.z (e*R.u)‖≤d t)
    (b : ℕ) (t : ℝ) (ht : 0≤t) :
    R.Near ((signedShift 4)^[b] (S.chain.path.mechanical t)) (d t) := by
  obtain ⟨k,hk⟩ : ∃ k, t∈Ico (S.chain.time k) (S.chain.time (k+1)) := ⟨_,S.chain.interval ht⟩
  have hi := S.chain.offset_mem (k:=k) (t:=t) ⟨hk.1,hk.2.le⟩
  rw [S.chain.mech_on hk]
  change _ ∈ Icc _ (S.len k) at hi
  change R.Near ((signedShift 4)^[b] (S.arc k _)) _
  obtain ⟨j,rfl|rfl⟩ := two_cases k
  · rw [S.len_push] at hi
    obtain ⟨e,he⟩ := normalized (S.push j).positive hi
    rw [S.arc_push,he]
    have H := R.near_push (b+j) e (hb j t (S.within_pair h hk (by omega)) e).1
    rwa [Function.iterate_add_apply] at H
  · rw [S.len_wait] at hi
    obtain ⟨e,he⟩ := normalized (S.wait j).positive hi
    rw [S.arc_wait,he]
    have H := R.near_wait (b+j) e (hb j t (S.within_pair h hk (by omega)) e).2
    rwa [Function.iterate_add_apply] at H

end Stream
end
end Metronome.Certified.Hybrid
end

/- StablePhysicalPair -/
section
namespace Metronome.Certified.HalfStep
open Set Filter Metric ReturnPower
open scoped Topology ContDiff
noncomputable section

opaque exists_physical_arc_exact {μ c d K τ : ℝ} {q : Modes 7} {X : State 7} {t : ℝ}
    (C : FlightChart μ c d K τ q X t) (hμ : 0<μ) (ht : 0<t) (b : ℝ)
    (hs : ∀ s : Frame, Signs (coupledAffineFlight μ c d K τ q X (s*t))) :
    ∀ᶠ p in 𝓝 (((0:ℝ),X),t), 0<p.1.1 →
      ∃ y : ℝ → State 7, y 0=scaleState p.1.1 μ p.1.2 ∧
        y p.2=scaleState p.1.1 μ (C.endpoint p) ∧
        Arc (resonantParams 7 p.1.1 μ c d K τ b) q y p.2 ∧
        (∀ s : Frame, y (s*p.2) = scaleState p.1.1 μ (C.family p s)) := by
  let p₀ : FlightData 7 := ((0,X),t)
  let Y := fun z : FlightData 7 × Frame => C.family z.1 z.2
  have hc (s : Frame) : ContinuousAt Y (p₀,s) := by
    have hg : ContinuousAt (fun z : FlightData 7 × Frame => (C.family z.1,z.2)) (p₀,s) :=
      (C.smooth.continuousAt.comp (f:=fun z : FlightData 7 × Frame => z.1) (continuousAt_fst (p:=(p₀,s)))).prodMk continuousAt_snd
    exact continuous_eval.continuousAt.comp hg
  have hu : ∀ᶠ p in 𝓝 p₀, ∀ s ∈ (univ : Set Frame),
      Signs (C.family p s) ∧ ∀ i, |p.1.1 * (C.family p s).2.1 i| < Real.pi := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro s _
    have hy : Signs (Y (p₀,s)) := by
      change Signs (C.family ((0,X),t) s)
      rw [C.affine.self_of_nhds s]
      exact hs s
    apply Filter.Eventually.and
    · exact (hc s).tendsto.eventually (signs_open.eventually_mem hy)
    · apply Filter.eventually_all.mpr
      intro i
      have hA : ContinuousAt (fun z : FlightData 7 × Frame =>
          |z.1.1.1 * (Y z).2.1 i|) (p₀,s) := by
        have h := hc s
        fun_prop
      apply hA.eventually_lt continuousAt_const
      simpa [p₀] using Real.pi_pos
  have ht' : ∀ᶠ p in 𝓝 p₀, 0<p.2 :=
    continuousAt_const.eventually_lt continuousAt_snd ht
  filter_upwards [hu,ht',C.solves] with p hp hp' hS
  intro ha
  obtain ⟨y,hx,hz,hd⟩ := hS.physical b ha.ne' hμ.ne' hp'
  have he : y p.2=scaleState p.1.1 μ (C.endpoint p) := by
    simpa only [FlightChart.endpoint,one_mul] using hz ⟨1,zero_le_one,le_rfl⟩
  have hw (s : ℝ) (h : s∈Icc (0:ℝ) p.2) : Signs (y s) ∧ ∀ i, |(y s).2.1 i|<Real.pi := by
    let u : Frame := ⟨s/p.2,div_nonneg h.1 hp'.le,(div_le_one hp').mpr h.2⟩
    have hu := hz u
    rw [show (u:ℝ)*p.2=s from div_mul_cancel₀ s hp'.ne'] at hu
    rw [hu]
    exact ⟨signs_under_scale _ μ ha (hp u trivial).1, (hp u trivial).2⟩
  exact ⟨y,hx,he,⟨hp',hd,fun s h => (hw s h).1,fun s h => (hw s h).2⟩,hz⟩

namespace Concrete

variable {X : E} {s : ℝ} {C : PushChart X} {D : WaitChart X s} {p w : Hit}

def middle (C : PushChart X) (p : Hit) (u : ℝ × E) : ℝ × E :=
  (u.1,impact C.endpoint p u)

def pushPath (C : PushChart X) (p : Hit) (u : ℝ × E) := C.family (u,p u)

def waitPath (C : PushChart X) (D : WaitChart X s) (p w : Hit) (u : ℝ × E) :=
  D.family (middle C p u,w (middle C p u))

/-- The exact leg durations and the two physical paths, with access to
the C¹ dependence of the normalized-time curves for orbital estimates. -/
structure Pair (C : PushChart X) (D : WaitChart X s) (p w : Hit)
    (u : ℝ × E) (y z : ℝ → E) : Prop where
  first : Legal (params X u.1) pushModes waitModes y (p u)
  second : Legal (params X u.1) waitModes endModes z (w (middle C p u))
  init : y 0 = scaleState u.1 μ u.2
  join : y (p u) = z 0
  close : z (w (middle C p u)) = signedShift 4 (scaleState u.1 μ (relative C D p w u))
  first_hit : (y (p u)).2.1 0 = (params X u.1).escapementAngle
  next_hit : (z (w (middle C p u))).2.1 3 = 0
  excursion : (params X u.1).escapementAngle < (z (w (middle C p u))).2.1 0
  path₁ : ∀ e : Frame, y (e*p u) = scaleState u.1 μ (pushPath C p u e)
  path₂ : ∀ e : Frame, z (e*w (middle C p u)) = scaleState u.1 μ (waitPath C D p w u e)

opaque SignedChart.middle_center (H : SignedChart C D p w) :
    middle C p (0,X) = (0,Y X) := by
  unfold middle impact
  rw [H.push.center,C.endpoint_base]
  rfl

opaque SignedChart.middle_smooth (H : SignedChart C D p w) :
    ContDiffAt ℝ 1 (middle C p) (0,X) := contDiffAt_fst.prodMk H.push.endpoint

opaque SignedChart.second_smooth (H : SignedChart C D p w) :
    ContDiffAt ℝ 1 (w ∘ middle C p) (0,X) := by
  have h : ContDiffAt ℝ 1 w (middle C p (0,X)) := H.middle_center.symm ▸ H.wait.smooth
  exact h.comp (0,X) H.middle_smooth

opaque SignedChart.arcs_smooth (H : SignedChart C D p w) :
    ContDiffAt ℝ 1 (pushPath C p) (0,X) ∧ ContDiffAt ℝ 1 (waitPath C D p w) (0,X) := by
  have hC : ContDiffAt ℝ 1 C.family ((0,X),p (0,X)) := by
    rw [H.push.center]; exact C.smooth
  have hD : ContDiffAt ℝ 1 D.family (middle C p (0,X),w (middle C p (0,X))) := by
    rw [H.middle_center,H.wait.center]; exact D.smooth
  exact ⟨hC.comp (f:=fun u => (u,p u)) (0,X) (contDiffAt_id.prodMk H.push.smooth),
    hD.comp (f:=fun u => (middle C p u,w (middle C p u))) (0,X)
      (H.middle_smooth.prodMk H.second_smooth)⟩

opaque SignedChart.return_smooth (H : SignedChart C D p w) :
    ContDiffAt ℝ 1 (relative C D p w) (0,X) := by
  have he : ContDiffAt ℝ 1 (impact D.endpoint w) (middle C p (0,X)) := by
    rw [H.middle_center]; exact H.wait.endpoint
  exact (signedShift 3).contDiff.contDiffAt.comp (0,X) (he.comp (0,X) H.middle_smooth)

opaque SignedChart.to_section (H : SignedChart C D p w) (h : AffineInput X s) :
    ∀ᶠ u in 𝓝 ((0:ℝ),X), (relative C D p w u).2.1 0=0 := by
  have ht : Tendsto (middle C p) (𝓝 ((0:ℝ),X)) (𝓝 ((0:ℝ),Y X)) := by
    rw [← H.middle_center]
    exact H.middle_smooth.continuousAt
  filter_upwards [ht.eventually H.wait.equation] with u hu
  rw [D.endpoint_base] at hu
  change (impact D.endpoint w (middle C p u)).2.1 3 = (V X s).2.1 3 at hu
  change -(impact D.endpoint w (middle C p u)).2.1 3 = 0
  rw [hu,h.endpoint_zero,neg_zero]

opaque SignedChart.legal_returns (H : SignedChart C D p w) (h : AffineInput X s) :
    ∀ᶠ u in 𝓝 ((0:ℝ),X), 0<u.1 → 0≤u.2.2.1 0 → ∃ y z, Pair C D p w u y z := by
  have ht : Tendsto (middle C p) (𝓝 ((0:ℝ),X)) (𝓝 ((0:ℝ),Y X)) := by
    rw [← H.middle_center]; exact H.middle_smooth.continuousAt
  have h₁ : Tendsto (fun u => (u,p u)) (𝓝 ((0:ℝ),X)) (𝓝 (((0:ℝ),X),P)) := by
    rw [← H.push.center]; exact continuousAt_id.prodMk H.push.smooth.continuousAt
  have h₂ : Tendsto (fun u => (u,w u)) (𝓝 ((0:ℝ),Y X)) (𝓝 (((0:ℝ),Y X),s-P)) := by
    rw [← H.wait.center]; exact continuousAt_id.prodMk H.wait.smooth.continuousAt
  have ha := h₁.eventually (exists_physical_arc_exact C μ_pos P_pos (b X) h.push_signs)
  have hb := ht.eventually (h₂.eventually (exists_physical_arc_exact D μ_pos
    (sub_pos.mpr h.waitPos) (b X) h.wait_signs))
  filter_upwards [H.push.equation,ht.eventually H.wait.equation,ha,hb] with u hp hw ha hb
  intro hA hx
  obtain ⟨y,hy,hye,hya,hyp⟩ := ha hA
  obtain ⟨z,hz,hze,hza,hzp⟩ := hb hA
  rw [C.endpoint_base] at hp
  rw [D.endpoint_base] at hw
  change (C.endpoint (u,p u)).2.1 0 = b X at hp
  change (D.endpoint (middle C p u,w (middle C p u))).2.1 3 = (V X s).2.1 3 at hw
  have hi : 0 ≤ (y 0).2.1 0 := by rw [hy]; exact mul_nonneg hA.le hx
  have h₀ : (y (p u)).2.1 0 = (params X u.1).escapementAngle := by
    rw [hye]; exact congrArg (u.1 * ·) hp
  have hj : y (p u) = z 0 := hye.trans hz.symm
  have h₃ : (z (w (middle C p u))).2.1 3 = 0 := by
    rw [hze]
    change u.1 * (D.endpoint (middle C p u,w (middle C p u))).2.1 3 = 0
    rw [hw,h.endpoint_zero,mul_zero]
  obtain ⟨hL,hM,hE⟩ := legal_pair hya hza hi h₀ hj h₃
  refine ⟨y,z,hL,hM,hy,hj,?_,h₀,h₃,hE,hyp,hzp⟩
  rw [hze,signedShift_scale]
  change _ = scaleState u.1 μ
    (signedShift 4 (signedShift 3 (D.endpoint (middle C p u,w (middle C p u)))))
  rw [signedShift_right]
  rfl

end Concrete
end
end Metronome.Certified.HalfStep
end

/- AllReturnSteps -/
section
/-! A uniform estimate on every intermediate section and on any C¹
observable of that section. The observable can be an entire normalized
pair of flight curves, so time resynchronization is unnecessary. -/
namespace Metronome.Certified.ReturnPower
open Filter Metric Set
open scoped Topology ContDiff NNReal
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

opaque finite_prefix {f : E → E} {x : E} {L : E →L[ℝ] E}
    {g : E → F} {U : E → Prop} (k : ℕ)
    (h : HasStrictFDerivAt f L x) (hp : f x = x)
    (hg : ContDiffAt ℝ 1 g x) (hU : ∀ᶠ y in 𝓝 x, U y) :
    ∃ M : ℝ, 1≤M ∧ ∀ᶠ y in 𝓝 x, ∀ j : Fin k,
      U (f^[j.val] y) ∧ ‖g (f^[j.val] y) - g x‖ ≤ M * ‖y-x‖ := by
  let G := fderiv ℝ g x
  let N : Fin k → ℝ≥0 := fun j => ‖G.comp (L^j.val)‖₊
  let K := Finset.univ.sup N + 1
  have h1 : 1 ≤ K := le_add_self
  refine ⟨K,h1,Filter.eventually_all.mpr ?_⟩
  intro j
  have hf := h.iterate hp j.val
  have hx : f^[j.val] x = x := Function.IsFixedPt.iterate hp _
  have ht : Tendsto (f^[j.val]) (𝓝 x) (𝓝 x) := by
    simpa only [hx] using hf.continuousAt.tendsto
  have hs : HasStrictFDerivAt g G (f^[j.val] x) := by
    rw [hx]; exact hg.hasStrictFDerivAt one_ne_zero
  have hk : N j < K := lt_of_le_of_lt
    (Finset.le_sup (f:=N) (Finset.mem_univ j)) (lt_add_one _)
  obtain ⟨V,hV,hL⟩ := (hs.comp x hf).exists_lipschitzOnWith_of_nnnorm_lt K hk
  filter_upwards [ht.eventually hU,hV] with y hy hv
  exact ⟨hy,by simpa only [Function.comp_apply,hx,dist_eq_norm] using
    hL.dist_le_mul y hv x (mem_of_mem_nhds hV)⟩

opaque all_iterates {P : ℝ × E → E} {a : ℝ} {x : E} {k : ℕ}
    {g : E → F} {U : E → Prop} (hk : 0<k)
    (h : ContDiffAt ℝ 1 P (a,x)) (hp : P (a,x)=x)
    (hc : ‖dState P (a,x)^k‖ < 1)
    (hg : ContDiffAt ℝ 1 g x) (hU : ∀ᶠ y in 𝓝 x, U y) :
    ∃ ρ M r : ℝ, 0<ρ ∧ ρ<1 ∧ 1≤M ∧ 0<r ∧
      ∀ y ∈ closedBall x r, ∀ n : ℕ, U ((atScale P a)^[n] y) ∧
      ‖g ((atScale P a)^[n] y) - g x‖ ≤ M * ρ^(n/k) * ‖y-x‖ := by
  obtain ⟨ρ,hρ,hρ1,s,hs,hL⟩ := block_contracts h hp hc
  obtain ⟨M,hM,hd⟩ := finite_prefix k (strictDerivative h) hp hg hU
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hd
  refine ⟨ρ,M,min r s,hρ,hρ1,hM,lt_min hr hs,?_⟩
  intro y hy n
  let f := atScale P a
  have hq := block_orbit_bound (f:=f) hp hs hρ hρ1 hL
    (closedBall_subset_closedBall (min_le_right r s) hy) (n/k)
  have hq' : f^[k*(n/k)] y ∈ closedBall x r := by
    rw [mem_closedBall,dist_eq_norm]
    exact hq.2.trans ((mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ hρ.le hρ1.le)).trans (by
        simpa only [mem_closedBall,dist_eq_norm] using
          (closedBall_subset_closedBall (min_le_left r s) hy)))
  have hsplit : f^[n] y = f^[n%k] (f^[k*(n/k)] y) := by
    rw [← Function.iterate_add_apply,Nat.mod_add_div]
  have hstep := hr' hq' ⟨n%k,Nat.mod_lt _ hk⟩
  rw [hsplit,mul_assoc]
  exact ⟨hstep.1,hstep.2.trans (mul_le_mul_of_nonneg_left hq.2 (zero_le_one.trans hM))⟩

/-- If the nth pair ends by (n+1)·T, this supplies the required
positive decay rate in the physical time variable. -/
opaque geometric_clock {k : ℕ} {ρ T : ℝ} (hk : 0<k) (hρ : 0<ρ)
    (hρ1 : ρ<1) (hT : 0<T) :
    ∃ rate : ℝ, 0<rate ∧ ∀ n : ℕ, ∀ t : ℝ, t ≤ ((n:ℝ)+1)*T →
        ρ^(n/k) ≤ ρ⁻¹ * Real.exp (-rate*t) := by
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  have hlog := Real.log_neg hρ hρ1
  let R := -Real.log ρ / ((k:ℝ)*T)
  have hR : 0 < R := div_pos (neg_pos.mpr hlog) (mul_pos hk' hT)
  refine ⟨R,hR,?_⟩
  intro n t ht
  have hn : n+1 ≤ (n/k+1)*k := by
    have hr := Nat.mod_lt n hk
    have he := Nat.mod_add_div n k
    rw [Nat.add_mul,one_mul,Nat.mul_comm (n/k)]
    omega
  have hn' : (n:ℝ)+1 ≤ ((↑(n/k):ℝ)+1)*k := by exact_mod_cast hn
  have ha : t ≤ ((↑(n/k):ℝ)+1)*((k:ℝ)*T) := ht.trans (by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hn' hT.le)
  have hb : R * ((k:ℝ)*T) = -Real.log ρ := div_mul_cancel₀ _ (mul_pos hk' hT).ne'
  have hc : R*t ≤ ((↑(n/k):ℝ)+1)*(-Real.log ρ) := by
    rw [← hb,mul_left_comm]
    exact mul_le_mul_of_nonneg_left ha hR.le
  calc
    ρ^(n/k) = Real.exp ((↑(n/k):ℝ)*Real.log ρ) := by
      rw [Real.exp_nat_mul,Real.exp_log hρ]
    _ ≤ Real.exp (-Real.log ρ + -R*t) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_add,Real.exp_neg,Real.exp_log hρ]

end
end Metronome.Certified.ReturnPower
end

/- StableSection -/
section
namespace Metronome.Certified.HalfStep.Concrete
open Filter Metric ReturnPower
open scoped Topology ContDiff
noncomputable section

variable {X : E} {s : ℝ} {C : PushChart X} {D : WaitChart X s} {p w : Hit}
    {a : ℝ} {x : E}

def next (C : PushChart X) (D : WaitChart X s) (p w : Hit) (a : ℝ) :=
  atScale (relative C D p w) a

def times (C : PushChart X) (p w : Hit) (u : ℝ × E) : ℝ × ℝ :=
  (p u,w (middle C p u))

def frames (C : PushChart X) (D : WaitChart X s) (p w : Hit) (u : ℝ × E) :=
  (pushPath C p u, waitPath C D p w u)

structure LocalPair (C : PushChart X) (D : WaitChart X s) (p w : Hit)
    (a : ℝ) (x : E) : Prop where
  positive : 0<a
  physical : (params X a).Physical
  fixed : next C D p w a x=x
  zero : x.2.1 0=0
  durationC1 : ContDiffAt ℝ 1 (times C p w) (a,x)
  framesC1 : ContDiffAt ℝ 1 (frames C D p w) (a,x)
  smooth : ContDiffAt ℝ 1 (relative C D p w) (a,x)
  power : ‖dState (relative C D p w) (a,x)^256‖ < 1
  lands : ∀ᶠ y in 𝓝 x, (next C D p w a y).2.1 0=0
  legal : ∀ᶠ y in 𝓝 x, 0≤y.2.1 0 → ∃ z v, Pair C D p w (a,y) z v

opaque SignedChart.local_pairs (H : SignedChart C D p w) (h : AffineInput X s) :
    ∀ᶠ u in 𝓝 ((0:ℝ),X), 0<u.1 → (params X u.1).Physical →
      relative C D p w u=u.2 → ‖dState (relative C D p w) u^256‖<1 →
      LocalPair C D p w u.1 u.2 := by
  have ht : ContDiffAt ℝ 1 (times C p w) (0,X) := H.push.smooth.prodMk H.second_smooth
  have hf : ContDiffAt ℝ 1 (frames C D p w) (0,X) :=
    H.arcs_smooth.1.prodMk H.arcs_smooth.2
  filter_upwards [ht.eventually (by simp),hf.eventually (by simp),
    H.return_smooth.eventually (by simp),(H.to_section h).eventually_nhds,
    (H.legal_returns h).eventually_nhds] with u ht hf hr hs he
  intro ha hphys hfix hpow
  have hi : Tendsto (fun y => (u.1,y)) (𝓝 u.2) (𝓝 u) :=
    continuousAt_const.prodMk continuousAt_id
  have hh := hs.self_of_nhds
  rw [hfix] at hh
  refine ⟨ha,hphys,hfix,hh,ht,hf,hr,hpow,hi.eventually hs,?_⟩
  exact (hi.eventually he).mono (fun _ h => h ha)

opaque AffineInput.local_pairs (h : AffineInput X s) :
    ∃ (C : PushChart X) (D : WaitChart X s) (p w : Hit), SignedChart C D p w ∧
    ∃ z : ℝ → E, z 0=X ∧ ContDiffAt ℝ 1 z 0 ∧
      ∀ᶠ a in 𝓝[>] (0:ℝ), LocalPair C D p w a (z a) := by
  obtain ⟨C,D,p,w,H,z,hz,hd,he⟩ := h.stable_return
  have ht : Tendsto (fun a => (a,z a)) (𝓝 (0:ℝ)) (𝓝 (0,X)) := by
    rw [← hz]; exact continuousAt_id.prodMk hd.continuousAt
  refine ⟨C,D,p,w,H,z,hz,hd,?_⟩
  filter_upwards [he,(ht.eventually (H.local_pairs h)).filter_mono nhdsWithin_le_nhds]
    with a ha hL
  exact hL ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1

opaque LocalPair.pair (h : LocalPair C D p w a x) :
    ∃ y z, Pair C D p w (a,x) y z := h.legal.self_of_nhds h.zero.ge

structure InWindow (C : PushChart X) (D : WaitChart X s) (p w : Hit)
    (a m T : ℝ) (y : E) : Prop where
  first : m ≤ p (a,y)
  second : m ≤ w (middle C p (a,y))
  upper : p (a,y) + w (middle C p (a,y)) ≤ T
  zero : (next C D p w a y).2.1 0=0
  legal : 0≤y.2.1 0 → ∃ z v, Pair C D p w (a,y) z v

opaque LocalPair.window (h : LocalPair C D p w a x) :
    ∃ m T : ℝ, 0<m ∧ 0<T ∧ ∀ᶠ y in 𝓝 x, InWindow C D p w a m T y := by
  obtain ⟨_,_,H⟩ := h.pair
  have hu : 0 < p (a,x) := H.first.positive
  have hv : 0 < w (middle C p (a,x)) := H.second.positive
  obtain ⟨m,hm,h1⟩ := exists_between (lt_min hu hv)
  obtain ⟨T,hT⟩ := exists_gt (p (a,x) + w (middle C p (a,x)))
  have hi : ContinuousAt (fun y => times C p w (a,y)) x :=
    h.durationC1.continuousAt.comp (f:=fun y => (a,y)) (continuousAt_const.prodMk continuousAt_id)
  have hp : ContinuousAt (fun y => p (a,y)) x := hi.fst
  have hw : ContinuousAt (fun y => w (middle C p (a,y))) x := hi.snd
  refine ⟨m,T,hm,(add_pos hu hv).trans hT,?_⟩
  filter_upwards [continuousAt_const.eventually_lt hp (h1.trans_le (min_le_left _ _)),
    continuousAt_const.eventually_lt hw (h1.trans_le (min_le_right _ _)),
    (hp.add hw).eventually_lt continuousAt_const hT,h.lands,h.legal] with y hy hz ht hs hl
  exact ⟨hy.le,hz.le,ht.le,hs,hl⟩

def PathBound (C : PushChart X) (D : WaitChart X s) (p w : Hit)
    (a : ℝ) (x y : E) (R : ℝ) : Prop :=
  ∀ e : Frame,
    ‖scaleState a μ (pushPath C p (a,y) e) - scaleState a μ (pushPath C p (a,x) e)‖ ≤ R ∧
    ‖scaleState a μ (waitPath C D p w (a,y) e) - scaleState a μ (waitPath C D p w (a,x) e)‖ ≤ R

opaque physical_bound {f g : Curve E} {R : ℝ} (a : ℝ) (e : Frame) (h : ‖f-g‖ ≤ R) :
    ‖scaleState a μ (f e) - scaleState a μ (g e)‖ ≤ ‖physicalScalingL 7 a μ‖ * R := by
  let L := physicalScalingL 7 a μ
  change ‖L (f e)-L (g e)‖ ≤ ‖L‖ * R
  rw [← map_sub]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (((f-g).norm_coe_le_norm e).trans h) (norm_nonneg _))

opaque pathBound_of_frames {y : E} {R S : ℝ}
    (h : ‖frames C D p w (a,y)-frames C D p w (a,x)‖ ≤ R)
    (hle : ‖physicalScalingL 7 a μ‖ * R ≤ S) : PathBound C D p w a x y S := by
  rw [Prod.norm_def,max_le_iff] at h
  intro e
  exact ⟨(physical_bound (f:=pushPath C p (a,y)) (g:=pushPath C p (a,x)) a e h.1).trans hle,
    (physical_bound (f:=waitPath C D p w (a,y)) (g:=waitPath C D p w (a,x)) a e h.2).trans hle⟩

/-- No lower bound on the first positive angle is required. The first
iterate enters the section exactly and all subsequent iterates remain
there. All flight lengths have uniform bounds in physical time. -/
structure Stable (C : PushChart X) (D : WaitChart X s) (p w : Hit)
    (a : ℝ) (x : E) (m T rate M r : ℝ) : Prop extends LocalPair C D p w a x where
  m_pos : 0<m
  T_pos : 0<T
  rate_pos : 0<rate
  factor : 1≤M
  radius : 0<r
  bounds : ∀ y ∈ closedBall x r, 0 ≤ y.2.1 0 → ∀ n : ℕ,
    let v := (next C D p w a)^[n] y
    InWindow C D p w a m T v ∧ 0≤v.2.1 0 ∧
      ∀ t : ℝ, t ≤ ((n:ℝ)+1)*T → PathBound C D p w a x v (M*Real.exp (-rate*t)*‖y-x‖)

opaque LocalPair.stable (h : LocalPair C D p w a x) :
    ∃ m T rate M r, Stable C D p w a x m T rate M r := by
  obtain ⟨m,T,hm,hT,hU⟩ := h.window
  have hg : ContDiffAt ℝ 1 (fun y => frames C D p w (a,y)) x :=
    h.framesC1.comp (f:=fun y => (a,y)) x (contDiffAt_const.prodMk contDiffAt_id)
  obtain ⟨ρ,M,r,hρ,hρ1,hM,hr,hL⟩ := all_iterates (by decide : 0<256) h.smooth h.fixed h.power hg hU
  obtain ⟨rate,hR,hclock⟩ := geometric_clock (by decide : 0<256) hρ hρ1 hT
  let K := ‖physicalScalingL 7 a μ‖
  refine ⟨m,T,rate,max 1 (K*M*ρ⁻¹),r,h,hm,hT,hR,le_max_left _ _,hr,?_⟩
  intro y hy h0 n
  have hI : 0 ≤ ((next C D p w a)^[n] y).2.1 0 := by
    cases n with
    | zero => exact h0
    | succ n => rw [Function.iterate_succ_apply']; exact (hL y hy n).1.zero.ge
  refine ⟨(hL y hy n).1,hI,?_⟩
  intro t ht
  apply pathBound_of_frames (hL y hy n).2
  have hn : 0 ≤ K*M := mul_nonneg (norm_nonneg _) (zero_le_one.trans hM)
  calc
    _ = (K*M * ρ^(n/256)) * ‖y-x‖ := by simp only [K,mul_assoc]
    _ ≤ (K*M * (ρ⁻¹ * Real.exp (-rate*t))) * ‖y-x‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hclock n t ht) hn) (norm_nonneg _)
    _ ≤ _ := by
      rw [← mul_assoc (K*M)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le) (norm_nonneg _)

end
end Metronome.Certified.HalfStep.Concrete
end

/- StableTail -/
section
namespace Metronome.Certified.HalfStep.Concrete
open Set Filter Metric Hybrid
open scoped Topology
noncomputable section
variable {X : E} {s : ℝ} {C : PushChart X} {D : WaitChart X s} {p w : Hit}
  {a : ℝ} {x : E} {m T ρ M r : ℝ}
  {y z : ℝ → E}

def Pair.cycle (P₀ : Pair C D p w (a,x) y z) (h : next C D p w a x=x) :
    Cycle (params X a) where
  t := p (a,x)
  u := w (middle C p (a,x))
  y := y
  z := z
  push := P₀.first
  wait := P₀.second
  meet := P₀.join
  step := by
    calc
      _ = signedShift 4 (scaleState a μ (next C D p w a x)) := P₀.close
      _ = signedShift 4 (y 0) := by rw [h,P₀.init]
  over := P₀.excursion

opaque Stable.tail (H : Stable C D p w a x m T ρ M r)
    (P₀ : Pair C D p w (a,x) y z) {v : E} (hv : v∈closedBall x r) (hz : 0≤v.2.1 0) :
    ∃ G : Chain (params X a), G.arc 0 0=scaleState a μ v ∧ G.mode 0=pushModes ∧
      Follows (P₀.cycle H.fixed) G M ρ 0 ‖v-x‖ := by
  let U := fun j => (next C D p w a)^[j] v
  have hW (j : ℕ) : InWindow C D p w a m T (U j) := (H.bounds v hv hz j).1
  have hPair (j : ℕ) : ∃ y z, Pair C D p w (a,U j) y z :=
    (hW j).legal (H.bounds v hv hz j).2.1
  choose f g hP using hPair
  let S : Stream (params X a) :=
    { t := fun j => p (a,U j)
      u := fun j => w (middle C p (a,U j))
      y := f
      z := g
      push := fun j => (hP j).first
      wait := fun j => (hP j).second
      meet := fun j => (hP j).join
      step := fun j => by
        have hj : U (j+1)=next C D p w a (U j) := Function.iterate_succ_apply' _ _ _
        rw [(hP (j+1)).init,hj]
        exact (hP j).close
      lower := ⟨_,H.m_pos,fun j => ⟨(hW j).first,(hW j).second⟩⟩ }
  refine ⟨S.chain,(hP 0).init,rfl,?_⟩
  have hU : ∀ j, S.t j+S.u j≤T := fun j => (hW j).upper
  let d := fun t => M*Real.exp (-ρ*t)*‖v-x‖
  have hb : ∀ (j : ℕ) (t : ℝ), t≤((j:ℝ)+1)*T → ∀ e : Frame,
      ‖f j (e*S.t j)-y (e*p (a,x))‖≤d t ∧
      ‖g j (e*S.u j)-z (e*w (middle C p (a,x)))‖≤d t := by
    intro j t ht e
    have he := (H.bounds v hv hz j).2.2 t ht e
    dsimp only [S]
    rw [(hP j).path₁ e,(hP j).path₂ e,P₀.path₁ e,P₀.path₂ e]
    exact he
  intro j t ht
  rw [sub_zero]
  exact S.tracking (P₀.cycle H.fixed) hU (d:=d) hb j t ht

end
end Metronome.Certified.HalfStep.Concrete
end

/- HybridClusters -/
section
namespace Metronome.Certified.Hybrid
open Set HalfStep
open scoped Fin.NatCast
noncomputable section

opaque evenAngle (j : ℕ) (Y : State 7) (i : Fin 7) :
    ((signedShift 4)^[2*j] Y).2.1 i=Y.2.1 (i+(j:Fin 7)) := by
  induction j generalizing i with
  | zero => simp
  | succ j ih =>
    rw [show 2*(j+1)=2*j+1+1 by omega,Function.iterate_succ_apply',
      Function.iterate_succ_apply',signedShift_square]
    change ((signedShift 4)^[2*j] Y).2.1 (i+1)=_
    rw [ih,Nat.cast_succ,add_assoc,add_comm (1:Fin 7)]

opaque oddAngle (j : ℕ) (Y : State 7) (i : Fin 7) :
    ((signedShift 4)^[2*j+1] Y).2.1 i= -Y.2.1 (i+4+(j:Fin 7)) := by
  rw [Function.iterate_succ_apply']
  exact congrArg Neg.neg (evenAngle j Y (i+4))

opaque doubleMode (j : ℕ) (q : Modes 7) (i : Fin 7) :
    (shiftModes 4)^[2*j] q i=q (i+(j:Fin 7)) := by
  induction j generalizing i with
  | zero => simp
  | succ j ih =>
    rw [show 2*(j+1)=2*j+1+1 by omega,Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    change flipMode (flipMode ((shiftModes 4)^[2*j] q (i+4+4)))=_
    rw [flip_twice,ih,Nat.cast_succ,add_assoc i 4,show (4:Fin 7)+4=1 by decide,
      add_assoc,add_comm (1:Fin 7)]

opaque complement (i : Fin 7) : ∃ j : ℕ, j<7 ∧ i+(j:Fin 7)=0 :=
  ⟨(-i).val,(-i).isLt,by simp⟩

namespace Cycle
variable {a : Parameters} (R : Cycle a)

opaque clusters : General.ClusterCount R.orbit 7 := by
  refine ⟨id,Function.surjective_id,fun i j => ⟨?_,?_⟩⟩
  · intro e
    change i=j at e
    subst j
    exact fun _ _ => ⟨rfl,rfl,rfl⟩
  intro h
  obtain ⟨k,_,hk⟩ := complement i
  have he := (h (R.chain.time (2*(2*k))) (R.chain.progress.monotone (Nat.zero_le _))).2.2
  unfold orbit at he
  rw [R.chain.ctrl_at] at he
  change Stream.mode (2*(2*k)) i=Stream.mode (2*(2*k)) j at he
  rw [Stream.mode_push,doubleMode,doubleMode] at he
  have hi : j+(k:Fin 7)=0 := by
    by_contra hn
    simp [pushModes,hk,hn] at he
    split at he <;> contradiction
  exact add_right_cancel (hk.trans hi.symm)

opaque excursion (j : ℕ) (hj : j<14) : ∃ t ∈ Icc (0:ℝ) R.period,
    R.orbit.mechanical t=(signedShift 4)^[j] (R.z R.u) := by
  refine ⟨R.chain.time (2*j+1+1),
    ⟨R.chain.progress.monotone (Nat.zero_le _),R.chain.progress.monotone (show 2*j+1+1≤28 by omega)⟩,?_⟩
  unfold orbit
  rw [R.chain.mech_at,← R.chain.join]
  change R.stream.arc (2*j+1) (R.stream.len (2*j+1))=_
  rw [Stream.arc_wait,Stream.len_wait]
  rfl

opaque operating : General.Operating a R.orbit R.period := by
  refine ⟨fun i => ?_, fun i => ?_, fun t ht i => ?_⟩
  · obtain ⟨k,hk,hi⟩ := complement i
    obtain ⟨t,ht,he⟩ := R.excursion (2*k) (by omega)
    exact ⟨t,ht,by rw [he,evenAngle,hi]; exact R.over⟩
  · obtain ⟨k,hk,hi⟩ := complement (i+4)
    obtain ⟨t,ht,he⟩ := R.excursion (2*k+1) (by omega)
    exact ⟨t,ht,by rw [he,oddAngle,hi]; exact neg_lt_neg R.over⟩
  · have hi := R.chain.interval ht.1
    unfold orbit
    rw [R.chain.mech_on hi]
    exact (R.chain.law _).bounded _
      (R.chain.offset_mem (k:=R.chain.idx t) ⟨hi.1,hi.2.le⟩) i

opaque finish (ha : a.Physical) (hat : General.Attracting a R.orbit R.period) :
    NewClusterMotion :=
  ⟨7,by decide,a,ha,R.orbit,R.chain.solution,R.chain.regular,R.period,
    R.periodic,R.primitive,hat,R.operating,⟨7,by decide,R.clusters⟩,R.no_pair⟩

end Cycle
end
end Metronome.Certified.Hybrid
end

/- PhaseEntry -/
section
namespace Metronome.Certified.HalfStep.Concrete
open Metric Set
open scoped Topology
noncomputable section

variable {X : E} {s : ℝ} {C : PushChart X} {D : WaitChart X s} {p w : Hit}
    {a : ℝ} {x : E}

def phasePush (C : PushChart X) (p : Hit) (a : ℝ) (x : E) (e : Frame) : E :=
  scaleState a μ (pushPath C p (a,x) e)
def phaseWait (C : PushChart X) (D : WaitChart X s) (p w : Hit)
    (a : ℝ) (x : E) (e : Frame) : E :=
  scaleState a μ (waitPath C D p w (a,x) e)

/-- For an incoming phase during a push, retain only the suffix of that
push and the next wait. The last state is represented in the next
section's original coordinates. -/
structure PushEntry (C : PushChart X) (D : WaitChart X s) (p w : Hit)
    (a : ℝ) (x z : E) (T r R : ℝ) (t u : ℝ) (y b : ℝ → E) (v : E) : Prop where
  push : Legal (params X a) pushModes waitModes y t
  wait : Legal (params X a) waitModes endModes b u
  start : y 0=z
  meet : y t=b 0
  step : b u=signedShift 4 (scaleState a μ v)
  length : t+u≤T
  inside : v∈closedBall x r
  zero : v.2.1 0=0
  error : ‖v-x‖≤R
  first : ∀ h∈Icc (0:ℝ) t, ∃ f : Frame, ‖y h-phasePush C p a x f‖≤R
  second : ∀ h∈Icc (0:ℝ) u, ∃ f : Frame, ‖b h-phaseWait C D p w a x f‖≤R

structure WaitEntry (C : PushChart X) (D : WaitChart X s) (p w : Hit)
    (a : ℝ) (x z : E) (T r R : ℝ) (u : ℝ) (b : ℝ → E) (v : E) : Prop where
  wait : Legal (params X a) waitModes endModes b u
  start : b 0=z
  step : b u=signedShift 4 (scaleState a μ v)
  length : u≤T
  inside : v∈closedBall x r
  zero : v.2.1 0=0
  error : ‖v-x‖≤R
  second : ∀ h∈Icc (0:ℝ) u, ∃ f : Frame, ‖b h-phaseWait C D p w a x f‖≤R

structure Entrance (C : PushChart X) (D : WaitChart X s) (p w : Hit)
    (a : ℝ) (x : E) (T r L δ : ℝ) : Prop where
  time_pos : 0<T
  lip : 1≤L
  radius : 0<δ
  onPush : ∀ (e : Frame) (z : E), General.RightAdmissible (params X a) z pushModes →
    ‖z-phasePush C p a x e‖ < δ → ∃ t u y b v,
      PushEntry C D p w a x z T r (L * ‖z-phasePush C p a x e‖) t u y b v
  onWait : ∀ (e : Frame) (z : E), General.RightAdmissible (params X a) z waitModes →
    ‖z-phaseWait C D p w a x e‖ < δ → ∃ u b v,
      WaitEntry C D p w a x z T r (L * ‖z-phaseWait C D p w a x e‖) u b v

def Entrances (C : PushChart X) (D : WaitChart X s) (p w : Hit) (a : ℝ) (x : E) :=
  ∀ r : ℝ, 0<r → ∃ T L δ, Entrance C D p w a x T r L δ
end
end Metronome.Certified.HalfStep.Concrete
end

/- StableEntrance -/
section
namespace Metronome.Certified.HalfStep.Concrete
open Set Filter Metric Hybrid
open scoped Topology
noncomputable section
variable {X : E} {s : ℝ} {C : PushChart X} {D : WaitChart X s} {p w : Hit}
  {a : ℝ} {x : E} {m T ρ M r T' L δ : ℝ}
  {y z : ℝ → E}

opaque Stable.wait_tail (H : Stable C D p w a x m T ρ M r)
    (P₀ : Pair C D p w (a,x) y z) {v : E} {b : ℝ → E} {u R : ℝ}
    (hB : Legal (params X a) waitModes endModes b u)
    (hS : b u=signedShift 4 (scaleState a μ v))
    (hv : v∈closedBall x r) (hz : v.2.1 0=0) (he : ‖v-x‖≤R)
    (hf : ∀ h∈Icc (0:ℝ) u, ∃ f : Frame, ‖b h-phaseWait C D p w a x f‖≤R) :
    ∃ G : Chain (params X a), G.arc 0 0=b 0 ∧ G.mode 0=waitModes ∧
      Follows (P₀.cycle H.fixed) G M ρ u R := by
  obtain ⟨G,hx,hq,h⟩ := H.tail P₀ hv hz.ge
  have hy : Legal (params X a) waitModes ((G.rotate 1).mode 0) b u := by
    change Legal _ _ (shiftModes 4 (G.mode 0)) _ _
    rw [hq,shift_push]
    exact hB
  have e : b u=(G.rotate 1).arc 0 0 := hS.trans (congrArg (signedShift 4) hx.symm)
  refine ⟨(G.rotate 1).pre hy e,rfl,rfl,?_⟩
  have hd := (norm_nonneg _).trans he
  have ht := (h.rotate 1).mono H.factor H.rate_pos (norm_nonneg _) le_rfl he
  have hpre := ht.pre H.factor H.rate_pos hd le_rfl hy e (by
    intro t ht j
    obtain ⟨f,hf⟩ := hf _ ht
    apply (P₀.cycle H.fixed).near_wait j f
    change ‖b t-z (f*w (middle C p (a,x)))‖≤R
    rw [P₀.path₂]
    exact hf)
  simpa only [add_zero] using hpre

opaque Stable.tracks_wait (H : Stable C D p w a x m T ρ M r)
    (P₀ : Pair C D p w (a,x) y z) (hE : Entrance C D p w a x T' r L δ)
    (e : Frame) :
    (P₀.cycle H.fixed).Tracks M ρ T' L δ (z (e*w (middle C p (a,x)))) waitModes := by
  rw [P₀.path₂]
  intro Y hY hnear
  obtain ⟨u,b,v,hb⟩ := hE.onWait e Y hY hnear
  obtain ⟨G,hg,hq,hf⟩ := H.wait_tail P₀ hb.wait hb.step hb.inside hb.zero hb.error hb.second
  exact ⟨G,hg.trans hb.start,hq,hf.mono H.factor H.rate_pos
    ((norm_nonneg _).trans hb.error) hb.length le_rfl⟩

opaque Stable.tracks_push (H : Stable C D p w a x m T ρ M r)
    (P₀ : Pair C D p w (a,x) y z) (hE : Entrance C D p w a x T' r L δ)
    (e : Frame) :
    (P₀.cycle H.fixed).Tracks M ρ T' L δ (y (e*p (a,x))) pushModes := by
  rw [P₀.path₁]
  intro Y hY hnear
  obtain ⟨t,u,f,b,v,hb⟩ := hE.onPush e Y hY hnear
  obtain ⟨G,hg,hq,hf⟩ := H.wait_tail P₀ hb.wait hb.step hb.inside hb.zero hb.error hb.second
  have hR := (norm_nonneg _).trans hb.error
  have hy : Legal (params X a) pushModes (G.mode 0) f t := hq.symm ▸ hb.push
  have hs := hb.meet.trans hg.symm
  refine ⟨G.pre hy hs,hb.start,rfl,?_⟩
  apply Follows.mono _ H.factor H.rate_pos hR hb.length le_rfl
  apply hf.pre H.factor H.rate_pos hR hb.wait.positive.le hy hs
  intro k hk j
  obtain ⟨v,hv⟩ := hb.first k hk
  apply (P₀.cycle H.fixed).near_push j v
  change ‖f k-y (v*p (a,x))‖≤_
  rw [P₀.path₁]
  exact hv

/-- This completes the transition from the continuously monitored pair
and its finite entry estimates to the full infinite-time official claim. -/
opaque LocalPair.motion (h : LocalPair C D p w a x)
    (he : Entrances C D p w a x) : NewClusterMotion := by
  obtain ⟨y,z,P₀⟩ := h.pair
  obtain ⟨m,T,ρ,M,r,H⟩ := h.stable
  obtain ⟨U,L,δ,hE⟩ := he r H.radius
  let R := P₀.cycle H.fixed
  apply R.finish H.physical
  exact R.attracting H.physical H.factor H.rate_pos hE.time_pos hE.lip hE.radius
    (H.tracks_push P₀ hE) (H.tracks_wait P₀ hE)

end
end Metronome.Certified.HalfStep.Concrete
end

/- RawLeg -/
section
namespace Metronome.Certified.HalfStep.Concrete
open Set Metric Filter ReturnPower
open scoped Topology ContDiff
noncomputable section

variable {X : E} {s : ℝ} {C : PushChart X} {D : WaitChart X s} {p w : Hit}
  {a : ℝ} {x : E} {q : Modes 7} {ξ : E} {T : ℝ}

def last (D : WaitChart X s) (w : Hit) (u : ℝ×E) : E :=
  signedShift 3 (impact D.endpoint w u)
def secondFrame (D : WaitChart X s) (w : Hit) (u : ℝ×E) : Curve E :=
  D.family (u,w u)

def Good (X : E) (J : FlightChart μ c d K τ q ξ T) (v : FlightData 7) : Prop :=
  ∃ f : ℝ→E, f 0=scaleState v.1.1 μ v.1.2 ∧
    f v.2=scaleState v.1.1 μ (J.endpoint v) ∧
    Arc (params X v.1.1) q f v.2 ∧
    ∀ e : Frame, f (e*v.2)=scaleState v.1.1 μ (J.family v e)

structure RawLeg (X : E) (J : FlightChart μ c d K τ q ξ T)
    (h : Hit) (a : ℝ) (x : E) : Prop where
  nearFixed : ∀ᶠ y in 𝓝 x, Good X J ((a,y),h (a,x))
  nearHit : ∀ᶠ y in 𝓝 x, Good X J ((a,y),h (a,y))
  timesC1 : ContDiffAt ℝ 1 h (a,x)
  frameC1 : ContDiffAt ℝ 1 (fun u => J.family (u,h u)) (a,x)
  impactC1 : ContDiffAt ℝ 1 (impact J.endpoint h) (a,x)

opaque raw_leg_near (X : E) (J : FlightChart μ c d K τ q ξ T) {h : Hit}
    {i : Fin 7} {L : E →L[ℝ] E} {f : E}
    (hh : HitChart J.endpoint (angle i) ξ T L f h)
    (ht : 0<T) (hs : ∀ e : Frame, Signs (φ q ξ (e*T))) :
    ∀ᶠ u in 𝓝 ((0:ℝ),ξ), 0<u.1 → RawLeg X J h u.1 u.2 := by
  have hj : ContDiffAt ℝ 1 (fun u => (u,h u)) (0,ξ) := contDiffAt_id.prodMk hh.smooth
  have he : (((0:ℝ),ξ),h (0,ξ)) = (((0:ℝ),ξ),T) := by rw [hh.center]
  have hc : ContDiffAt ℝ 1 J.family ((0,ξ),h (0,ξ)) := by rw [he]; exact J.smooth
  have hf := hc.comp (0,ξ) hj
  have h₀ : Tendsto (fun u => (u,h u)) (𝓝 ((0:ℝ),ξ)) (𝓝 (((0:ℝ),ξ),T)) := by
    rw [← he]; exact hj.continuousAt
  have hv : ∀ᶠ v in 𝓝 (((0:ℝ),ξ),T), 0<v.1.1 → Good X J v :=
    exists_physical_arc_exact J μ_pos ht (b X) hs
  filter_upwards [h₀.eventually hv.eventually_nhds,hh.smooth.eventually (by simp),
    hf.eventually (by simp),hh.endpoint.eventually (by simp)] with u hu h₁ h₂ h₃
  intro ha
  have hF : Tendsto (fun y => ((u.1,y),h u)) (𝓝 u.2) (𝓝 (u,h u)) :=
    (continuousAt_const.prodMk continuousAt_id).prodMk continuousAt_const
  have hH : Tendsto (fun y => ((u.1,y),h (u.1,y))) (𝓝 u.2) (𝓝 (u,h u)) :=
    (continuousAt_id.prodMk h₁.continuousAt).tendsto.comp
      (show Tendsto (fun y => (u.1,y)) (𝓝 u.2) (𝓝 u) from
        continuousAt_const.prodMk continuousAt_id)
  exact ⟨(hF.eventually hu).mono (fun _ h => h ha),(hH.eventually hu).mono (fun _ h => h ha),
    h₁,h₂,h₃⟩

def midst (C : PushChart X) (p : Hit) (u : ℝ×E) := impact C.endpoint p u

structure PhysicalChart (C : PushChart X) (D : WaitChart X s) (p w : Hit)
    (a : ℝ) (x : E) : Prop extends LocalPair C D p w a x where
  rawPush : RawLeg X C p a x
  rawWait : RawLeg X D w a (midst C p (a,x))
  pushHit : ∀ᶠ y in 𝓝 x, (impact C.endpoint p (a,y)).2.1 0=b X
  waitHit : ∀ᶠ y in 𝓝 (midst C p (a,x)), (impact D.endpoint w (a,y)).2.1 3=0

opaque SignedChart.physical_charts (H : SignedChart C D p w) (h : AffineInput X s) :
    ∀ᶠ u in 𝓝 ((0:ℝ),X), LocalPair C D p w u.1 u.2 → PhysicalChart C D p w u.1 u.2 := by
  have ht : Tendsto (middle C p) (𝓝 ((0:ℝ),X)) (𝓝 ((0:ℝ),Y X)) := by
    rw [← H.middle_center]; exact H.middle_smooth.continuousAt
  have h₁ := raw_leg_near X C H.push P_pos h.push_signs
  have h₂ := raw_leg_near X D H.wait (sub_pos.mpr h.waitPos) h.wait_signs
  filter_upwards [h₁,ht.eventually h₂,H.push.equation.eventually_nhds,
    ht.eventually H.wait.equation.eventually_nhds] with u hu hv hp hw
  intro hl
  have hy : Tendsto (fun y => (u.1,y)) (𝓝 u.2) (𝓝 u) :=
    continuousAt_const.prodMk continuousAt_id
  have hz : Tendsto (fun y => (u.1,y)) (𝓝 (midst C p u)) (𝓝 (middle C p u)) :=
    continuousAt_const.prodMk continuousAt_id
  refine ⟨hl,hu hl.positive,hv hl.positive,?_,?_⟩
  · rw [C.endpoint_base] at hp
    exact hy.eventually hp
  · rw [D.endpoint_base] at hw
    change ∀ᶠ v in 𝓝 (middle C p u), (impact D.endpoint w v).2.1 3=(V X s).2.1 3 at hw
    rw [h.endpoint_zero] at hw
    exact hz.eventually hw

structure FirstData (C : PushChart X) (D : WaitChart X s) (p w : Hit)
    (a : ℝ) (x : E) : Prop where
  left : Good X C ((a,x),p (a,x))
  right : Good X D (middle C p (a,x),w (middle C p (a,x)))
  first : (impact C.endpoint p (a,x)).2.1 0=b X
  second : (impact D.endpoint w (middle C p (a,x))).2.1 3=0

opaque PhysicalChart.push_data (h : PhysicalChart C D p w a x) :
    ∀ᶠ y in 𝓝 x, FirstData C D p w a y := by
  have hi : Tendsto (fun y => midst C p (a,y)) (𝓝 x) (𝓝 (midst C p (a,x))) :=
    h.rawPush.impactC1.continuousAt.tendsto.comp
      (show Tendsto (fun y => (a,y)) (𝓝 x) (𝓝 (a,x)) from
        continuousAt_const.prodMk continuousAt_id)
  filter_upwards [h.rawPush.nearHit,hi.eventually h.rawWait.nearHit,h.pushHit,
    hi.eventually h.waitHit] with y h1 h2 h3 h4
  exact ⟨h1,h2,h3,h4⟩

opaque PhysicalChart.midst_pos (h : PhysicalChart C D p w a x) :
    0 < (midst C p (a,x)).2.1 0 := by
  have hp : 0 < a*(b X) := h.physical.2.2.2.2.2.2.2.2.1
  unfold midst
  rw [h.pushHit.self_of_nhds]
  exact pos_of_mul_pos_right hp h.positive.le

end
end Metronome.Certified.HalfStep.Concrete
end

/- FlightSuffix -/
section
namespace Metronome.Certified.HalfStep
open Set Filter
open scoped Topology
noncomputable section

variable {a : Parameters} {q : Modes 7} {y f : ℝ → State 7} {t T r : ℝ}

opaque Arc.agreement (ha : a.Physical) (h : Arc a q y t) (g : Arc a q f T)
    (he : y 0=f 0) (su : r∈Icc (0:ℝ) t) (sv : r∈Icc (0:ℝ) T) : y r=f r := by
  let b := min t T
  have hu : Icc 0 b ⊆ Icc 0 t := Icc_subset_Icc_right (min_le_left _ _)
  have hv : Icc 0 b ⊆ Icc 0 T := Icc_subset_Icc_right (min_le_right _ _)
  have hc : ContinuousOn y (Icc 0 b) :=
    fun s hs => (h.ode s (hu hs)).continuousAt.continuousWithinAt
  have hd : ContinuousOn f (Icc 0 b) :=
    fun s hs => (g.ode s (hv hs)).continuousAt.continuousWithinAt
  let B := y '' Icc 0 b ∪ f '' Icc 0 b
  have hB : IsCompact B := (isCompact_Icc.image_of_continuousOn hc).union
    (isCompact_Icc.image_of_continuousOn hd)
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hB
    (Hybrid.physical_field_C1 ha q).locallyLipschitz.locallyLipschitzOn
  have hh : EqOn y f (Icc 0 b) := by
    refine ODE_solution_unique_of_mem_Icc_right (v:=fun _ x => General.field a x q)
      (s:=fun _ => B) (fun _ _ => hK) hc ?_ ?_ hd ?_ ?_ he
    · exact fun s hs => (h.ode s (hu ⟨hs.1,hs.2.le⟩)).hasDerivWithinAt
    · exact fun s hs => Or.inl ⟨s,⟨hs.1,hs.2.le⟩,rfl⟩
    · exact fun s hs => (g.ode s (hv ⟨hs.1,hs.2.le⟩)).hasDerivWithinAt
    · exact fun s hs => Or.inr ⟨s,⟨hs.1,hs.2.le⟩,rfl⟩
  exact hh ⟨su.1,le_min su.2 sv.2⟩

def suffix (y : ℝ → State 7) (r s : ℝ) := y (r+s)

opaque suffix_zero : suffix y r 0=y r := by simp [suffix]
opaque suffix_end : suffix y r (t-r)=y t := by simp [suffix]
opaque suffix_mem (hr : 0≤r) {v : ℝ} (hv : v∈Icc (0:ℝ) (t-r)) :
    r+v∈Icc (0:ℝ) t := ⟨add_nonneg hr hv.1,(le_sub_iff_add_le'.mp hv.2)⟩

opaque Arc.cut (h : Arc a q y t) (hr : 0≤r) (hrt : r<t) :
    Arc a q (suffix y r) (t-r) := by
  refine ⟨sub_pos.mpr hrt,?_,fun s hs => h.signs _ (suffix_mem hr hs),
    fun s hs => h.bounded _ (suffix_mem hr hs)⟩
  intro s hs
  have hd := (h.ode _ (suffix_mem hr hs)).scomp s ((hasDerivAt_id s).const_add r)
  rw [one_smul] at hd; exact hd

opaque suffix_frame (ht : 0<t) (hr : 0≤r) {s : ℝ} (hs : s∈Icc (0:ℝ) (t-r)) :
    ∃ e : Frame, suffix y r s=y (e*t) := by
  have hm := suffix_mem hr hs
  refine ⟨⟨(r+s)/t,div_nonneg hm.1 ht.le,(div_le_one ht).mpr hm.2⟩,?_⟩
  change y (r+s)=y ((r+s)/t*t)
  rw [div_mul_cancel₀ _ ht.ne']

/-- Right-admissibility rules out an incoming state exactly on or beyond
the outgoing guard in the old mode, even at the end of the fixed-time
coordinate chart. -/
opaque before_push_hit (ha : a.Physical) (h : Arc a pushModes y t)
    (g : Arc a pushModes f T) (he : y 0=f 0) (h₀ : (y t).2.1 0=a.escapementAngle)
    (hr : r∈Icc (0:ℝ) T) (hg : General.RightAdmissible a (f r) pushModes) :
    r<t ∧ y r=f r ∧ 0≤(y r).2.1 0 := by
  have hb : 0≤(f r).2.1 0 ∧ (f r).2.1 0<a.escapementAngle := by
    have hv := (g.signs r hr).v0
    rcases hg 0 with H|H|H
    · exact ⟨H.1.le,H.2⟩
    · exact ⟨H.1.ge,H.1.trans_lt ha.2.2.2.2.2.2.2.2.1⟩
    · exact (hv.not_gt H.2).elim
  have hs : r<t := by
    by_contra! hle
    have ht : t∈Icc (0:ℝ) T := ⟨h.positive.le,hle.trans hr.2⟩
    rw [Arc.agreement ha h g he ⟨h.positive.le,le_rfl⟩ ht] at h₀
    exact hb.2.not_ge (h₀.symm.trans_le (g.strict0.monotoneOn ht hr hle))
  have hrf := Arc.agreement ha h g he ⟨hr.1,hs.le⟩ hr
  exact ⟨hs,hrf,by rw [hrf];exact hb.1⟩

opaque before_wait_hit (ha : a.Physical) (h : Arc a waitModes y t)
    (g : Arc a waitModes f T) (he : y 0=f 0) (h₀ : (y t).2.1 3=0)
    (hr : r∈Icc (0:ℝ) T) (hg : General.RightAdmissible a (f r) waitModes) :
    r<t ∧ y r=f r := by
  have hb : 0<(f r).2.1 3 := by
    have hv := (g.signs r hr).v3
    rcases hg 3 with H|H
    · exact H
    · exact (hv.not_gt H.2).elim
  have hs : r<t := by
    by_contra! hle
    have ht : t∈Icc (0:ℝ) T := ⟨h.positive.le,hle.trans hr.2⟩
    rw [Arc.agreement ha h g he ⟨h.positive.le,le_rfl⟩ ht] at h₀
    exact hb.not_ge ((g.strict3.antitoneOn ht hr hle).trans_eq h₀)
  exact ⟨hs,Arc.agreement ha h g he ⟨hr.1,hs.le⟩ hr⟩

opaque legal_wait (h : Arc a waitModes y t) (h₀ : 0 < (y 0).2.1 0)
    (hit : (y t).2.1 3=0) : Legal a waitModes endModes y t := by
  have hs : 0∈Icc (0:ℝ) t := ⟨le_rfl,h.positive.le⟩
  have ht : t∈Icc (0:ℝ) t := ⟨h.positive.le,le_rfl⟩
  have hv (s : ℝ) (hu : s∈Icc (0:ℝ) t) : 0 < (y s).2.1 0 :=
    h₀.trans_le (h.strict0.monotoneOn hs hu hu.1)
  refine ⟨h.positive,h.ode,?_,?_,wait_reset (h.signs t ht) hit,h.bounded⟩
  · intro s hu
    exact wait_closed (h.signs s hu) (hv s hu) (hit.symm.trans_le
      (h.strict3.antitoneOn hu ht hu.2))
  · intro s hu
    have hs' : s∈Icc (0:ℝ) t := ⟨hu.1,hu.2.le⟩
    exact wait_right (h.signs s hs') (hv s hs') (hit.symm.trans_lt (h.strict3 hs' ht hu.2))

end
end Metronome.Certified.HalfStep
end

/- PhaseSurgery -/
section
namespace Metronome.Certified.HalfStep.Concrete
open Set Metric Filter ReturnPower
open scoped Topology ContDiff
noncomputable section

variable {X : E} {s : ℝ} {C : PushChart X} {D : WaitChart X s} {p w : Hit}
  {a T r R : ℝ} {x z v : E}

opaque elapsed_mem (e : Frame) {t : ℝ} (ht : 0<t) : (e:ℝ)*t∈Icc (0:ℝ) t :=
  ⟨mul_nonneg e.property.1 ht.le,mul_le_of_le_one_left ht.le e.property.2⟩

opaque elapsed_of_mem {t h : ℝ} (ht : 0<t) (hh : h∈Icc (0:ℝ) t) :
    ∃ e : Frame, h=(e:ℝ)*t :=
  ⟨⟨h/t,div_nonneg hh.1 ht.le,(div_le_one ht).mpr hh.2⟩,
    (div_mul_cancel₀ h ht.ne').symm⟩

opaque last_shift (D : WaitChart X s) (w : Hit) (u : ℝ×E) :
    scaleState a μ (impact D.endpoint w u)=signedShift 4 (scaleState a μ (last D w u)) := by
  rw [signedShift_scale,last,signedShift_right]

opaque last_zero (D : WaitChart X s) (w : Hit) (u : ℝ×E)
    (h : (impact D.endpoint w u).2.1 3=0) : (last D w u).2.1 0=0 := by
  change -(impact D.endpoint w u).2.1 3=0; rw [h,neg_zero]

opaque push_surgery (H : PhysicalChart C D p w a x)
    (e : Frame) (hz : General.RightAdmissible (params X a) z pushModes)
    (hz' : scaleState a μ (C.family ((a,v),p (a,x)) e) = z)
    (hF : Good X C ((a,v),p (a,x))) (hG : FirstData C D p w a v)
    (ht : p (a,v)+w (middle C p (a,v)) ≤ T)
    (hv : next C D p w a v∈closedBall x r)
    (her : ‖next C D p w a v-x‖ ≤ R)
    (hP : ∀ j, ‖phasePush C p a v j-phasePush C p a x j‖ ≤ R)
    (hW : ∀ j, ‖phaseWait C D p w a v j-phaseWait C D p w a x j‖ ≤ R) :
    ∃ t u y b k, PushEntry C D p w a x z T r R t u y b k := by
  obtain ⟨f,hf,_,hfa,hfp⟩ := hF
  obtain ⟨y,hy,hye,hya,hyp⟩ := hG.left
  obtain ⟨b,hb,hbe,hba,hbp⟩ := hG.right
  let d := (e:ℝ)*p (a,x)
  have hd : d∈Icc (0:ℝ) (p (a,x)) := elapsed_mem e hfa.positive
  have hdf : f d = z := (hfp e).trans hz'
  have h₀ : (y (p (a,v))).2.1 0=(params X a).escapementAngle := by
    rw [hye]; exact congrArg (a*·) hG.first
  have h₃ : (b (w (middle C p (a,v)))).2.1 3=0 := by
    rw [hbe]
    change a*(impact D.endpoint w (middle C p (a,v))).2.1 3=0
    rw [hG.second,mul_zero]
  have hj : y (p (a,v))=b 0 := hye.trans hb.symm
  obtain ⟨hlt,he,he'⟩ := before_push_hit H.physical hya hfa (hy.trans hf.symm) h₀ hd
    (by rw [hdf]; exact hz)
  have hj' : suffix y d (p (a,v)-d)=b 0 := suffix_end.trans hj
  obtain ⟨hp',hw',_⟩ := legal_pair (hya.cut hd.1 hlt) hba
    (by rw [suffix_zero]; exact he') (by rw [suffix_end]; exact h₀) hj' h₃
  refine ⟨p (a,v)-d,w (middle C p (a,v)),suffix y d,b,next C D p w a v,
    hp',hw',suffix_zero.trans (he.trans hdf),hj',hbe.trans (last_shift D w _),
    (add_le_add_left (sub_le_self _ hd.1) _).trans ht,hv,last_zero D w _ hG.second,her,?_,?_⟩
  · intro u hu
    obtain ⟨j,hj⟩ := suffix_frame (y:=y) hya.positive hd.1 hu
    refine ⟨j,?_⟩
    rw [hj,hyp j];exact hP j
  · intro u hu
    obtain ⟨j,hj⟩ := elapsed_of_mem hba.positive hu
    refine ⟨j,?_⟩
    rw [hj,hbp j];exact hW j

opaque wait_surgery (H : PhysicalChart C D p w a x)
    (e : Frame) (hz : General.RightAdmissible (params X a) z waitModes)
    (hz' : scaleState a μ (D.family ((a,v),w (middle C p (a,x))) e)=z)
    (hF : Good X D ((a,v),w (middle C p (a,x))))
    (hG : Good X D ((a,v),w (a,v))) (h₀ : 0 < v.2.1 0)
    (h₃ : (impact D.endpoint w (a,v)).2.1 3=0)
    (ht : w (a,v) ≤ T) (hv : last D w (a,v)∈closedBall x r)
    (her : ‖last D w (a,v)-x‖ ≤ R)
    (hW : ∀ j, ‖scaleState a μ (secondFrame D w (a,v) j)-phaseWait C D p w a x j‖ ≤ R) :
    ∃ u b k, WaitEntry C D p w a x z T r R u b k := by
  obtain ⟨f,hf,_,hfa,hfp⟩ := hF
  obtain ⟨b,hb,hbe,hba,hbp⟩ := hG
  let d := (e:ℝ)*w (middle C p (a,x))
  have hd : d∈Icc (0:ℝ) (w (middle C p (a,x))) := elapsed_mem e hfa.positive
  have hdf : f d = z := (hfp e).trans hz'
  have hend : (b (w (a,v))).2.1 3=0 := by
    rw [hbe]; change a*(impact D.endpoint w (a,v)).2.1 3=0; rw [h₃,mul_zero]
  obtain ⟨hlt,he⟩ := before_wait_hit H.physical hba hfa (hb.trans hf.symm) hend hd
    (by rw [hdf]; exact hz)
  have hinit : 0 < (b 0).2.1 0 := by rw [hb]; exact mul_pos H.positive h₀
  have hpos : 0 < (suffix b d 0).2.1 0 := by
    rw [suffix_zero]
    exact hinit.trans_le (hba.strict0.monotoneOn ⟨le_rfl,hba.positive.le⟩ ⟨hd.1,hlt.le⟩ hd.1)
  have hl := legal_wait (hba.cut hd.1 hlt) hpos (by rw [suffix_end]; exact hend)
  refine ⟨w (a,v)-d,suffix b d,last D w (a,v),hl,suffix_zero.trans (he.trans hdf),
    suffix_end.trans (hbe.trans (last_shift D w _)),(sub_le_self _ hd.1).trans ht,
    hv,last_zero D w _ h₃,her,?_⟩
  intro u hu
  obtain ⟨j,hj⟩ := suffix_frame (y:=b) hba.positive hd.1 hu
  refine ⟨j,?_⟩
  rw [hj,hbp j]
  exact hW j

end
end Metronome.Certified.HalfStep.Concrete
end

/- PhaseInverse -/
section
namespace Metronome.Certified.HalfStep.Concrete
open Filter Metric Set
open scoped Topology ContDiff NNReal
noncomputable section

/-- Every point of a reference flight has an ambient inverse chart of
uniform size, with a uniform bound on the displacement of its initial
state. The fixed duration is essential: a moving-hit endpoint collapses
one direction. -/
def LiftAt (F : E → Curve E) (X : E) : Prop :=
  ∃ M : ℝ, 0<M ∧ ∀ V∈𝓝 X, ∃ δ : ℝ, 0<δ ∧
    ∀ (e : Frame) (z : E), ‖z-F X e‖<δ →
      ∃ Y∈V, F Y e=z ∧ ‖Y-X‖≤M*‖z-F X e‖

def PhysicalLift (a : ℝ) (F : E → Curve E) (X : E) : Prop :=
  ∃ M : ℝ, 0<M ∧ ∀ V∈𝓝 X, ∃ δ : ℝ, 0<δ ∧
    ∀ (e : Frame) (z : E), ‖z-scaleState a μ (F X e)‖<δ →
      ∃ Y∈V, scaleState a μ (F Y e)=z ∧ ‖Y-X‖≤M*‖z-scaleState a μ (F X e)‖

opaque LiftAt.physical {F : E → Curve E} {X : E} (h : LiftAt F X) {a : ℝ} (ha : 0<a) :
    PhysicalLift a F X := by
  let S := physicalScalingL 7 a μ
  let T := physicalScalingL 7 a⁻¹ μ⁻¹
  have hμ := μ_pos.ne'
  have hS (v : E) : S (T v) = v := by
    ext <;> simp [S,T,physicalScalingL_apply,scaleState] <;> field_simp
  have hT (v : E) : T (S v) = v := by
    ext <;> simp [S,T,physicalScalingL_apply,scaleState] <;> field_simp
  obtain ⟨M,hM,h⟩ := h
  let K := ‖T‖+1
  have hk : 0<K := by unfold K; positivity
  refine ⟨M*K,mul_pos hM hk,?_⟩
  intro V hV
  obtain ⟨δ,hδ,hδ'⟩ := h V hV
  refine ⟨δ/K,div_pos hδ hk,?_⟩
  intro e z hz
  have he : ‖T z - F X e‖ ≤ K * ‖z-S (F X e)‖ := by
    calc
      _ = ‖T (z-S (F X e))‖ := by rw [map_sub,hT]
      _ ≤ _ := (T.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (lt_add_one _).le (norm_nonneg _))
  obtain ⟨Y,hy,h1,h2⟩ := hδ' e (T z) (he.trans_lt ((lt_div_iff₀' hk).mp hz))
  refine ⟨Y,hy,?_,h2.trans ?_⟩
  · change S _=z; rw [h1,hS]
  · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left he hM.le

def vertical : E →L[ℝ] FlightData 7 :=
  (ContinuousLinearMap.inr ℝ ℝ E).prod 0

opaque vertical_apply (Y : E) : vertical Y = ((0,Y),0) := rfl

variable {X : E} {t : ℝ} {q : Modes 7} (C : FlightChart μ c d K τ q X t)

def direct (t : ℝ) (e : Frame) : E →L[ℝ] E := NormedSpace.exp (((e:ℝ)*t) • L)
def undo (t : ℝ) (e : Frame) : E →L[ℝ] E := NormedSpace.exp (-(((e:ℝ)*t) • L))

opaque undo_bounded (t : ℝ) : ∃ D : ℝ≥0, 0<D ∧ ∀ e, ‖undo t e‖≤D := by
  have hc : Continuous (undo t) := flightExp_smooth.continuous.comp
    (show Continuous (fun e : Frame => -(((e:ℝ)*t) • L)) by fun_prop)
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨⟨max 1 M,le_max_of_le_left zero_le_one⟩,?_,fun e =>
    (hM e trivial).trans (le_max_right _ _)⟩
  exact NNReal.coe_pos.mp (lt_of_lt_of_le zero_lt_one (le_max_left (1:ℝ) M))

opaque derivative_frame (e : Frame) (v : E) :
    fderiv ℝ C.family ((0,X),t) (vertical v) e = direct t e v := by
  let J : Curve E →L[ℝ] E := ContinuousMap.evalCLM ℝ e
  let F := fun Y : E => (((0:ℝ),Y),t)
  have hi : HasFDerivAt F vertical X :=
    ((hasFDerivAt_const (0:ℝ) X).prodMk (hasFDerivAt_id X)).prodMk (hasFDerivAt_const t X)
  have hf := J.hasFDerivAt.comp X
    ((C.smooth.differentiableAt one_ne_zero).hasFDerivAt.comp X hi)
  have hg : HasFDerivAt (J ∘ C.family ∘ F) (direct t e) X := by
    have hx := (direct t e).hasFDerivAt (x:=X)
    apply (hx.add_const (φ q 0 (e*t))).congr_of_eventuallyEq
    have hm : Tendsto (fun y => (y,t)) (𝓝 X) (𝓝 (X,t)) :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hm.eventually C.affine] with y hy
    change C.family ((0,y),t) e = direct t e y + φ q 0 (e*t)
    have hu := affineFlight_delta μ c d K τ q y 0 (e*t)
    rw [sub_zero] at hu
    exact (hy e).trans (sub_eq_iff_eq_add.mp hu)
  exact DFunLike.congr_fun (hf.unique hg) v

def frozen (p : FlightData 7) : E → Curve E :=
  fun y => C.family ((p.1.1,y),p.2)

opaque uniform_lift : ∀ᶠ p in 𝓝 (((0:ℝ),X),t), LiftAt (frozen C p) p.1.2 := by
  obtain ⟨D,hD,hbound⟩ := undo_bounded t
  have hD' := NNReal.coe_pos.mpr hD
  let ε : ℝ≥0 := D⁻¹ / 2
  have he : 0<ε := by unfold ε; positivity
  have hgap : 0 < (D:ℝ)⁻¹ - (ε:ℝ) := by
    simp only [ε,NNReal.coe_div,NNReal.coe_inv,NNReal.coe_ofNat]
    linarith [inv_pos.mpr hD']
  let M := ((D:ℝ)⁻¹-(ε:ℝ))⁻¹
  have hM : 0<M := inv_pos.mpr hgap
  obtain ⟨S,hS,hl⟩ := (C.smooth.hasStrictFDerivAt one_ne_zero).approximates_deriv_on_nhds
    (c:=ε) (Or.inr he)
  filter_upwards [eventually_mem_nhds_iff.mpr hS] with p hp
  let I := fun y : E => ((p.1.1,y),p.2)
  have hi : Tendsto I (𝓝 p.1.2) (𝓝 p) :=
    (continuousAt_const.prodMk continuousAt_id).prodMk continuousAt_const
  have hmem : I ⁻¹' S ∈ 𝓝 p.1.2 := hi hp
  have hA (e : Frame) : ApproximatesLinearOn (fun y => frozen C p y e) (direct t e)
      (I ⁻¹' S) ε := by
    intro v hv w hw
    have h := hl (I v) hv (I w) hw
    rw [show I v - I w = vertical (v-w) by simp [I,vertical_apply,Prod.mk_sub_mk]] at h
    have hc := (ContinuousMap.norm_coe_le_norm _ e).trans h
    simp only [ContinuousMap.sub_apply,derivative_frame] at hc
    rw [show ‖vertical (v-w)‖=‖v-w‖ by simp [vertical_apply,Prod.norm_def]] at hc
    exact hc
  refine ⟨M,hM,?_⟩
  intro V hV
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hmem hV)
  refine ⟨r/M,div_pos hr hM,?_⟩
  intro e z hz
  let Z := M * ‖z-frozen C p p.1.2 e‖
  have hz' : 0 ≤ Z := mul_nonneg hM.le (norm_nonneg _)
  have hu : closedBall p.1.2 Z ⊆ I ⁻¹' S ∩ V :=
    (closedBall_subset_closedBall ((lt_div_iff₀' hM).mp hz).le).trans hr'
  let J : (direct t e).NonlinearRightInverse :=
    ⟨undo t e,D,fun y => ((undo t e).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (hbound e) (norm_nonneg _)),exp_cancel_picture _⟩
  have hz₀ : z ∈ closedBall (frozen C p p.1.2 e) (((J.nnnorm:ℝ)⁻¹ - ε)*Z) := by
    rw [mem_closedBall,dist_eq_norm]
    change ‖_‖ ≤ ((D:ℝ)⁻¹-ε)*(((D:ℝ)⁻¹-ε)⁻¹*‖_‖)
    rw [mul_inv_cancel_left₀ hgap.ne']
  obtain ⟨y,hy,heq⟩ := (hA e).surjOn_closedBall_of_nonlinearRightInverse J hz'
    (hu.trans inter_subset_left) hz₀
  exact ⟨y,(hu hy).2,heq,by simpa only [mem_closedBall,dist_eq_norm] using hy⟩

end
end Metronome.Certified.HalfStep.Concrete
end

/- LiftedTracking -/
section
namespace Metronome.Certified.HalfStep.Concrete
open Set Metric Filter ReturnPower
open scoped Topology ContDiff
noncomputable section

variable {a : ℝ} {F : E → Curve E} {x : E} {R : ℝ}

def TracksCurve (a : ℝ) (f g : Curve E) (R : ℝ) : Prop :=
  ∀ e : Frame, ‖scaleState a μ (f e)-scaleState a μ (g e)‖≤R

opaque TracksCurve.mono {f g : Curve E} {S : ℝ}
    (h : TracksCurve a f g R) (hR : R ≤ S) : TracksCurve a f g S :=
  fun e => (h e).trans hR

/-- Invert fixed-time information once; transfer the Lipschitz estimate
simultaneously to the next section and both moving-time paths. -/
opaque PhysicalLift.track (h : PhysicalLift a F x)
    {f g : E→Curve E} {J : E→E} {W : E→Prop} {r : ℝ}
    (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g x) (hj : ContDiffAt ℝ 1 J x)
    (hw : ∀ᶠ y in 𝓝 x, W y) (hr : 0<r) :
    ∃ M δ : ℝ, 0<M ∧ 0<δ ∧
      ∀ (e : Frame) (z : E), ‖z-scaleState a μ (F x e)‖<δ →
        ∃ y : E, scaleState a μ (F y e)=z ∧ W y ∧ J y∈closedBall (J x) r ∧
          ‖J y-J x‖ ≤ M*‖z-scaleState a μ (F x e)‖ ∧
          TracksCurve a (f y) (f x) (M*‖z-scaleState a μ (F x e)‖) ∧
          TracksCurve a (g y) (g x) (M*‖z-scaleState a μ (F x e)‖) := by
  let G := fun y => (J y,f y,g y)
  have hG : ContDiffAt ℝ 1 G x := hj.prodMk (hf.prodMk hg)
  obtain ⟨N,S,hS,hL⟩ := (hG.hasStrictFDerivAt one_ne_zero).exists_lipschitzOnWith
  have hB : ∀ᶠ y in 𝓝 x, J y∈closedBall (J x) r :=
    hj.continuousAt.tendsto.eventually (eventually_mem_set.mpr (closedBall_mem_nhds _ hr))
  have hu : ∀ᶠ y in 𝓝 x, (W y ∧ J y∈closedBall (J x) r) ∧ y∈S :=
    (hw.and hB).and (eventually_mem_set.mpr hS)
  obtain ⟨K,hK,hK'⟩ := h
  obtain ⟨δ,hδ,hδ'⟩ := hK' _ hu
  let d := ‖physicalScalingL 7 a μ‖
  let B := max 1 d
  have hB1 : 1 ≤ B := le_max_left _ _
  have hN : 0 < (N:ℝ)+1 := by positivity
  let M := B * (((N:ℝ)+1)*K)
  refine ⟨M,δ,mul_pos (zero_lt_one.trans_le hB1) (mul_pos hN hK),hδ,?_⟩
  intro e z hz
  obtain ⟨y,⟨⟨hW,hb⟩,hs⟩,he,hy⟩ := hδ' e z hz
  let D := ‖z-scaleState a μ (F x e)‖
  let Q := ((N:ℝ)+1)*K*D
  have hq : ‖G y-G x‖ ≤ Q := by
    calc
      _ ≤ N*‖y-x‖ := by
        simpa only [dist_eq_norm] using hL.dist_le_mul y hs x (mem_of_mem_nhds hS)
      _ ≤ ((N:ℝ)+1)*(K*D) :=
        mul_le_mul (lt_add_one _).le hy (norm_nonneg _) hN.le
      _ = Q := by rw [← mul_assoc]
  have hq0 := (norm_nonneg _).trans hq
  have hj' : Q ≤ M * D := by
    rw [show M*D=B*Q by simp only [M,Q,mul_assoc]]
    exact le_mul_of_one_le_left hq0 hB1
  have hf' : d * Q ≤ M * D := by
    rw [show M*D=B*Q by simp only [M,Q,mul_assoc]]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hq0
  have hproj : ‖J y-J x‖ ≤ Q ∧ ‖f y-f x‖ ≤ Q ∧ ‖g y-g x‖ ≤ Q := by
    simpa only [G,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,max_le_iff] using hq
  exact ⟨y,he,hW,hb,hproj.1.trans hj',fun v =>
    (physical_bound a v hproj.2.1).trans hf', fun v =>
    (physical_bound a v hproj.2.2).trans hf'⟩

end
end Metronome.Certified.HalfStep.Concrete
end

/- AllPhases -/
section
namespace Metronome.Certified.HalfStep.Concrete
open Set Metric Filter ReturnPower
open scoped Topology ContDiff
noncomputable section

variable {X : E} {s : ℝ} {C : PushChart X} {D : WaitChart X s} {p w : Hit}
  {a : ℝ} {x : E}

/-- Each actual flight of a continued pair has a uniform fixed-duration
coordinate lift, including the two endpoints. -/
structure Lifted (C : PushChart X) (D : WaitChart X s) (p w : Hit)
    (a : ℝ) (x : E) : Prop extends PhysicalChart C D p w a x where
  liftP : PhysicalLift a (frozen C ((a,x),p (a,x))) x
  liftW : PhysicalLift a (frozen D (middle C p (a,x),w (middle C p (a,x)))) (midst C p (a,x))

opaque SignedChart.lifted (H : SignedChart C D p w) (h : AffineInput X s) :
    ∀ᶠ u in 𝓝 ((0:ℝ),X), LocalPair C D p w u.1 u.2 → Lifted C D p w u.1 u.2 := by
  have ht : Tendsto (middle C p) (𝓝 ((0:ℝ),X)) (𝓝 ((0:ℝ),Y X)) := by
    rw [← H.middle_center]; exact H.middle_smooth.continuousAt
  have h₁ : Tendsto (fun u => (u,p u)) (𝓝 ((0:ℝ),X)) (𝓝 (((0:ℝ),X),P)) := by
    rw [← H.push.center]; exact continuousAt_id.prodMk H.push.smooth.continuousAt
  have h₂ : Tendsto (fun u => (u,w u)) (𝓝 ((0:ℝ),Y X)) (𝓝 (((0:ℝ),Y X),s-P)) := by
    rw [← H.wait.center]; exact continuousAt_id.prodMk H.wait.smooth.continuousAt
  filter_upwards [H.physical_charts h,h₁.eventually (uniform_lift C),
    ht.eventually (h₂.eventually (uniform_lift D))] with u hu hp hw
  intro hl
  exact ⟨hu hl,hp.physical hl.positive,hw.physical hl.positive⟩

def EntryPush (C : PushChart X) (D : WaitChart X s) (p w : Hit) (a : ℝ) (x : E)
    (T r M δ : ℝ) := ∀ (e : Frame) (z : E), General.RightAdmissible (params X a) z pushModes →
    ‖z-phasePush C p a x e‖ < δ → ∃ t u y b v,
      PushEntry C D p w a x z T r (M * ‖z-phasePush C p a x e‖) t u y b v

def EntryWait (C : PushChart X) (D : WaitChart X s) (p w : Hit) (a : ℝ) (x : E)
    (T r M δ : ℝ) := ∀ (e : Frame) (z : E), General.RightAdmissible (params X a) z waitModes →
    ‖z-phaseWait C D p w a x e‖ < δ → ∃ u b v,
      WaitEntry C D p w a x z T r (M * ‖z-phaseWait C D p w a x e‖) u b v

opaque Lifted.push_entry (H : Lifted C D p w a x) {r T : ℝ} (hr : 0<r)
    (ht : p (a,x)+w (middle C p (a,x))<T) :
    ∃ B δ : ℝ, 0<δ ∧ ∀ M, B≤M → EntryPush C D p w a x T r M δ := by
  have hi : ContDiffAt ℝ 1 (fun y => (a,y)) x := contDiffAt_const.prodMk contDiffAt_id
  have hT := H.durationC1.comp (f:=fun y => (a,y)) x hi
  have hb : ∀ᶠ y in 𝓝 x, p (a,y)+w (middle C p (a,y))<T :=
    (hT.continuousAt.fst.add hT.continuousAt.snd).eventually_lt continuousAt_const ht
  have hf : ContDiffAt ℝ 1 (fun y => pushPath C p (a,y)) x :=
    (H.framesC1.comp (f:=fun y => (a,y)) x hi).fst
  have hg : ContDiffAt ℝ 1 (fun y => waitPath C D p w (a,y)) x :=
    (H.framesC1.comp (f:=fun y => (a,y)) x hi).snd
  have hj : ContDiffAt ℝ 1 (next C D p w a) x :=
    H.smooth.comp (f:=fun y => (a,y)) x hi
  obtain ⟨B,δ,_,hδ,h⟩ := H.liftP.track hf hg hj
    (H.rawPush.nearFixed.and (H.push_data.and hb)) hr
  refine ⟨B,δ,hδ,?_⟩
  intro M hM e z hz hu
  obtain ⟨v,hv,⟨hF,hG,ht'⟩,hball,he,hP,hW⟩ := h e z hu
  rw [H.fixed] at hball he
  have hm := mul_le_mul_of_nonneg_right hM (norm_nonneg (z-phasePush C p a x e))
  exact push_surgery H.toPhysicalChart e hz hv hF hG ht'.le hball
    (he.trans hm) (hP.mono hm) (hW.mono hm)

opaque Lifted.wait_entry (H : Lifted C D p w a x) {r T : ℝ} (hr : 0<r)
    (ht : w (middle C p (a,x))<T) :
    ∃ B δ : ℝ, 0<δ ∧ ∀ M, B≤M → EntryWait C D p w a x T r M δ := by
  let u := midst C p (a,x)
  have hi : ContDiffAt ℝ 1 (fun y => (a,y)) u := contDiffAt_const.prodMk contDiffAt_id
  have hb : ∀ᶠ y in 𝓝 u, w (a,y)<T :=
    (H.rawWait.timesC1.comp (f:=fun y => (a,y)) u hi).continuousAt.eventually_lt
      continuousAt_const ht
  have he : ∀ᶠ y in 𝓝 u, 0<y.2.1 0 :=
    continuousAt_const.eventually_lt (angle 0).continuous.continuousAt H.midst_pos
  have hf : ContDiffAt ℝ 1 (fun y => secondFrame D w (a,y)) u :=
    H.rawWait.frameC1.comp (f:=fun y => (a,y)) u hi
  have hj : ContDiffAt ℝ 1 (fun y => last D w (a,y)) u :=
    (signedShift 3).contDiff.contDiffAt.comp u
      (H.rawWait.impactC1.comp (f:=fun y => (a,y)) u hi)
  obtain ⟨B,δ,_,hδ,h⟩ := H.liftW.track hf hf hj
    (H.rawWait.nearFixed.and (H.rawWait.nearHit.and (he.and (H.waitHit.and hb)))) hr
  refine ⟨B,δ,hδ,?_⟩
  intro M hM e z hz hu
  obtain ⟨v,hv,⟨hF,hG,h₀,h₃,ht'⟩,hball,herr,_,hW⟩ := h e z hu
  have hfix : last D w (a,midst C p (a,x))=x := H.fixed
  change last D w (a,v) ∈ closedBall (last D w (a,midst C p (a,x))) r at hball
  change ‖last D w (a,v)-last D w (a,midst C p (a,x))‖ ≤ _ at herr
  rw [hfix] at hball herr
  have hm := mul_le_mul_of_nonneg_right hM (norm_nonneg (z-phaseWait C D p w a x e))
  exact wait_surgery H.toPhysicalChart e hz hv hF hG h₀ h₃ ht'.le hball
    (herr.trans hm) (hW.mono hm)

opaque Lifted.entrances (H : Lifted C D p w a x) : Entrances C D p w a x := by
  intro r hr
  obtain ⟨_,_,H₀⟩ := H.pair
  have ht : 0<p (a,x) := H₀.first.positive
  have hu : 0<w (middle C p (a,x)) := H₀.second.positive
  obtain ⟨T,hT⟩ := exists_gt (p (a,x)+w (middle C p (a,x)))
  obtain ⟨B,δ,hδ,hp⟩ := H.push_entry hr hT
  obtain ⟨B',δ',hδ',hw⟩ := H.wait_entry hr ((lt_add_of_pos_left _ ht).trans hT)
  let M := max 1 (max B B')
  refine ⟨T,M,min δ δ',(add_pos ht hu).trans hT,le_max_left _ _,lt_min hδ hδ',?_,?_⟩
  · intro e z hz hnear
    exact hp M ((le_max_left _ _).trans (le_max_right _ _)) e z hz
      (hnear.trans_le (min_le_left _ _))
  · intro e z hz hnear
    exact hw M ((le_max_right _ _).trans (le_max_right _ _)) e z hz
      (hnear.trans_le (min_le_right _ _))

opaque AffineInput.exists_entrances (h : AffineInput X s) :
    ∃ (C : PushChart X) (D : WaitChart X s) (p w : Hit) (a : ℝ) (x : E),
      LocalPair C D p w a x ∧ Entrances C D p w a x := by
  obtain ⟨C,D,p,w,H,z,hz,hd,he⟩ := h.local_pairs
  have ht : Tendsto (fun a => (a,z a)) (𝓝 (0:ℝ)) (𝓝 (0,X)) := by
    rw [← hz]; exact continuousAt_id.prodMk hd.continuousAt
  obtain ⟨a,ha,hL⟩ := (he.and ((ht.eventually (H.lifted h)).filter_mono
    nhdsWithin_le_nhds)).exists
  exact ⟨C,D,p,w,a,z a,ha,(hL ha).entrances⟩

end
end Metronome.Certified.HalfStep.Concrete
end

/- AffineMotion -/
section
namespace Metronome.Certified.HalfStep.Concrete

/-- A single, finite positive-feedback affine certificate suffices for
a primitive, operating, seven-cluster, locally exponentially attracting
motion of the unapproximated physical system. -/
opaque AffineInput.motion {X : E} {s : ℝ} (h : AffineInput X s) :
    NewClusterMotion := by
  obtain ⟨C,D,p,w,a,x,hL,hE⟩ := h.exists_entrances
  exact hL.motion hE

end Metronome.Certified.HalfStep.Concrete
end

/- Join16 -/
section
namespace Metronome.Certified.HalfStep.Concrete.Rows
noncomputable section

opaque certified_exps : Exps := by
  constructor
  · exact le_trans certFp12 (by norm_num [D])
  · exact le_trans certGp12 (by norm_num [D])

opaque assemble (h : Exps) : NewClusterMotion := by
  obtain ⟨X,s,hs,h0,hcl,hx,hy,hv⟩ := h.root
  have h₁ : P<s := lt_of_lt_of_le (by norm_num [P,lo,T,ε]) hs.1
  have h₂ : s-P≤281/1000 := le_trans (sub_le_sub hs.2 (le_refl P))
    (by norm_num [hi,T,ε,P])
  have h₃ : ‖X-Xseed‖≤10^(-8:ℤ) :=
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hx closeX).trans (by norm_num))
  have h₄ : ‖Y X-Yseed‖≤10^(-8:ℤ) :=
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hy closeY).trans (by norm_num))
  exact (AffineInput.mk' X s h₁ h₂ h0 h₃ h₄ hcl (return_power hy hv h.push (h.wait_all hs)) L_norm).motion

end
end Metronome.Certified.HalfStep.Concrete.Rows

namespace Candidate
open Metronome.Certified.HalfStep.Concrete.Rows
theorem solution : Metronome.NewClusterMotion := assemble certified_exps
end Candidate
end
