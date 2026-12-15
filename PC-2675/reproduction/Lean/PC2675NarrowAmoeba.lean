import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace PC2675Narrow
noncomputable section

/-- Local expression; the official definition is checked by definitional equality separately. -/
def blochCharacteristic (E : ℂ) (μx μy kx ky : ℝ) : ℂ :=
  (2 : ℂ) * Complex.cos ((kx : ℂ) - Complex.I * (μx : ℂ)) +
    Complex.I * Complex.cos ((ky : ℂ) - Complex.I * (μy : ℂ)) - E

def windingIntegral (f : ℝ → ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..(2 * Real.pi), deriv f x / f x

def amoebaSpectrum : Set ℂ :=
  {E | ¬ ∃ u v : ℝ,
    (∀ x y : ℝ, blochCharacteristic E u v x y ≠ 0) ∧
    windingIntegral (fun x => blochCharacteristic E u v x 0) = 0 ∧
    windingIntegral (fun y => blochCharacteristic E u v 0 y) = 0}

/-- The physical Bloch rectangle. -/
def blochRectangle : Set ℂ := {z | |z.re| ≤ 2 ∧ |z.im| ≤ 1}

/-- The oval parametrization is also valid with negative or zero semiaxes. -/
def oval (A B : ℝ) (t : ℝ) : ℂ :=
  (↑(A * Real.cos t) : ℂ) + (↑(B * Real.sin t) : ℂ) * Complex.I

theorem oval_re (A B t : ℝ) : (oval A B t).re = A * Real.cos t := by simp [oval, Complex.cos_ofReal_re]
theorem oval_im (A B t : ℝ) : (oval A B t).im = B * Real.sin t := by simp [oval, Complex.sin_ofReal_re]

theorem oval_continuous (A B : ℝ) : Continuous (oval A B) := by
  unfold oval
  fun_prop

theorem oval_deriv (A B t : ℝ) :
    HasDerivAt (oval A B)
      ((↑(-A * Real.sin t) : ℂ) + (↑(B * Real.cos t) : ℂ) * Complex.I) t := by
  unfold oval
  convert (((Real.hasDerivAt_cos t).const_mul A).ofReal_comp.add
      (((Real.hasDerivAt_sin t).const_mul B).ofReal_comp.mul_const Complex.I)) using 1 <;>
    first | rfl | (congr 1; ring)

theorem characteristic_ovals (E : ℂ) (u v x y : ℝ) :
    blochCharacteristic E u v x y =
      oval (2 * Real.cosh u) (2 * Real.sinh u) x +
        Complex.I * oval (Real.cosh v) (Real.sinh v) y - E := by
  have h (k μ : ℝ) : Complex.cos ((k : ℂ) - Complex.I * (μ : ℂ)) =
      oval (Real.cosh μ) (Real.sinh μ) k := by
    rw [mul_comm Complex.I, Complex.cos_sub, Complex.cos_mul_I, Complex.sin_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
    simp only [oval, Complex.ofReal_mul]
    ring
  unfold blochCharacteristic
  rw [h x u, h y v]
  simp only [oval, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

theorem winding_mul_left (f : ℝ → ℂ) (c : ℂ) (hc : c ≠ 0)
    (hf : Differentiable ℝ f) :
    windingIntegral (fun t => c * f t) = windingIntegral f := by
  unfold windingIntegral
  congr 1
  funext t
  rw [((hf t).hasDerivAt.const_mul c).deriv]
  exact mul_div_mul_left _ _ hc

/-- A reflected parametrization traverses the same loop in reverse; the log derivative cancels. -/
theorem winding_reflection_zero (f : ℝ → ℂ) (hf : Differentiable ℝ f)
    (href : ∀ t, f (2 * Real.pi - t) = f t) : windingIntegral f = 0 := by
  let g : ℝ → ℂ := fun t => deriv f t / f t
  have hder (t : ℝ) : deriv f (2 * Real.pi - t) = - deriv f t := by
    have hlin : HasDerivAt (fun s : ℝ => 2 * Real.pi - s) (-1) t := by
      convert (hasDerivAt_const t (2 * Real.pi)).sub (hasDerivAt_id t) using 1 <;>
        first | rfl | simp [Pi.sub_apply]
    have hd := ((hf (2 * Real.pi-t)).hasDerivAt.scomp t hlin)
    have hfun : f ∘ (fun s : ℝ => 2 * Real.pi-s) = f := funext href
    rw [hfun] at hd
    rw [hd.deriv]
    simp
  have hg : (fun t : ℝ => g (2 * Real.pi-t)) = fun t => -g t := by
    funext t
    simp [g, hder, href, neg_div]
  have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 2 * Real.pi) g (2 * Real.pi)
  rw [hg, intervalIntegral.integral_neg, sub_self, sub_zero] at h
  change (∫ t in (0 : ℝ)..(2 * Real.pi), g t) = 0
  calc
    (∫ t in (0 : ℝ)..(2 * Real.pi), g t) =
        (-(∫ t in (0 : ℝ)..(2 * Real.pi), g t) + (∫ t in (0 : ℝ)..(2 * Real.pi), g t)) / 2 := by
      rw [h]
      ring
    _ = 0 := by simp

theorem amoeba_subset_blochRectangle : amoebaSpectrum ⊆ blochRectangle := by
  intro E hE
  by_contra hR
  apply hE
  refine ⟨0, 0, ?_, ?_, ?_⟩
  · intro x y hxy
    apply hR
    rw [characteristic_ovals, Real.cosh_zero, Real.sinh_zero] at hxy
    have he := sub_eq_zero.mp hxy
    have hr := congrArg Complex.re he
    have hi := congrArg Complex.im he
    simp [oval, Complex.cos_ofReal_re] at hr hi
    change |E.re| ≤ 2 ∧ |E.im| ≤ 1
    rw [← hr, ← hi, abs_mul]
    norm_num
    exact ⟨by linarith [Real.abs_cos_le_one x], Real.abs_cos_le_one y⟩
  · apply winding_reflection_zero
    · simp only [characteristic_ovals, Real.cosh_zero, Real.sinh_zero]
      intro t
      exact (((oval_deriv (2*1) (2*0) t).add_const (Complex.I * oval 1 0 0)).sub_const E).differentiableAt
    · intro t
      simp [characteristic_ovals, oval, Real.cos_two_pi_sub, Real.sinh_zero]
  · apply winding_reflection_zero
    · simp only [characteristic_ovals, Real.cosh_zero, Real.sinh_zero]
      intro t
      exact ((((oval_deriv 1 0 t).const_mul Complex.I).const_add (oval (2*1) (2*0) 0)).sub_const E).differentiableAt
    · intro t
      simp [characteristic_ovals, oval, Real.cos_two_pi_sub, Real.sinh_zero]

/-- Interior points give nonzero winding by a definite sign of the imaginary log derivative. -/
theorem winding_oval_nonzero (A B : ℝ) (hA : A ≠ 0) (hB : B ≠ 0) (E : ℂ)
    (hinterior : (E.re / A)^2 + (E.im / B)^2 < 1)
    (hno : ∀ t : ℝ, oval A B t - E ≠ 0) :
    windingIntegral (fun t => oval A B t - E) ≠ 0 := by
  let f : ℝ → ℂ := fun t => oval A B t - E
  let df : ℝ → ℂ := fun t => (↑(-A * Real.sin t) : ℂ) + (↑(B * Real.cos t) : ℂ) * Complex.I
  let g : ℝ → ℝ := fun t => (df t / f t).im / (A * B)
  have hdf (t : ℝ) : deriv f t = df t := ((oval_deriv A B t).sub_const E).deriv
  have hc : Continuous (fun t => df t / f t) := by
    apply Continuous.div
    · unfold df
      fun_prop
    · exact (oval_continuous _ _).sub continuous_const
    · exact hno
  have hg : Continuous g := Complex.continuous_im.comp hc |>.div_const _
  have hgp (t : ℝ) : 0 < g t := by
    have hcs : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := by
      linarith [Real.sin_sq_add_cos_sq t]
    have hn : 0 < Complex.normSq (f t) := Complex.normSq_pos.mpr (hno t)
    have hdot : E.re / A * Real.cos t + E.im / B * Real.sin t < 1 := by
      let u := E.re / A
      let v := E.im / B
      change u * Real.cos t + v * Real.sin t < 1
      change u ^ 2 + v ^ 2 < 1 at hinterior
      have hsum : (u * Real.cos t + v * Real.sin t)^2 +
          (u * Real.sin t - v * Real.cos t)^2 = (u^2+v^2) * (Real.cos t^2+Real.sin t^2) := by ring
      rw [hcs, mul_one] at hsum
      nlinarith [sq_nonneg (u * Real.sin t - v * Real.cos t)]
    have heq : g t =
        (1 - (E.re / A * Real.cos t + E.im / B * Real.sin t)) / Complex.normSq (f t) := by
      simp only [g, Complex.div_im, f, df, Complex.add_im, Complex.add_re,
        Complex.ofReal_im, Complex.ofReal_re, Complex.mul_I_im, Complex.mul_I_re,
        neg_zero, add_zero, zero_add, Complex.sub_re, Complex.sub_im, oval_re, oval_im]
      have hN' : Complex.normSq (oval A B t-E) ≠ 0 := ne_of_gt hn
      field_simp [hA, hB, hN']
      linear_combination (A * B) * hcs
    rw [heq]
    exact div_pos (by linarith) hn
  intro hw
  have hi : (∫ t in (0 : ℝ)..(2*Real.pi), (df t / f t).im) = 0 := by
    have hh := Complex.imCLM.intervalIntegral_comp_comm
      (hc.intervalIntegrable (μ := volume) (0 : ℝ) (2*Real.pi))
    have hz : (∫ t in (0 : ℝ)..(2*Real.pi), df t / f t) = 0 := by
      simpa [windingIntegral, f, ← hdf] using hw
    simpa [hz] using hh
  have hpos : 0 < ∫ t in (0 : ℝ)..(2*Real.pi), g t :=
    intervalIntegral.integral_pos Real.two_pi_pos hg.continuousOn
      (fun t _ => (hgp t).le) ⟨0, ⟨le_rfl, Real.two_pi_pos.le⟩, hgp 0⟩
  exact (ne_of_gt hpos) (by simpa [g, intervalIntegral.integral_div, hi])

def ovalMetric (A B : ℝ) (E : ℂ) : ℝ := (E.re/A)^2+(E.im/B)^2

theorem oval_metric_one (A B : ℝ) (hA : A ≠ 0) (hB : B ≠ 0) (E : ℂ)
    (he : ovalMetric A B E = 1) : ∃ t : ℝ, oval A B t = E := by
  let z : ℂ := ⟨E.re/A, E.im/B⟩
  have hNorm : ‖z‖ = 1 := by
    have hsq : ‖z‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      change E.re/A*(E.re/A) + E.im/B*(E.im/B) = 1
      unfold ovalMetric at he
      nlinarith
    exact (sq_eq_sq₀ (norm_nonneg z) zero_le_one).mp (by simpa using hsq)
  have hp := Complex.norm_mul_cos_add_sin_mul_I z
  rw [hNorm, Complex.ofReal_one, one_mul, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hp
  have hr : Real.cos z.arg = E.re/A := by
    have hh := congrArg Complex.re hp
    simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
      Complex.ofReal_im, neg_zero, add_zero] using hh
  have hi : Real.sin z.arg = E.im/B := by
    have hh := congrArg Complex.im hp
    simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
      Complex.ofReal_re, zero_add] using hh
  refine ⟨z.arg, Complex.ext ?_ ?_⟩
  · rw [oval_re, hr]
    field_simp [hA]
  · rw [oval_im, hi]
    field_simp [hB]

theorem lt_one_at_zero (g : ℝ → ℝ) (hg : Continuous g) (hneq : ∀ t, g t ≠ 1)
    (w : ℝ) (hw : g w < 1) : g 0 < 1 := by
  by_contra hn
  have hs : 1 ∈ Icc (g w) (g 0) := ⟨hw.le, le_of_not_gt hn⟩
  obtain ⟨t, ht⟩ := intermediate_value_univ w 0 hg hs
  exact hneq t ht

/-- Full interior-and-boundary inclusion for the exact official model.
A point in the Bloch rectangle cannot be excluded by zero-winding shifts. -/
theorem blochRectangle_subset_amoeba : blochRectangle ⊆ amoebaSpectrum := by
  intro E hE
  intro hcomp
  rcases hcomp with ⟨u,v,hno,hx,hy⟩
  change |E.re| ≤ 2 ∧ |E.im| ≤ 1 at hE
  let A : ℝ := 2 * Real.cosh u
  let C : ℝ := 2 * Real.sinh u
  let B : ℝ := Real.cosh v
  let D : ℝ := Real.sinh v
  have ha : 2 ≤ A := by dsimp [A]; nlinarith [Real.one_le_cosh u]
  have hb : 1 ≤ B := Real.one_le_cosh v
  have ha0 : 0 < A := by linarith
  have hb0 : 0 < B := by linarith
  have hEr := abs_le.mp hE.1
  have hEi := abs_le.mp hE.2
  have hratio : -1 ≤ E.im/B ∧ E.im/B ≤ 1 := by
    constructor
    · apply (le_div_iff₀ hb0).2
      linarith [hEi.1]
    · apply (div_le_iff₀ hb0).2
      linarith [hEi.2]
  let y := if 0 ≤ D then Real.arccos (E.im/B) else -Real.arccos (E.im/B)
  have hycos : Real.cos y = E.im/B := by
    dsimp [y]
    split_ifs <;> simp [Real.cos_neg, Real.cos_arccos hratio.1 hratio.2]
  have hy0 : 0 ≤ D * Real.sin y := by
    have hp : 0 ≤ Real.sin (Real.arccos (E.im/B)) := by rw [Real.sin_arccos]; positivity
    by_cases h : 0 ≤ D
    · simpa [y,h] using mul_nonneg h hp
    · simp only [y, if_neg h, Real.sin_neg]
      exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge h) (neg_nonpos.mpr hp)
  let R : ℂ := E - Complex.I * oval B D y
  have hRr : R.re = E.re + D * Real.sin y := by
    simp only [R, Complex.sub_re, Complex.I_mul_re, oval_im, sub_neg_eq_add]
  have hRi : R.im = 0 := by
    simp only [R, Complex.sub_im, Complex.I_mul_im, oval_re, hycos]
    field_simp [hb0.ne'] <;> ring
  have hRlo : -A ≤ R.re := by
    rw [hRr]
    linarith [hEr.1]
  have hrewrite (x y : ℝ) : blochCharacteristic E u v x y =
      oval A C x + Complex.I * oval B D y - E := characteristic_ovals _ _ _ _ _
  rcases lt_trichotomy R.re A with hlt | heq | hgt
  · by_cases hc : C = 0
    · have hxratio : -1 ≤ R.re / A ∧ R.re/A ≤ 1 := by
        constructor
        · apply (le_div_iff₀ ha0).2
          linarith
        · apply (div_le_iff₀ ha0).2
          linarith
      let x := Real.arccos (R.re/A)
      have hxo : oval A C x = R := by
        apply Complex.ext
        · rw [oval_re, show Real.cos x = R.re/A from Real.cos_arccos hxratio.1 hxratio.2]
          field_simp [ha0.ne']
        · simp [oval_im, hc, hRi]
      apply hno x y
      rw [hrewrite, hxo]
      unfold R
      ring
    · let w : ℝ → ℂ := fun s => E - Complex.I * oval B D s
      let g : ℝ → ℝ := fun s => ovalMetric A C (w s)
      have hw : Continuous w :=
        continuous_const.sub (continuous_const.mul (oval_continuous B D))
      have hg : Continuous g :=
        (((Complex.continuous_re.comp hw).div_const A).pow 2).add
          (((Complex.continuous_im.comp hw).div_const C).pow 2)
      have hu : u ≠ 0 := by intro hh; apply hc; simp [C,hh]
      have ha' : 2 < A := by
        have hh : Real.cosh 0 < Real.cosh u := Real.cosh_lt_cosh.mpr (by simpa only [abs_zero] using abs_pos.mpr hu)
        rw [Real.cosh_zero] at hh
        change 2 < 2*Real.cosh u
        linarith only [hh]
      have habs : |R.re| < A := by
        apply abs_lt.mpr
        refine ⟨?_, hlt⟩
        rw [hRr]
        linarith [hEr.1]
      have hsmall : g y < 1 := by
        change (R.re/A)^2+(R.im/C)^2 < 1
        rw [hRi, zero_div, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, div_pow]
        refine (div_lt_iff₀ (pow_pos ha0 _)).2 ?_
        rw [one_mul]
        exact sq_lt_sq.mpr (by simpa [abs_of_pos ha0] using habs)
      have hneq (s : ℝ) : g s ≠ 1 := by
        intro hs
        obtain ⟨x,hx'⟩ := oval_metric_one A C ha0.ne' hc (w s) hs
        apply hno x s
        rw [hrewrite,hx']
        unfold w
        ring
      have hg0 : g 0 < 1 := lt_one_at_zero g hg hneq y hsmall
      have hfun : (fun x => oval A C x - w 0) =
          fun x => blochCharacteristic E u v x 0 := by
        funext x
        rw [hrewrite]
        unfold w
        ring
      have hnow (t : ℝ) : oval A C t - w 0 ≠ 0 := by
        rw [congrFun hfun t]
        exact hno t 0
      have hzero : windingIntegral (fun t => oval A C t - w 0) = 0 := by
        rw [hfun]
        exact hx
      exact winding_oval_nonzero A C ha0.ne' hc (w 0) hg0 hnow hzero
  · have hxo : oval A C 0 = R := by
      apply Complex.ext
      · rw [oval_re,Real.cos_zero,mul_one]
        exact heq.symm
      · simp [oval_im,hRi]
    apply hno 0 y
    rw [hrewrite,hxo]
    unfold R
    ring
  · have hright : 0 ≤ A-E.re := by linarith [hEr.2]
    have hstrict : A-E.re < D * Real.sin y := by
      rw [hRr] at hgt
      linarith
    have hd : D ≠ 0 := by
      intro hh
      rw [hh, zero_mul] at hstrict
      exact (not_lt_of_ge hright) hstrict
    let W : ℂ := -Complex.I * (E-oval A C 0)
    have hWre : W.re = E.im := by
      simp [W, neg_mul, Complex.I_mul_re, oval_im]
    have hWim : W.im = A-E.re := by
      simp [W, neg_mul, Complex.I_mul_im, oval_re, neg_sub]
    have hsmall : ovalMetric B D W < 1 := by
      unfold ovalMetric
      rw [hWre, hWim, ← hycos]
      have hs : ((A-E.re)/D)^2 < (Real.sin y)^2 := by
        rw [div_pow, div_lt_iff₀ (sq_pos_of_ne_zero hd)]
        have hs' : (A-E.re)^2 < (D * Real.sin y)^2 :=
          sq_lt_sq₀ hright hy0 |>.mpr hstrict
        nlinarith
      linarith [Real.sin_sq_add_cos_sq y]
    have hIfun : Complex.I * W = E-oval A C 0 := by
      unfold W
      rw [← mul_assoc, mul_neg, Complex.I_mul_I]
      simp
    have hfun : (fun s => Complex.I * (oval B D s - W)) =
        fun s => blochCharacteristic E u v 0 s := by
      funext s
      rw [hrewrite, mul_sub, hIfun]
      ring
    have hnow (s : ℝ) : oval B D s - W ≠ 0 := by
      intro hs
      apply hno 0 s
      rw [← congrFun hfun s, hs, mul_zero]
    have hdif : Differentiable ℝ (fun s => oval B D s - W) :=
      fun s => ((oval_deriv B D s).sub_const W).differentiableAt
    have hy0' : windingIntegral (fun s => Complex.I * (oval B D s - W)) = 0 := by
      rw [hfun]
      exact hy
    have hw0 : windingIntegral (fun s => oval B D s - W) = 0 :=
      (winding_mul_left _ _ Complex.I_ne_zero hdif).symm.trans hy0'
    exact winding_oval_nonzero B D hb0.ne' hd W hsmall hnow hw0

/-- Both sides use the exact official winding-integral convention. -/
theorem amoeba_eq_blochRectangle : amoebaSpectrum = blochRectangle :=
  Subset.antisymm amoeba_subset_blochRectangle blochRectangle_subset_amoeba

end
end PC2675Narrow
