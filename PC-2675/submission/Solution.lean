import Mathlib

open Filter MeasureTheory
open scoped ENNReal Topology

namespace PC002675

noncomputable section

abbrev Site := ℤ × ℤ
abbrev Disorder := Site → ℝ

/-- A scaled rectangle whose two cuts have slopes +1 and -1. -/
def domain (a b L : ℕ) : Finset Site :=
  let radius : ℤ := ((a + b) * L : ℕ)
  let bounds := Finset.Icc (-radius) radius
  (bounds.product bounds).filter fun p =>
    |p.1 + p.2| ≤ (a * L : ℕ) ∧ |p.1 - p.2| ≤ (b * L : ℕ)

abbrev VolumeSite (a b L : ℕ) := ↥(domain a b L)

instance (a b L : ℕ) : Nonempty (VolumeSite a b L) :=
  ⟨⟨(0, 0), by simp [domain, add_nonneg, mul_nonneg]⟩⟩

/-- The normalized Lebesgue law on [-1,1] before multiplication by δ. -/
def unitUniform : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • volume.restrict (Set.Icc (-1 : ℝ) 1)

instance : IsProbabilityMeasure unitUniform := by
  constructor
  rw [unitUniform, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

def disorderLaw : Measure Disorder :=
  Measure.infinitePi fun _ : Site => unitUniform

instance : IsProbabilityMeasure disorderLaw := by
  unfold disorderLaw
  infer_instance

def hopping (p q : Site) : ℂ :=
  if |p.1 - q.1| = 1 ∧ p.2 = q.2 then 1
  else if p.1 = q.1 ∧ |p.2 - q.2| = 1 then Complex.I / 2
  else 0

/-- Open boundaries retain only matrix entries joining sites in the finite domain. -/
def finiteHamiltonian (a b L : ℕ) (δ : ℝ) (ω : Disorder) :
    Matrix (VolumeSite a b L) (VolumeSite a b L) ℂ :=
  Matrix.of (fun (p q : VolumeSite a b L) => hopping p.val q.val) +
    Matrix.diagonal (fun p => ((δ * ω p.val : ℝ) : ℂ))

lemma sum_dirac_univ (roots : Multiset ℂ) :
    ((roots.map Measure.dirac).sum : Measure ℂ) Set.univ = (roots.card : ℝ≥0∞) := by
  induction roots using Multiset.induction_on with
  | empty => simp
  | cons z roots ih =>
    simp [Measure.add_apply, ih, Nat.cast_add]
    exact add_comm 1 _

/-- Each root of the characteristic polynomial is counted with its algebraic multiplicity. -/
def spectralMeasure {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : Matrix ι ι ℂ) : ProbabilityMeasure ℂ :=
  ⟨(Fintype.card ι : ℝ≥0∞)⁻¹ • (M.charpoly.roots.map Measure.dirac).sum, by
    constructor
    rw [Measure.smul_apply, smul_eq_mul, sum_dirac_univ]
    have hs : M.charpoly.Splits := IsAlgClosed.splits _
    rw [← hs.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim]
    exact ENNReal.inv_mul_cancel (by simp [Fintype.card_ne_zero]) (by simp)⟩

/-- The one-band determinant at k - iμ, with angles measured in radians. -/
def blochCharacteristic (E : ℂ) (μx μy kx ky : ℝ) : ℂ :=
  2 * Complex.cos ((kx : ℂ) - Complex.I * (μx : ℂ)) +
    Complex.I * Complex.cos ((ky : ℂ) - Complex.I * (μy : ℂ)) - E

def windingIntegral (f : ℝ → ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..(2 * Real.pi), deriv f t / f t

/-- An energy is in the Amoeba spectrum when it has no zero-winding complementary component. -/
def amoebaSpectrum : Set ℂ :=
  {E | ¬ ∃ μx μy : ℝ,
    (∀ kx ky : ℝ, blochCharacteristic E μx μy kx ky ≠ 0) ∧
    windingIntegral (fun kx => blochCharacteristic E μx μy kx 0) = 0 ∧
    windingIntegral (fun ky => blochCharacteristic E μx μy 0 ky) = 0}

end

end PC002675


/- Verified construction module PC2675DetCoefficient. -/
section PC2675Part1
open Matrix

namespace PC2675Deletion
section Algebra

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Replace one scalar on the diagonal, preserving every off-diagonal entry. -/
def replaceDiagonalEntry (M : Matrix (Fin (n+1)) (Fin (n+1)) R) (i : Fin (n+1)) (x : R) :
    Matrix (Fin (n+1)) (Fin (n+1)) R :=
  M.updateRow i (Function.update (M i) i x)

/-- The coefficient of an on-site variable is exactly the complementary principal minor. -/
theorem det_replaceDiagonalEntry
    (M : Matrix (Fin (n+1)) (Fin (n+1)) R) (i : Fin (n+1)) (x : R) :
    (replaceDiagonalEntry M i x).det =
      (replaceDiagonalEntry M i 0).det + x * (M.submatrix i.succAbove i.succAbove).det := by
  unfold replaceDiagonalEntry
  let e : Fin (n+1) → R := fun j => if j = i then 1 else 0
  have hrow : Function.update (M i) i x = Function.update (M i) i 0 + x • e := by
    funext j
    by_cases h : j = i
    · subst j
      simp [e]
    · simp [e, h]
  rw [hrow, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
  congr 1
  have hminor : (M.updateRow i e).submatrix i.succAbove i.succAbove =
      M.submatrix i.succAbove i.succAbove := by
    ext a b
    simp [Matrix.submatrix_apply, Matrix.updateRow_ne (i.succAbove_ne a)]
  rw [Matrix.det_succ_row (M.updateRow i e) i, Finset.sum_eq_single i]
  · have hev : (-1 : R)^((i:ℕ)+(i:ℕ)) = 1 := by
      rw [← two_mul, pow_mul]
      simp
    simp [hev, e, hminor]
  · intro j _ hj
    simp [e, hj]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

theorem replaceDiagonalEntry_eq_ofFun (M : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (i : Fin (n+1)) (x : R) (u v : Fin (n+1)) :
    replaceDiagonalEntry M i x u v = if u = i ∧ v = i then x else M u v := by
  by_cases hu : u = i
  · subst u
    by_cases hv : v = i <;> simp [replaceDiagonalEntry, hv]
  · simp [replaceDiagonalEntry, hu, Matrix.updateRow_ne hu]

/-- Adding a diagonal vector commutes with deleting the distinguished site. -/
theorem minor_add_diagonal_insert (M : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (i : Fin (n+1)) (x : R) (q : Fin n → R) :
    (M + Matrix.diagonal (i.insertNth x q)).submatrix i.succAbove i.succAbove =
      M.submatrix i.succAbove i.succAbove + Matrix.diagonal q := by
  ext a b
  change M (i.succAbove a) (i.succAbove b) +
    Matrix.diagonal (i.insertNth x q) (i.succAbove a) (i.succAbove b) =
      M (i.succAbove a) (i.succAbove b) + Matrix.diagonal q a b
  by_cases h : a = b
  · subst b
    simp
  · have h' : i.succAbove a ≠ i.succAbove b := fun h' => h (Fin.succAbove_right_injective h')
    simp [Matrix.diagonal_apply_ne, h, h']

/-- On the true diagonal-addition model, varying one noise coordinate has linear coefficient
given by the disordered matrix on the complement, not by the clean complement. -/
theorem det_add_diagonal_insert (M : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (i : Fin (n+1)) (x : R) (q : Fin n → R) :
    (M + Matrix.diagonal (i.insertNth x q)).det =
      (M + Matrix.diagonal (i.insertNth 0 q)).det +
      x * (M.submatrix i.succAbove i.succAbove + Matrix.diagonal q).det := by
  let M₀ := M + Matrix.diagonal (i.insertNth 0 q)
  have hrep (y : R) :
      replaceDiagonalEntry M₀ i (M i i + y) = M + Matrix.diagonal (i.insertNth y q) := by
    ext u v
    rw [replaceDiagonalEntry_eq_ofFun]
    by_cases hu : u = i
    · subst u
      by_cases hv : v = i
      · subst v
        simp
      · simp [hv, Ne.symm hv, M₀, Matrix.diagonal_apply_ne]
    · by_cases huv : u = v
      · subst v
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hu
        simp [M₀, i.succAbove_ne j]
      · simp [hu, huv, M₀, Matrix.diagonal_apply_ne]
  have hminor := minor_add_diagonal_insert M i 0 q
  have h₁ := det_replaceDiagonalEntry M₀ i (M i i + x)
  have h₀ := det_replaceDiagonalEntry M₀ i (M i i + 0)
  rw [hrep, hminor, add_mul] at h₁
  rw [hrep, hminor, add_zero] at h₀
  rw [h₁, h₀, add_assoc]
end Algebra

end PC2675Deletion
end PC2675Part1

/- Verified construction module PC2675AveragingAlgebra. -/
section PC2675Part2
namespace PC2675Averaging

private theorem mul_log_tangent (x : ℝ) (hx : 0 ≤ x) : x-1 ≤ x*Real.log x := by
  by_cases h : x=0
  · simp [h]
  · have hp : 0 < x := lt_of_le_of_ne hx (Ne.symm h)
    calc
      x-1 = x*(1-x⁻¹) := by field_simp [h] <;> ring
      _ ≤ x*Real.log x := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hp) hx

private theorem mul_log_gap_two (x : ℝ) (hx : 0 ≤ x) :
    x*Real.log x ≤ (x+2)*Real.log (x+2) := by
  have hxp : 1 ≤ x+2 := by linarith
  have hr := Real.log_nonneg hxp
  by_cases h : 1 ≤ x
  · have hpos : 0 < x := by linarith
    calc
      x*Real.log x ≤ x*Real.log (x+2) :=
        mul_le_mul_of_nonneg_left (Real.log_le_log hpos (by linarith)) hx
      _ ≤ (x+2)*Real.log (x+2) := mul_le_mul_of_nonneg_right (by linarith) hr
  · have hh : x ≤ 1 := (lt_of_not_ge h).le
    exact (mul_nonpos_of_nonneg_of_nonpos hx (Real.log_nonpos hx hh)).trans
      (mul_nonneg (by linarith) hr)

/-- The endpoint term in the exact integral of log |x-a| on [-1,1] never
    lowers the integral below -2, for every possible real root a. -/
theorem endpoint_log_difference_nonnegative (a : ℝ) :
    0 ≤ (1-a)*Real.log (1-a) - (-1-a)*Real.log (-1-a) := by
  by_cases hm : -1 ≤ a ∧ a ≤ 1
  · have h₁ := mul_log_tangent (1-a) (by linarith [hm.2])
    have h₂ := mul_log_tangent (1+a) (by linarith [hm.1])
    have he : (-1-a)*Real.log (-1-a) = -(1+a)*Real.log (1+a) := by
      rw [show -1-a=-(1+a) by ring, Real.log_neg_eq_log]
    rw [he, neg_mul, sub_neg_eq_add]
    linarith
  · by_cases ha : 1 ≤ a
    · rw [show 1-a = -(a-1) by ring, show -1-a = -(a+1) by ring,
        Real.log_neg_eq_log (a-1), Real.log_neg_eq_log (a+1)]
      have h := mul_log_gap_two (a-1) (by linarith)
      rw [show a-1+2=a+1 by ring] at h
      rw [neg_mul, neg_mul]
      linarith
    · have ha' : a ≤ -1 := by
        by_contra hn
        exact hm ⟨(lt_of_not_ge hn).le, (lt_of_not_ge ha).le⟩
      have h := mul_log_gap_two (-1-a) (by linarith)
      rw [show -1-a+2=1-a by ring] at h
      linarith

end PC2675Averaging
end PC2675Part2

/- Verified construction module PC2675RootReal. -/
section PC2675Part3
open MeasureTheory

namespace PC2675Averaging

/-- The integral of the logarithmic potential of a real root over the normalized disorder box
before dividing by its length. The logarithm's value at the isolated root is immaterial. -/
theorem real_uniform_log_lower (z : ℝ) :
    -2 ≤ ∫ x in (-1 : ℝ)..1, Real.log (x-z) := by
  rw [intervalIntegral.integral_comp_sub_right, integral_log]
  linarith only [endpoint_log_difference_nonnegative z]

theorem shifted_real_log_integrable (z : ℝ) :
    IntervalIntegrable (fun x => Real.log (x-z)) volume (-1) 1 := by
  have h : IntervalIntegrable Real.log volume (-1-z) (1-z) :=
    intervalIntegral.intervalIntegrable_log'
  simpa only [sub_add_cancel] using h.comp_sub_right z

end PC2675Averaging
end PC2675Part3

/- Verified construction module PC2675LogAveraging. -/
section PC2675Part4
open Filter MeasureTheory Set
open scoped ENNReal

namespace PC2675Averaging
noncomputable section

/-- Definitionally the same measure as the frozen PC-2675 one-site law. -/
def uniformReal : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • volume.restrict (Icc (-1 : ℝ) 1)

instance : IsProbabilityMeasure uniformReal := by
  constructor
  rw [uniformReal, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

instance : NullSingletonClass uniformReal := by
  constructor
  intro x
  rw [uniformReal, Measure.smul_apply, smul_eq_mul]
  simp

theorem uniformReal_ae_mem : ∀ᵐ x ∂uniformReal, x ∈ Icc (-1 : ℝ) 1 :=
  Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _

theorem integral_uniformReal (f : ℝ → ℝ) :
    (∫ x, f x ∂uniformReal) = (∫ x in (-1 : ℝ)..1, f x) / 2 := by
  rw [uniformReal, integral_smul_measure, integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  norm_num [ENNReal.toReal_inv, smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem integrable_uniformReal_of_intervalIntegrable {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-1) 1) : Integrable f uniformReal := by
  have hIcc := (intervalIntegrable_iff_integrableOn_Icc_of_le
    (by norm_num : (-1 : ℝ) ≤ 1)).mp hf
  exact hIcc.smul_measure (by simp)

theorem complex_log_distance_integrable (z : ℂ) :
    IntervalIntegrable (fun x : ℝ => Real.log ‖(x : ℂ)-z‖) volume (-1) 1 := by
  by_cases hz : z.im=0
  · have hRe : z=(z.re:ℂ) := Complex.ext (by simp) (by simpa using hz)
    have hx (x : ℝ) : Real.log ‖(x : ℂ)-z‖ = Real.log (x-z.re) := by
      conv_lhs => rw [hRe]
      simp only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Real.log_abs]
    simpa only [hx] using shifted_real_log_integrable z.re
  · apply Continuous.intervalIntegrable
    apply Continuous.log
    · fun_prop
    · intro x h
      have hh : (x : ℂ)-z=0 := norm_eq_zero.mp h
      exact hz (by simpa using (congrArg Complex.im (sub_eq_zero.mp hh)).symm)

theorem complex_root_ne_zero_ae (μ : Measure ℝ) [NullSingletonClass μ] (z : ℂ) :
    ∀ᵐ x : ℝ ∂μ, (x : ℂ)-z ≠ 0 := by
  filter_upwards [μ.ae_ne z.re] with x hx
  intro h
  exact hx (by simpa using congrArg Complex.re (sub_eq_zero.mp h))

/-- Projecting a complex root to the real axis can only decrease its logarithmic average. -/
theorem complex_uniform_log_lower (z : ℂ) :
    -2 ≤ ∫ x in (-1 : ℝ)..1, Real.log ‖(x : ℂ)-z‖ := by
  refine (real_uniform_log_lower z.re).trans
    (intervalIntegral.integral_mono_ae (by norm_num)
      (shifted_real_log_integrable z.re) (complex_log_distance_integrable z) ?_)
  filter_upwards [((volume : Measure ℝ).ae_ne z.re)] with x hx
  change Real.log (x-z.re) ≤ Real.log ‖(x:ℂ)-z‖
  rw [← Real.log_abs (x-z.re)]
  apply Real.log_le_log (abs_pos.mpr (sub_ne_zero.mpr hx))
  simpa only [Complex.sub_re, Complex.ofReal_re] using Complex.abs_re_le_norm ((x:ℂ)-z)

private theorem affine_log_eq_ae (c z : ℂ) (hc : c ≠ 0) :
    (fun x : ℝ => Real.log ‖c*((x : ℂ)-z)‖) =ᵐ[volume]
      (fun x => Real.log ‖c‖ + Real.log ‖(x : ℂ)-z‖) := by
  filter_upwards [complex_root_ne_zero_ae volume z] with x hx
  exact (congrArg Real.log (norm_mul c ((x:ℂ)-z))).trans
    (Real.log_mul (norm_ne_zero_iff.mpr hc) (norm_ne_zero_iff.mpr hx))

theorem complex_affine_uniform_log_integrable (c z : ℂ) (hc : c ≠ 0) :
    Integrable (fun x : ℝ => Real.log ‖c*((x : ℂ)-z)‖) uniformReal := by
  apply integrable_uniformReal_of_intervalIntegrable
  exact (intervalIntegrable_const.add (complex_log_distance_integrable z)).congr_ae
    (ae_restrict_of_ae (affine_log_eq_ae c z hc).symm)

/-- Averaging the onsite fluctuation loses at most one from the logarithm of its slope. -/
theorem complex_affine_uniform_log_lower (c z : ℂ) (hc : c ≠ 0) :
    Real.log ‖c‖ - 1 ≤ ∫ x : ℝ, Real.log ‖c*((x : ℂ)-z)‖ ∂uniformReal := by
  have heq : ∀ᵐ x : ℝ ∂volume, x ∈ uIoc (-1 : ℝ) 1 →
      Real.log ‖c*((x : ℂ)-z)‖ = Real.log ‖c‖ + Real.log ‖(x:ℂ)-z‖ :=
    (affine_log_eq_ae c z hc).mono fun _ hx _ => hx
  rw [integral_uniformReal, intervalIntegral.integral_congr_ae heq,
      intervalIntegral.integral_add intervalIntegrable_const (complex_log_distance_integrable z),
      intervalIntegral.integral_const]
  norm_num [smul_eq_mul]
  linarith only [complex_uniform_log_lower z]


end
end PC2675Averaging
end PC2675Part4

/- Verified construction module PC2675FiniteStep. -/
section PC2675Part5
open Filter MeasureTheory Matrix
open PC2675Averaging

namespace PC2675Deletion
noncomputable section

/-- Finite random matrix obtained by adding the real onsite perturbation required by the problem.
The deterministic matrix may include the spectral shift `-E • 1`. -/
def noiseMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (δ : ℝ) (v : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  M + Matrix.diagonal (fun i => ((δ*v i : ℝ) : ℂ))

theorem noise_insert_det {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (i : Fin (n+1)) (δ : ℝ) (v : Fin n → ℝ) (x : ℝ) :
    (noiseMatrix M δ (i.insertNth x v)).det =
    (noiseMatrix M δ (i.insertNth 0 v)).det +
      (δ : ℂ) * (x : ℂ) * (noiseMatrix (M.submatrix i.succAbove i.succAbove) δ v).det := by
  have hmap (t : ℝ) : (fun j => ((δ*i.insertNth (α := fun _ => ℝ) t v j : ℝ) : ℂ)) =
      i.insertNth (α := fun _ => ℂ) ((δ*t : ℝ) : ℂ) (fun j => ((δ*v j : ℝ) : ℂ)) := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h
      simp
  unfold noiseMatrix
  rw [hmap x, hmap 0]
  simpa only [mul_zero, Complex.ofReal_zero, Complex.ofReal_mul] using
    det_add_diagonal_insert M i ((δ*x : ℝ) : ℂ) (fun j => ((δ*v j : ℝ) : ℂ))

/-- Single-site conditioning for a disordered finite Hamiltonian. Nonvanishing of the sampled
minor is later obtained by simultaneous induction, rather than assumed for the infinite-volume law. -/
theorem noise_single_site {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (i : Fin (n+1)) (δ : ℝ) (hδ : 0 < δ) (v : Fin n → ℝ)
    (hminor : (noiseMatrix (M.submatrix i.succAbove i.succAbove) δ v).det ≠ 0) :
    let a := (noiseMatrix (M.submatrix i.succAbove i.succAbove) δ v).det
    let D := fun t : ℝ => (noiseMatrix M δ (i.insertNth t v)).det
    (∀ᵐ t ∂uniformReal, D t ≠ 0) ∧
      Integrable (fun t => Real.log ‖D t‖) uniformReal ∧
      Real.log ‖a‖ + Real.log δ - 1 ≤ ∫ t, Real.log ‖D t‖ ∂uniformReal := by
  let a := (noiseMatrix (M.submatrix i.succAbove i.succAbove) δ v).det
  let b := (noiseMatrix M δ (i.insertNth 0 v)).det
  let c := (δ : ℂ)*a
  let z := -b/c
  change (∀ᵐ t ∂uniformReal, (noiseMatrix M δ (i.insertNth t v)).det ≠ 0) ∧
    Integrable (fun t => Real.log ‖(noiseMatrix M δ (i.insertNth t v)).det‖) uniformReal ∧
    Real.log ‖a‖ + Real.log δ - 1 ≤
      ∫ t, Real.log ‖(noiseMatrix M δ (i.insertNth t v)).det‖ ∂uniformReal
  have hδC : (δ:ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hc : c ≠ 0 := mul_ne_zero hδC hminor
  have hpoly (t : ℝ) : (noiseMatrix M δ (i.insertNth t v)).det = c*((t:ℂ)-z) := by
    rw [noise_insert_det]
    change b + (δ:ℂ)*(t:ℂ)*a = c*((t:ℂ)-z)
    rw [show (δ:ℂ)*(t:ℂ)*a = c*(t:ℂ) by dsimp [c]; ring]
    dsimp only [z]
    field_simp [hc] <;> ring
  simp_rw [hpoly]
  refine ⟨(complex_root_ne_zero_ae uniformReal z).mono fun _ h => mul_ne_zero hc h,
    complex_affine_uniform_log_integrable c z hc, ?_⟩
  have hnorm : Real.log ‖c‖ = Real.log ‖a‖ + Real.log δ := by
    rw [show c = (δ:ℂ)*a from rfl, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hδ, Real.log_mul hδ.ne' (norm_ne_zero_iff.mpr hminor), add_comm]
  simpa only [hnorm] using complex_affine_uniform_log_lower c z hc

end
end PC2675Deletion
end PC2675Part5

/- Verified construction module PC2675BoundedFubini. -/
section PC2675Part6
open MeasureTheory Filter

namespace PC2675Deletion

/-- A log determinant is globally bounded above on a compact noise box, even near zeros.
Hence integrability of a lower bound for its conditional mean, together with integrability on
almost every fibre, suffices for integrability under the full product law. -/
theorem integrable_and_lower_of_conditional_lower {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    {f : X × Y → ℝ} {g : X → ℝ} {C : ℝ}
    (hf : Measurable f)
    (hfibre : ∀ᵐ x ∂μ, Integrable (fun y => f (x,y)) ν)
    (hupper : ∀ᵐ p ∂μ.prod ν, f p ≤ C)
    (hg : Integrable g μ)
    (hlower : ∀ᵐ x ∂μ, g x ≤ ∫ y, f (x,y) ∂ν) :
    Integrable f (μ.prod ν) ∧ (∫ x, g x ∂μ) ≤ ∫ p, f p ∂μ.prod ν := by
  let K := max C 0
  have hK : 0 ≤ K := le_max_right _ _
  have hCK : C ≤ K := le_max_left _ _
  have hout : Integrable (fun x => 2*K - g x) μ := (integrable_const _).sub hg
  have hnorm : Integrable (fun x => ∫ y, ‖f (x,y)‖ ∂ν) μ := by
    refine hout.mono_nonneg hf.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (ae_of_all μ fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
    filter_upwards [hfibre, Measure.ae_ae_of_ae_prod hupper, hlower] with x hfi hup hlow
    have h₂ : Integrable (fun y => 2*K-f (x,y)) ν := (integrable_const _).sub hfi
    calc
      (∫ y, ‖f (x,y)‖ ∂ν) ≤ ∫ y, 2*K-f (x,y) ∂ν := by
        apply integral_mono_ae hfi.norm h₂
        filter_upwards [hup] with y hy
        rw [Real.norm_eq_abs]
        refine abs_le.mpr ⟨?_, ?_⟩
        · linarith only [hK]
        · linarith only [hy, hCK]
      _ = 2*K - ∫ y, f (x,y) ∂ν := by
        rw [integral_sub (integrable_const _) hfi]
        simp
      _ ≤ 2*K - g x := sub_le_sub_left hlow _
  have hF : Integrable f (μ.prod ν) :=
    (integrable_prod_iff hf.aestronglyMeasurable).mpr ⟨hfibre, hnorm⟩
  refine ⟨hF, ?_⟩
  rw [integral_prod f hF]
  exact integral_mono_ae hg hF.integral_prod_left hlower

end PC2675Deletion
end PC2675Part6

/- Verified construction module PC2675FiniteProduct. -/
section PC2675Part7
open Filter MeasureTheory Matrix Set
open PC2675Averaging

namespace PC2675Deletion
noncomputable section

def productOnsites (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ => uniformReal

instance (n : ℕ) : IsProbabilityMeasure (productOnsites n) := by
  unfold productOnsites
  infer_instance

def logNoiseDet {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (δ : ℝ) (v : Fin n → ℝ) : ℝ :=
  Real.log ‖(noiseMatrix M δ v).det‖

theorem continuous_noiseDet {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (δ : ℝ) :
    Continuous fun v => (noiseMatrix M δ v).det := by
  have hv : Continuous (fun v : Fin n → ℝ => fun i => ((δ*v i : ℝ) : ℂ)) :=
    continuous_pi fun i => Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_apply i))
  unfold noiseMatrix
  exact (continuous_const.add hv.matrix_diagonal).matrix_det

theorem measurable_logNoiseDet {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (δ : ℝ) :
    Measurable (logNoiseDet M δ) :=
  Real.measurable_log.comp (continuous_noiseDet M δ).norm.measurable

theorem productOnsites_ae_support {n : ℕ} :
    ∀ᵐ v ∂productOnsites n, v ∈ Set.pi Set.univ (fun _ => Icc (-1 : ℝ) 1) := by
  change ∀ᵐ v ∂productOnsites n, ∀ i ∈ Set.univ, v i ∈ Icc (-1 : ℝ) 1
  simp only [Set.mem_univ, true_implies, ae_all_iff]
  intro i
  exact (measurePreserving_eval (fun _ : Fin n => uniformReal) i).quasiMeasurePreserving.ae
    uniformReal_ae_mem

/-- Only the upper bound is needed for the Fubini induction: the lower singularity is
controlled by exact one-coordinate averaging. -/
theorem logNoiseDet_ae_bounded_above {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (δ : ℝ) :
    ∃ C : ℝ, ∀ᵐ v ∂productOnsites n, logNoiseDet M δ v ≤ C := by
  have hc : IsCompact (Set.pi Set.univ (fun _ : Fin n => Icc (-1 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨K, hK⟩ := hc.exists_bound_of_continuousOn (continuous_noiseDet M δ).continuousOn
  refine ⟨Real.log (max K 1), ?_⟩
  filter_upwards [productOnsites_ae_support (n := n)] with v hv
  change Real.log ‖(noiseMatrix M δ v).det‖ ≤ Real.log (max K 1)
  by_cases hz : (noiseMatrix M δ v).det = 0
  · simpa [hz] using Real.log_nonneg (le_max_right K 1)
  · exact Real.log_le_log (norm_pos_iff.mpr hz) ((hK _ hv).trans (le_max_left _ _))

/-- Store the complementary sample first, then the selected onsite value,
so that the Fubini inner integral is over the selected site. -/
def insertOnsite {n : ℕ} (i : Fin (n+1)) :
    ((Fin n → ℝ) × ℝ) ≃ᵐ (Fin (n+1) → ℝ) :=
  (MeasurableEquiv.prodComm : ((Fin n → ℝ) × ℝ) ≃ᵐ (ℝ × (Fin n → ℝ))).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm

@[simp] theorem insertOnsite_apply {n : ℕ} (i : Fin (n+1)) (v : (Fin n → ℝ) × ℝ) :
    insertOnsite i v = i.insertNth v.2 v.1 := rfl

theorem insertOnsite_measurePreserving {n : ℕ} (i : Fin (n+1)) :
    MeasurePreserving (insertOnsite i) ((productOnsites n).prod uniformReal)
      (productOnsites (n+1)) := by
  exact (MeasurePreserving.symm
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i)
    (measurePreserving_piFinSuccAbove (fun _ => uniformReal) i)).comp Measure.measurePreserving_swap

/-- Simultaneous induction step. Its only hypotheses about the minor are the two properties
established by the identical induction in the smaller dimension. -/
theorem noise_product_step {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (i : Fin (n+1)) (δ : ℝ) (hδ : 0 < δ)
    (hminor : ∀ᵐ v ∂productOnsites n,
      (noiseMatrix (M.submatrix i.succAbove i.succAbove) δ v).det ≠ 0)
    (hminI : Integrable (logNoiseDet (M.submatrix i.succAbove i.succAbove) δ) (productOnsites n)) :
    (∀ᵐ v ∂productOnsites (n+1), (noiseMatrix M δ v).det ≠ 0) ∧
      Integrable (logNoiseDet M δ) (productOnsites (n+1)) ∧
      (∫ v, logNoiseDet (M.submatrix i.succAbove i.succAbove) δ v ∂productOnsites n) +
        Real.log δ - 1 ≤ ∫ v, logNoiseDet M δ v ∂productOnsites (n+1) := by
  let μ := productOnsites n
  let e := insertOnsite i
  let N := M.submatrix i.succAbove i.succAbove
  let f : (Fin n → ℝ) × ℝ → ℝ := logNoiseDet M δ ∘ e
  let g : (Fin n → ℝ) → ℝ := fun v => logNoiseDet N δ v + Real.log δ - 1
  have he : MeasurePreserving e (μ.prod uniformReal) (productOnsites (n+1)) :=
    insertOnsite_measurePreserving i
  have hf : Measurable f := (measurable_logNoiseDet M δ).comp he.measurable
  have hD (v : (Fin n → ℝ) × ℝ) : (noiseMatrix M δ (e v)).det =
      (noiseMatrix M δ (i.insertNth v.2 v.1)).det := by simp [e]
  have hstep : ∀ᵐ v ∂μ,
      (∀ᵐ x ∂uniformReal, (noiseMatrix M δ (e (v,x))).det ≠ 0) ∧
      Integrable (fun x => f (v,x)) uniformReal ∧
      g v ≤ ∫ x, f (v,x) ∂uniformReal := by
    filter_upwards [hminor] with v hv
    simpa only [f, g, Function.comp_apply, logNoiseDet, hD] using noise_single_site M i δ hδ v hv
  have hmeas : MeasurableSet {v | (noiseMatrix M δ v).det ≠ 0} :=
    ((continuous_noiseDet M δ).measurable (measurableSet_singleton 0)).compl
  have hNEprod : ∀ᵐ p ∂μ.prod uniformReal, (noiseMatrix M δ (e p)).det ≠ 0 :=
    (Measure.ae_prod_iff_ae_ae (he.measurable hmeas)).2 (hstep.mono fun _ h => h.1)
  have hNE : ∀ᵐ v ∂productOnsites (n+1), (noiseMatrix M δ v).det ≠ 0 := by
    rw [← he.map_eq]
    exact (ae_map_iff he.measurable.aemeasurable hmeas).2 hNEprod
  obtain ⟨C,hC⟩ := logNoiseDet_ae_bounded_above M δ
  have hfC : ∀ᵐ p ∂μ.prod uniformReal, f p ≤ C := by
    exact he.quasiMeasurePreserving.ae hC
  have hg : Integrable g μ := (hminI.add (integrable_const _)).sub (integrable_const _)
  obtain ⟨hF, hFG⟩ := integrable_and_lower_of_conditional_lower hf
    (hstep.mono fun _ h => h.2.1) hfC hg (hstep.mono fun _ h => h.2.2)
  refine ⟨hNE, (he.integrable_comp_emb e.measurableEmbedding).1 hF, ?_⟩
  have hgE : (∫ v, g v ∂μ) =
      (∫ v, logNoiseDet N δ v ∂μ) + Real.log δ - 1 := by
    have hlog : Integrable (logNoiseDet N δ) μ := hminI
    have hconst : Integrable (fun _ : Fin n → ℝ => Real.log δ) μ := integrable_const _
    have hone : Integrable (fun _ : Fin n → ℝ => (1 : ℝ)) μ := integrable_const _
    calc
      (∫ v, g v ∂μ) =
          (∫ v, logNoiseDet N δ v + Real.log δ ∂μ) - (∫ _ : Fin n → ℝ, (1 : ℝ) ∂μ) :=
        integral_sub (hlog.add hconst) hone
      _ = (∫ v, logNoiseDet N δ v ∂μ) + Real.log δ - 1 := by
        rw [integral_add hlog hconst]
        simp
  rw [← hgE, ← he.integral_comp' (logNoiseDet M δ)]
  exact hFG

/-- The disordered determinant is nonzero a.s. and its logarithmic potential is integrable for
every finite dimension, positive disorder amplitude, and complex base matrix. -/
theorem noise_finite_basic (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (δ : ℝ) (hδ : 0 < δ) :
    (∀ᵐ v ∂productOnsites n, (noiseMatrix M δ v).det ≠ 0) ∧
      Integrable (logNoiseDet M δ) (productOnsites n) := by
  induction n with
  | zero =>
    refine ⟨ae_of_all _ (fun _ => by rw [Matrix.det_isEmpty]; exact one_ne_zero), ?_⟩
    change Integrable (fun v => Real.log ‖(noiseMatrix M δ v).det‖) (productOnsites 0)
    simp only [Matrix.det_isEmpty, norm_one, Real.log_one]
    exact integrable_const _
  | succ n ih =>
    let i : Fin (n+1) := 0
    obtain ⟨hminor, hminI⟩ := ih (M.submatrix i.succAbove i.succAbove)
    obtain ⟨hNE, hI, _⟩ := noise_product_step M i δ hδ hminor hminI
    exact ⟨hNE, hI⟩

/-- Unconditional one-site expected deletion inequality, the finite-volume superadditivity input. -/
theorem noise_expected_delete {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (i : Fin (n+1)) (δ : ℝ) (hδ : 0 < δ) :
    (∫ v, logNoiseDet (M.submatrix i.succAbove i.succAbove) δ v ∂productOnsites n)
      + Real.log δ - 1 ≤ ∫ v, logNoiseDet M δ v ∂productOnsites (n+1) := by
  obtain ⟨hminor, hminI⟩ := noise_finite_basic n (M.submatrix i.succAbove i.succAbove) δ hδ
  exact (noise_product_step M i δ hδ hminor hminI).2.2

/-- After shifting each retained site by the exact penalty, expected log determinants
are monotone under principal deletion. -/
theorem noise_renormalized_delete {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (i : Fin (n+1)) (δ : ℝ) (hδ : 0 < δ) :
    (∫ v, logNoiseDet (M.submatrix i.succAbove i.succAbove) δ v ∂productOnsites n)
      - (n : ℝ)*(Real.log δ - 1) ≤
    (∫ v, logNoiseDet M δ v ∂productOnsites (n+1)) - (n+1 : ℝ)*(Real.log δ - 1) := by
  have h := noise_expected_delete M i δ hδ
  rw [show (n+1 : ℝ)*(Real.log δ-1) =
    (n:ℝ)*(Real.log δ-1)+(Real.log δ-1) by rw [add_mul, one_mul]]
  linarith only [h]

end
end PC2675Deletion
end PC2675Part7

/- Verified construction module PC2675RootSquare. -/
section PC2675Part8
open Filter MeasureTheory Set

namespace PC2675Averaging
noncomputable section

def invRoot (x : ℝ) : ℝ := |x|^(-(1/2:ℝ))

theorem invRoot_nonneg (x : ℝ) : 0 ≤ invRoot x := Real.rpow_nonneg (abs_nonneg x) _

theorem invRoot_interval : IntervalIntegrable invRoot volume (-3) 3 := by
  have h₀ : IntervalIntegrable (fun x : ℝ => x^(-(1/2:ℝ))) volume 0 3 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h₁ : IntervalIntegrable invRoot volume 0 3 := by
    apply h₀.congr_uIoo
    intro x hx
    rw [uIoo_of_le (by norm_num : (0:ℝ) ≤ 3)] at hx
    simp [invRoot, abs_of_pos hx.1]
  have h₂ : IntervalIntegrable invRoot volume 0 (-3) := by
    have h := (IntervalIntegrable.iff_comp_neg (a := (0:ℝ)) (b := 3) (f := invRoot)).mp h₁
    change IntervalIntegrable (fun x : ℝ => |x|^(-(1/2:ℝ))) volume 0 (-3)
    simpa only [neg_zero,invRoot,abs_neg] using h
  exact h₂.symm.trans h₁

def invRootMass : ℝ := (∫ x in (-3:ℝ)..3, invRoot x)/2

theorem invRootMass_nonneg : 0 ≤ invRootMass := by
  unfold invRootMass
  exact div_nonneg (intervalIntegral.integral_nonneg (by norm_num) (fun x _ => invRoot_nonneg x))
    (by norm_num)

theorem shiftedInvRoot_bound (t : ℝ) (ht : |t| ≤ 2) :
    Integrable (fun x => invRoot (x-t)) uniformReal ∧
      (∫ x, invRoot (x-t) ∂uniformReal) ≤ invRootMass := by
  obtain ⟨hl,hu⟩ := abs_le.mp ht
  have hSub : Ioc (-1-t) (1-t) ⊆ Ioc (-3 : ℝ) 3 :=
    Ioc_subset_Ioc (by linarith) (by linarith)
  have hab : -1-t ≤ 1-t := by linarith
  have hIntegrable : IntervalIntegrable invRoot volume (-1-t) (1-t) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (invRoot_interval.1.mono_set hSub)
  have hw : IntervalIntegrable (fun x => invRoot (x-t)) volume (-1) 1 := by
    simpa only [sub_add_cancel] using hIntegrable.comp_sub_right t
  refine ⟨integrable_uniformReal_of_intervalIntegrable hw, ?_⟩
  rw [integral_uniformReal, intervalIntegral.integral_comp_sub_right, invRootMass]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have hI : uIoc (-1-t) (1-t) ⊆ uIoc (-3:ℝ) 3 := by
    simpa only [uIoc_of_le hab, uIoc_of_le (by norm_num : (-3:ℝ) ≤ 3)] using hSub
  have hAbs := intervalIntegral.abs_integral_mono_interval hI
    (ae_of_all _ invRoot_nonneg) invRoot_interval
  have hN : 0 ≤ ∫ x in (-3:ℝ)..3, invRoot x :=
    intervalIntegral.integral_nonneg (by norm_num) (fun x _ => invRoot_nonneg x)
  rw [abs_of_nonneg hN] at hAbs
  exact (le_abs_self _).trans hAbs

/-- Elementary control of squared log singularities; exact evaluation of a squared-log
integral is unnecessary for the uniform variance bound. -/
theorem log_sq_le_invRoot {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) :
    (Real.log x)^2 ≤ 16*invRoot x := by
  let t := -Real.log x
  have ht : 0 ≤ t := neg_nonneg.mpr (Real.log_nonpos hx.le hx')
  have h : t ≤ 4*Real.exp (t/4) := by linarith [Real.add_one_le_exp (t/4)]
  calc
    (Real.log x)^2 = t^2 := by simp [t]
    _ ≤ (4*Real.exp (t/4))^2 := (sq_le_sq₀ ht (by positivity)).mpr h
    _ = 16*invRoot x := by
      rw [invRoot, abs_of_pos hx, Real.rpow_def_of_pos hx, mul_pow, ← Real.exp_nat_mul]
      norm_num
      congr 2
      dsimp [t]
      ring

def centeredRootLog (z : ℂ) (x : ℝ) : ℝ :=
  Real.log ‖(x:ℂ)-z‖ - Real.log (1+‖z‖)

def scalarRootSquareBound : ℝ := 2*(Real.log 3)^2+32*invRootMass

theorem measurable_centeredRootLog (z : ℂ) : Measurable (centeredRootLog z) := by
  have h : Continuous (fun x : ℝ => ‖(x:ℂ)-z‖) :=
    (Complex.continuous_ofReal.sub continuous_const).norm
  exact (Real.measurable_log.comp h.measurable).sub measurable_const

private theorem root_distance_upper (z : ℂ) {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    ‖(x:ℂ)-z‖ ≤ 1+‖z‖ := by
  have hA : ‖(x:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr hx
  exact (norm_sub_le _ _).trans (add_le_add_left hA _)

private theorem centeredRootLog_nonpos (z : ℂ) {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1)
    (hn : (x:ℂ)-z ≠ 0) : centeredRootLog z x ≤ 0 :=
  sub_nonpos.mpr (Real.log_le_log (norm_pos_iff.mpr hn) (root_distance_upper z hx))

theorem centeredRootLog_far_sq_le {z : ℂ} (hz : 2 ≤ ‖z‖) {x : ℝ}
    (hx : x ∈ Icc (-1:ℝ) 1) (hn : (x:ℂ)-z ≠ 0) :
    (centeredRootLog z x)^2 ≤ (Real.log 3)^2 := by
  have hA : ‖(x:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr hx
  have hD : ‖z‖ - 1 ≤ ‖(x:ℂ)-z‖ := by
    have h := norm_sub_norm_le z (x:ℂ)
    rw [norm_sub_rev] at h
    linarith
  have hscale : (1+‖z‖)/3 ≤ ‖(x:ℂ)-z‖ := by linarith
  have hlog := Real.log_le_log (by positivity : 0 < (1+‖z‖)/3) hscale
  rw [Real.log_div (by positivity) (by norm_num)] at hlog
  have hneg := neg_nonneg.mpr (centeredRootLog_nonpos z hx hn)
  have hB : -centeredRootLog z x ≤ Real.log 3 := by
    unfold centeredRootLog
    linarith
  rw [← neg_sq]
  exact (sq_le_sq₀ hneg (Real.log_nonneg (by norm_num))).mpr hB

theorem centeredRootLog_near_sq_le {z : ℂ} (hz : ‖z‖ ≤ 2) {x : ℝ}
    (hx : x ∈ Icc (-1:ℝ) 1) (hx' : x ≠ z.re) :
    (centeredRootLog z x)^2 ≤ 2*(Real.log 3)^2+32*invRoot (x-z.re) := by
  have hR : 0 < |x-z.re| := abs_pos.mpr (sub_ne_zero.mpr hx')
  have hD : |x-z.re| ≤ ‖(x:ℂ)-z‖ := by
    simpa only [Complex.sub_re,Complex.ofReal_re] using Complex.abs_re_le_norm ((x:ℂ)-z)
  have hn : (x:ℂ)-z ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (hR.trans_le hD))
  have h₀ := centeredRootLog_nonpos z hx hn
  have hlog₁ := Real.log_le_log hR hD
  have hlog₂ := Real.log_le_log (by positivity : 0 < 1+‖z‖) (show 1+‖z‖≤3 by linarith)
  have hg : -centeredRootLog z x ≤ Real.log 3-Real.log |x-z.re| := by
    unfold centeredRootLog
    linarith
  have hlog3 := Real.log_nonneg (by norm_num : (1:ℝ)≤3)
  by_cases hL : 1 ≤ |x-z.re|
  · have hA := Real.log_nonneg hL
    have hm : -centeredRootLog z x ≤ Real.log 3 := by linarith
    have hu := (sq_le_sq₀ (neg_nonneg.mpr h₀) hlog3).mpr hm
    rw [neg_sq] at hu
    nlinarith [invRoot_nonneg (x-z.re), sq_nonneg (Real.log 3)]
  · have hS : |x-z.re| ≤ 1 := (lt_of_not_ge hL).le
    have htarget : 0 ≤ Real.log 3-Real.log |x-z.re| :=
      sub_nonneg.mpr ((Real.log_nonpos hR.le hS).trans hlog3)
    have hu := (sq_le_sq₀ (neg_nonneg.mpr h₀) htarget).mpr hg
    rw [neg_sq] at hu
    have hh : (Real.log |x-z.re|)^2 ≤ 16*invRoot (x-z.re) := by
      simpa only [invRoot, abs_abs] using log_sq_le_invRoot hR hS
    nlinarith [sq_nonneg (Real.log 3+Real.log |x-z.re|)]

theorem centeredRootLog_L2 (z : ℂ) :
    Integrable (fun x => (centeredRootLog z x)^2) uniformReal ∧
    (∫ x, (centeredRootLog z x)^2 ∂uniformReal) ≤ scalarRootSquareBound := by
  have hf : Measurable (fun x => (centeredRootLog z x)^2) := (measurable_centeredRootLog z).pow_const _
  have hf₀ : ∀ᵐ x ∂uniformReal, 0 ≤ (centeredRootLog z x)^2 :=
    ae_of_all _ fun _ => sq_nonneg _
  by_cases hz : 2 ≤ ‖z‖
  · have hM : ∀ᵐ x ∂uniformReal, (centeredRootLog z x)^2 ≤ (Real.log 3)^2 := by
      filter_upwards [uniformReal_ae_mem, complex_root_ne_zero_ae uniformReal z] with x hB hN
      exact centeredRootLog_far_sq_le hz hB hN
    have hG : Integrable (fun _ : ℝ => (Real.log 3)^2) uniformReal := integrable_const _
    have hI := hG.mono_nonneg hf.aestronglyMeasurable hf₀ hM
    refine ⟨hI,(integral_mono_ae hI hG hM).trans ?_⟩
    simp only [integral_const,probReal_univ,one_smul]
    unfold scalarRootSquareBound
    nlinarith [invRootMass_nonneg, sq_nonneg (Real.log 3)]
  · have hz' : ‖z‖ ≤ 2 := (lt_of_not_ge hz).le
    obtain ⟨hg,hgB⟩ := shiftedInvRoot_bound z.re ((Complex.abs_re_le_norm z).trans hz')
    have hM : ∀ᵐ x ∂uniformReal, (centeredRootLog z x)^2 ≤ 2*(Real.log 3)^2+32*invRoot (x-z.re) := by
      filter_upwards [uniformReal_ae_mem, uniformReal.ae_ne z.re] with x hB hN
      exact centeredRootLog_near_sq_le hz' hB hN
    have hG : Integrable (fun x => 2*(Real.log 3)^2+32*invRoot (x-z.re)) uniformReal :=
      (integrable_const _).add (hg.const_mul _)
    have hI := hG.mono_nonneg hf.aestronglyMeasurable hf₀ hM
    refine ⟨hI,(integral_mono_ae hI hG hM).trans ?_⟩
    rw [integral_add (integrable_const _) (hg.const_mul _),
      integral_const_mul (32:ℝ) (fun x : ℝ => invRoot (x-z.re))]
    simp only [integral_const, probReal_univ, one_smul, scalarRootSquareBound]
    linarith only [hgB]

end
end PC2675Averaging
end PC2675Part8

/- Verified construction module PC2675AffineL2. -/
section PC2675Part9
open Filter MeasureTheory ProbabilityTheory

namespace PC2675Averaging
noncomputable section

def affineRootLog (c z : ℂ) (x : ℝ) : ℝ := Real.log ‖c*((x:ℂ)-z)‖
def affineRootCenter (c z : ℂ) : ℝ := Real.log ‖c‖ + Real.log (1+‖z‖)

theorem measurable_affineRootLog (c z : ℂ) : Measurable (affineRootLog c z) :=
  Real.measurable_log.comp
    ((continuous_const.mul (Complex.continuous_ofReal.sub continuous_const)).norm.measurable)

theorem affineRootCentered_eq_ae {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    (fun x => affineRootLog c z x - affineRootCenter c z) =ᵐ[uniformReal] centeredRootLog z := by
  filter_upwards [complex_root_ne_zero_ae uniformReal z] with x hx
  unfold affineRootLog affineRootCenter centeredRootLog
  rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hc) (norm_ne_zero_iff.mpr hx)]
  ring

theorem affineRootCentered_L2 {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    Integrable (fun x => (affineRootLog c z x - affineRootCenter c z)^2) uniformReal ∧
    (∫ x, (affineRootLog c z x - affineRootCenter c z)^2 ∂uniformReal) ≤ scalarRootSquareBound := by
  have hAE := (affineRootCentered_eq_ae hc z).fun_comp (fun x : ℝ => x^2)
  obtain ⟨hI,hB⟩ := centeredRootLog_L2 z
  exact ⟨hI.congr hAE.symm, (integral_congr_ae hAE).trans_le hB⟩

theorem affineRootLog_memLp {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    MemLp (affineRootLog c z) 2 uniformReal := by
  have h0 : MemLp (fun x => affineRootLog c z x - affineRootCenter c z) 2 uniformReal :=
    (memLp_two_iff_integrable_sq ((measurable_affineRootLog c z).sub measurable_const).aestronglyMeasurable).2
      (affineRootCentered_L2 hc z).1
  have h := h0.add (memLp_const (affineRootCenter c z))
  exact h.ae_eq (ae_of_all _ fun x => by simp)

theorem affineRootLog_variance {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    variance (affineRootLog c z) uniformReal ≤ scalarRootSquareBound := by
  have hm : AEStronglyMeasurable (affineRootLog c z) uniformReal := (measurable_affineRootLog c z).aestronglyMeasurable
  rw [← variance_sub_const hm (affineRootCenter c z)]
  exact (variance_le_expectation_sq (hm.sub aestronglyMeasurable_const)).trans
    (affineRootCentered_L2 hc z).2

/-- Replacing exactly one sampled real onsite variable does not involve the size of its
affine determinant coefficient. The same center cancels in the two evaluations. -/
theorem affineRootLog_replacement {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    Integrable (fun p : ℝ × ℝ => (affineRootLog c z p.1-affineRootLog c z p.2)^2)
        (uniformReal.prod uniformReal) ∧
      (∫ p : ℝ × ℝ, (affineRootLog c z p.1-affineRootLog c z p.2)^2 ∂uniformReal.prod uniformReal) ≤
        4*scalarRootSquareBound := by
  let f := affineRootLog c z
  let G := affineRootCenter c z
  have hF := affineRootLog_memLp hc z
  have hm₁ := measurePreserving_fst (μ := uniformReal) (ν := uniformReal)
  have hm₂ := measurePreserving_snd (μ := uniformReal) (ν := uniformReal)
  have hI := ((hF.comp_measurePreserving hm₁).sub (hF.comp_measurePreserving hm₂)).integrable_sq
  have hC : Integrable (fun x => (f x-G)^2) uniformReal := (affineRootCentered_L2 hc z).1
  have hA : Integrable (fun p : ℝ × ℝ => (f p.1-G)^2) (uniformReal.prod uniformReal) :=
    hm₁.integrable_comp_of_integrable hC
  have hB : Integrable (fun p : ℝ × ℝ => (f p.2-G)^2) (uniformReal.prod uniformReal) :=
    hm₂.integrable_comp_of_integrable hC
  have hu : Integrable (fun p : ℝ × ℝ => 2*(f p.1-G)^2+2*(f p.2-G)^2)
      (uniformReal.prod uniformReal) := (hA.const_mul _).add (hB.const_mul _)
  refine ⟨hI,(integral_mono hI hu (fun p => ?_)).trans ?_⟩
  · change (f p.1 - f p.2)^2 ≤ 2*(f p.1-G)^2 + 2*(f p.2-G)^2
    nlinarith [sq_nonneg (f p.1+f p.2-2*G)]
  · rw [integral_add (hA.const_mul _) (hB.const_mul _),
      integral_const_mul (2:ℝ) (fun p : ℝ×ℝ => (f p.1-G)^2),
      integral_const_mul (2:ℝ) (fun p : ℝ×ℝ => (f p.2-G)^2)]
    have h₁ : (∫ p : ℝ×ℝ, (f p.1-G)^2 ∂uniformReal.prod uniformReal) =
        ∫ x, (f x-G)^2 ∂uniformReal := by
      have hm := integral_map (μ := uniformReal.prod uniformReal) hm₁.measurable.aemeasurable
        (f := fun x => (f x-G)^2) (by rw [hm₁.map_eq]; exact hC.aestronglyMeasurable)
      rw [hm₁.map_eq] at hm
      exact hm.symm
    have h₂ : (∫ p : ℝ×ℝ, (f p.2-G)^2 ∂uniformReal.prod uniformReal) =
        ∫ x, (f x-G)^2 ∂uniformReal := by
      have hm := integral_map (μ := uniformReal.prod uniformReal) hm₂.measurable.aemeasurable
        (f := fun x => (f x-G)^2) (by rw [hm₂.map_eq]; exact hC.aestronglyMeasurable)
      rw [hm₂.map_eq] at hm
      exact hm.symm
    rw [h₁,h₂]
    linarith only [(affineRootCentered_L2 hc z).2]


end
end PC2675Averaging
end PC2675Part9

/- Verified construction module PC2675ProductL2. -/
section PC2675Part10
open Filter MeasureTheory ProbabilityTheory

namespace PC2675Fluctuation

section Product
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- A measurable squared deviation with uniformly bounded conditional second moments
lies in L² of the product, even if the uncentered random variable is not known to be in L². -/
theorem product_L2_of_fibre_upper {f : X × Y → ℝ} {g : X → ℝ} (hf : Measurable f)
    (hfg : ∀ᵐ x ∂μ, Integrable (fun y => (f (x,y))^2) ν ∧
      (∫ y, (f (x,y))^2 ∂ν) ≤ g x) (hg : Integrable g μ) :
    MemLp f 2 (μ.prod ν) ∧ (∫ p, (f p)^2 ∂μ.prod ν) ≤ ∫ x, g x ∂μ := by
  let w : X × Y → ℝ := fun p => (f p)^2
  have hw : Measurable w := hf.pow_const 2
  have houter : Integrable (fun x => ∫ y, w (x,y) ∂ν) μ := by
    refine hg.mono_nonneg hw.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (ae_of_all _ fun x => integral_nonneg (fun y => sq_nonneg (f (x,y)))) ?_
    exact hfg.mono (fun x h => h.2)
  have hI : Integrable w (μ.prod ν) := by
    apply (integrable_prod_iff hw.aestronglyMeasurable).2
    refine ⟨hfg.mono (fun x h => h.1), ?_⟩
    simpa [w, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (f _))] using houter
  refine ⟨(memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 hI, ?_⟩
  change (∫ p, w p ∂μ.prod ν) ≤ _
  rw [integral_prod w hI]
  exact integral_mono_ae houter hg (hfg.mono (fun x h => h.2))

/-- Squared conditional means are bounded by the conditional second moments. -/
theorem fibre_mean_sq_le {f : Y → ℝ} (hf : MemLp f 2 ν) :
    (∫ y, f y ∂ν)^2 ≤ ∫ y, (f y)^2 ∂ν := by
  have hn := variance_nonneg f ν
  rw [variance_eq_sub hf] at hn
  exact sub_nonneg.mp hn

/-- Averaging out one independent factor contracts L². -/
theorem fibre_mean_L2 {f : X × Y → ℝ} (hf : Measurable f)
    (hF : MemLp f 2 (μ.prod ν)) :
    Measurable (fun x => ∫ y, f (x,y) ∂ν) ∧
    MemLp (fun x => ∫ y, f (x,y) ∂ν) 2 μ ∧
    (∫ x, (∫ y, f (x,y) ∂ν)^2 ∂μ) ≤ ∫ p, (f p)^2 ∂μ.prod ν := by
  let g := fun x => ∫ y, f (x,y) ∂ν
  let w : X × Y → ℝ := fun p => (f p)^2
  have hg : Measurable g := hf.stronglyMeasurable.integral_prod_right'.measurable
  have hI : Integrable w (μ.prod ν) := hF.integrable_sq
  have hB : ∀ᵐ x ∂μ, (g x)^2 ≤ ∫ y, w (x,y) ∂ν := by
    filter_upwards [hI.prod_right_ae] with x hx
    have hm : Measurable (fun y => f (x,y)) := hf.comp (measurable_const.prodMk measurable_id)
    exact fibre_mean_sq_le ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hx)
  have hG : Integrable (fun x => (g x)^2) μ :=
    hI.integral_prod_left.mono_nonneg (hg.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x => sq_nonneg (g x)) hB
  refine ⟨hg, (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).2 hG, ?_⟩
  change (∫ x, (g x)^2 ∂μ) ≤ ∫ p, w p ∂μ.prod ν
  rw [integral_prod w hI]
  exact integral_mono_ae hG hI.integral_prod_left hB

/-- Conditional centered square-budget form of the variance decomposition. The
comparison center may depend arbitrarily on the remaining coordinates. -/
theorem variance_prod_le_center {f : X × Y → ℝ} {c : X → ℝ}
    (hf : Measurable f) (hF : MemLp f 2 (μ.prod ν))
    (hc : Measurable c) (hC : MemLp c 2 μ) :
    variance f (μ.prod ν) ≤ variance (fun x => ∫ y, f (x,y) ∂ν) μ +
      ∫ p, (f p - c p.1)^2 ∂μ.prod ν := by
  let g := fun x => ∫ y, f (x,y) ∂ν
  let w : X × Y → ℝ := fun p => (f p)^2
  let t : X × Y → ℝ := fun p => (f p-c p.1)^2
  have hG : MemLp g 2 μ := (fibre_mean_L2 hf hF).2.1
  have hI : Integrable w (μ.prod ν) := hF.integrable_sq
  have hD : MemLp (fun p => f p-c p.1) 2 (μ.prod ν) :=
    hF.sub (hC.comp_measurePreserving measurePreserving_fst)
  have hT : Integrable t (μ.prod ν) := hD.integrable_sq
  have hB : ∀ᵐ x ∂μ, (∫ y, w (x,y) ∂ν) ≤ (g x)^2 + ∫ y, t (x,y) ∂ν := by
    filter_upwards [hI.prod_right_ae] with x hx
    have hm : Measurable (fun y => f (x,y)) := hf.comp (measurable_const.prodMk measurable_id)
    have hL : MemLp (fun y => f (x,y)) 2 ν :=
      (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hx
    have hMS : AEStronglyMeasurable (fun y => f (x,y)) ν := hm.aestronglyMeasurable
    have hdif : AEStronglyMeasurable (fun y => f (x,y)-c x) ν :=
      hMS.sub aestronglyMeasurable_const
    have hcenter := variance_le_expectation_sq hdif
    rw [variance_sub_const hMS (c x), variance_eq_sub hL] at hcenter
    change (∫ y, w (x,y) ∂ν) - (g x)^2 ≤ ∫ y, t (x,y) ∂ν at hcenter
    exact sub_le_iff_le_add'.mp hcenter
  have hconcl := integral_mono_ae hI.integral_prod_left
    (hG.integrable_sq.add hT.integral_prod_left) hB
  simp only [Pi.add_apply] at hconcl
  rw [integral_add hG.integrable_sq hT.integral_prod_left,
    ← integral_prod w hI, ← integral_prod t hT] at hconcl
  rw [variance_eq_sub hF, variance_eq_sub hG, integral_prod f (hF.integrable one_le_two)]
  change (∫ p, w p ∂μ.prod ν) - (∫ x, g x ∂μ)^2 ≤
    (∫ x, (g x)^2 ∂μ) - (∫ x, g x ∂μ)^2 + ∫ p, t p ∂μ.prod ν
  linarith only [hconcl]

end Product


end PC2675Fluctuation
end PC2675Part10

/- Verified construction module PC2675NoiseL2. -/
section PC2675Part11
open Filter MeasureTheory ProbabilityTheory Matrix Set PC2675Averaging PC2675Fluctuation

namespace PC2675Deletion
noncomputable section

/-- The affine coefficient with respect to the onsite variable at i. -/
def onsiteCoefficient {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (i : Fin (n+1)) (δ : ℝ) (v : Fin n → ℝ) : ℂ :=
  (δ:ℂ)*(noiseMatrix (M.submatrix i.succAbove i.succAbove) δ v).det

def onsiteConstant {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (i : Fin (n+1)) (δ : ℝ) (v : Fin n → ℝ) : ℂ :=
  (noiseMatrix M δ (i.insertNth 0 v)).det

def onsiteCenter {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (i : Fin (n+1)) (δ : ℝ) (v : Fin n → ℝ) : ℝ :=
  Real.log (‖onsiteCoefficient M i δ v‖ + ‖onsiteConstant M i δ v‖)

theorem continuous_onsiteMass {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (i : Fin (n+1)) (δ : ℝ) :
    Continuous fun v => ‖onsiteCoefficient M i δ v‖ + ‖onsiteConstant M i δ v‖ := by
  have hIns : Continuous (fun v : Fin n → ℝ => i.insertNth (α := fun _ => ℝ) 0 v) := by
    apply continuous_pi
    intro j
    by_cases h : j=i
    · subst j
      simpa only [Fin.insertNth_apply_same] using
        (continuous_const : Continuous (fun _ : Fin n → ℝ => (0:ℝ)))
    · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
      simpa only [Fin.insertNth_apply_succAbove] using
        (continuous_apply k : Continuous (fun v : Fin n → ℝ => v k))
  exact (continuous_const.mul (continuous_noiseDet _ δ)).norm.add
    ((continuous_noiseDet M δ).comp hIns).norm

theorem measurable_onsiteCenter {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (i : Fin (n+1)) (δ : ℝ) : Measurable (onsiteCenter M i δ) :=
  Real.measurable_log.comp (continuous_onsiteMass M i δ).measurable

theorem onsite_affine_identity {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (i : Fin (n+1)) (δ : ℝ) (v : Fin n → ℝ)
    (hc : onsiteCoefficient M i δ v ≠ 0) (t : ℝ) :
    logNoiseDet M δ (i.insertNth t v) =
      affineRootLog (onsiteCoefficient M i δ v)
        (-onsiteConstant M i δ v / onsiteCoefficient M i δ v) t := by
  unfold logNoiseDet affineRootLog
  rw [noise_insert_det]
  congr 2
  let c := onsiteCoefficient M i δ v
  let b := onsiteConstant M i δ v
  change b + (δ:ℂ)*(t:ℂ)*(noiseMatrix (M.submatrix i.succAbove i.succAbove) δ v).det =
    c*((t:ℂ)-(-b/c))
  rw [show (δ:ℂ)*(t:ℂ)*(noiseMatrix (M.submatrix i.succAbove i.succAbove) δ v).det =
      c*(t:ℂ) by dsimp [c, onsiteCoefficient]; ring]
  field_simp [show c ≠ 0 from hc] <;> ring

theorem affineRootCenter_neg_div {c : ℂ} (hc : c ≠ 0) (b : ℂ) :
    affineRootCenter c (-b/c) = Real.log (‖c‖+‖b‖) := by
  have hp : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hs : 0 < 1 + ‖b‖/‖c‖ := by positivity
  unfold affineRootCenter
  rw [norm_div, norm_neg, ← Real.log_mul hp.ne' hs.ne']
  congr 1
  field_simp [hp.ne']

theorem onsite_local_centered_L2 {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (i : Fin (n+1)) (δ : ℝ) (v : Fin n → ℝ) (hc : onsiteCoefficient M i δ v ≠ 0) :
    Integrable (fun x => (logNoiseDet M δ (i.insertNth x v)-onsiteCenter M i δ v)^2)
      uniformReal ∧
    (∫ x, (logNoiseDet M δ (i.insertNth x v)-onsiteCenter M i δ v)^2 ∂uniformReal) ≤
      scalarRootSquareBound := by
  have hc' := affineRootCenter_neg_div hc (onsiteConstant M i δ v)
  simp_rw [onsite_affine_identity M i δ v hc, ← show
    affineRootCenter (onsiteCoefficient M i δ v)
        (-onsiteConstant M i δ v / onsiteCoefficient M i δ v) = onsiteCenter M i δ v from hc']
  exact affineRootCentered_L2 hc _

theorem onsite_joint_centered_L2 {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (i : Fin (n+1)) (δ : ℝ) (hδ : 0 < δ) :
    let f : (Fin n → ℝ) × ℝ → ℝ :=
      fun p => logNoiseDet M δ (insertOnsite i p)-onsiteCenter M i δ p.1
    MemLp f 2 ((productOnsites n).prod uniformReal) ∧
      (∫ p, (f p)^2 ∂(productOnsites n).prod uniformReal) ≤ scalarRootSquareBound := by
  let μ := productOnsites n
  let f : (Fin n → ℝ) × ℝ → ℝ :=
    fun p => logNoiseDet M δ (insertOnsite i p)-onsiteCenter M i δ p.1
  have hf : Measurable f := ((measurable_logNoiseDet M δ).comp (insertOnsite i).measurable).sub
    ((measurable_onsiteCenter M i δ).comp measurable_fst)
  have hδC : (δ:ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hCondition : ∀ᵐ v ∂μ, Integrable (fun x => (f (v,x))^2) uniformReal ∧
      (∫ x, (f (v,x))^2 ∂uniformReal) ≤ scalarRootSquareBound := by
    filter_upwards [(noise_finite_basic n (M.submatrix i.succAbove i.succAbove) δ hδ).1]
      with v hv
    simpa only [f, insertOnsite_apply] using onsite_local_centered_L2 M i δ v (mul_ne_zero hδC hv)
  change MemLp f 2 (μ.prod uniformReal) ∧
    (∫ p, (f p)^2 ∂μ.prod uniformReal) ≤ scalarRootSquareBound
  have h := product_L2_of_fibre_upper hf hCondition (integrable_const scalarRootSquareBound)
  refine ⟨h.1, h.2.trans_eq ?_⟩
  simp

theorem onsite_center_memLp {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (i : Fin (n+1)) (δ : ℝ) (hδ : 0 < δ)
    (hminorL : MemLp (logNoiseDet (M.submatrix i.succAbove i.succAbove) δ) 2
      (productOnsites n)) : MemLp (onsiteCenter M i δ) 2 (productOnsites n) := by
  let μ := productOnsites n
  let N := M.submatrix i.succAbove i.succAbove
  let G := onsiteCenter M i δ
  let l := fun v => logNoiseDet N δ v + Real.log δ
  have hL : MemLp l 2 μ := hminorL.add (memLp_const _)
  have hδC : (δ:ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hcompact : IsCompact (Set.pi Set.univ (fun _ : Fin n => Icc (-1 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨A,hA⟩ := hcompact.exists_bound_of_continuousOn (continuous_onsiteMass M i δ).continuousOn
  let U := Real.log (max A 1)
  have hU : 0 ≤ U := Real.log_nonneg (le_max_right _ _)
  have hDom : Integrable (fun v => U^2+(l v)^2) μ :=
    (integrable_const _).add hL.integrable_sq
  apply (memLp_two_iff_integrable_sq (measurable_onsiteCenter M i δ).aestronglyMeasurable).2
  refine hDom.mono_nonneg
    ((measurable_onsiteCenter M i δ).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun v => sq_nonneg (G v)) ?_
  filter_upwards [productOnsites_ae_support (n := n), (noise_finite_basic n N δ hδ).1]
    with v hv hz
  let c := onsiteCoefficient M i δ v
  let b := onsiteConstant M i δ v
  have hc : 0 < ‖c‖ := norm_pos_iff.mpr (mul_ne_zero hδC hz)
  have hm : 0 < ‖c‖+‖b‖ := add_pos_of_pos_of_nonneg hc (norm_nonneg _)
  have hlow : l v ≤ G v := by
    have he : l v = Real.log ‖c‖ := by
      dsimp only [l, c, onsiteCoefficient, logNoiseDet, N]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ,
        Real.log_mul hδ.ne' (norm_ne_zero_iff.mpr hz), add_comm]
    rw [he]
    exact Real.log_le_log hc (le_add_of_nonneg_right (norm_nonneg _))
  have hup : G v ≤ U := by
    apply Real.log_le_log hm
    have hs : ‖‖c‖+‖b‖‖ ≤ A := hA v hv
    rw [Real.norm_eq_abs, abs_of_pos hm] at hs
    exact hs.trans (le_max_left _ _)
  change (G v)^2 ≤ U^2+(l v)^2
  by_cases h : 0 ≤ G v
  · have hsq : (G v)^2 ≤ U^2 := by gcongr
    linarith only [hsq, sq_nonneg (l v)]
  · have h₁ : 0 ≤ -G v := neg_nonneg.mpr (le_of_not_ge h)
    have h₂ : -G v ≤ -l v := neg_le_neg hlow
    have hsq : (-G v)^2 ≤ (-l v)^2 := by gcongr
    nlinarith only [hsq, sq_nonneg U]

/-- Finite disordered log determinants under the prescribed onsite law are L². -/
theorem noise_finite_memLp (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (δ : ℝ) (hδ : 0 < δ) :
    MemLp (logNoiseDet M δ) 2 (productOnsites n) := by
  induction n with
  | zero =>
    change MemLp (fun v => Real.log ‖(noiseMatrix M δ v).det‖) 2 (productOnsites 0)
    simp only [Matrix.det_isEmpty, norm_one, Real.log_one]
    exact memLp_const _
  | succ n ih =>
    let i : Fin (n+1) := 0
    let e := insertOnsite i
    have he := insertOnsite_measurePreserving i
    have hC := onsite_center_memLp M i δ hδ (ih (M.submatrix i.succAbove i.succAbove))
    have hCP := hC.comp_measurePreserving (measurePreserving_fst (μ := productOnsites n) (ν := uniformReal))
    have hFeat : MemLp (logNoiseDet M δ ∘ e) 2 ((productOnsites n).prod uniformReal) := by
      refine ((onsite_joint_centered_L2 M i δ hδ).1.add hCP).ae_eq (ae_of_all _ fun p => ?_)
      simp only [Pi.add_apply, Function.comp_apply, sub_add_cancel, e]
    have hB := hFeat.comp_measurePreserving (MeasurePreserving.symm e he)
    exact hB.ae_eq (ae_of_all _ fun v => by
      change logNoiseDet M δ (e (e.symm v)) = logNoiseDet M δ v
      rw [e.apply_symm_apply])

/-- The input to tensorized variance: every deleted-site comparison center is L² and
the centered mean square is bounded by the same universal constant. -/
theorem noise_center_budget {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (i : Fin (n+1)) (δ : ℝ) (hδ : 0 < δ) :
    MemLp (onsiteCenter M i δ) 2 (productOnsites n) ∧
    (∫ v, (logNoiseDet M δ v-onsiteCenter M i δ (i.removeNth v))^2 ∂productOnsites (n+1)) ≤
      scalarRootSquareBound := by
  refine ⟨onsite_center_memLp M i δ hδ (noise_finite_memLp n _ δ hδ), ?_⟩
  rw [← (insertOnsite_measurePreserving i).integral_comp'
    (fun v => (logNoiseDet M δ v - onsiteCenter M i δ (i.removeNth v))^2)]
  simp only [insertOnsite_apply, Fin.removeNth_insertNth]
  exact (onsite_joint_centered_L2 M i δ hδ).2


end
end PC2675Deletion
end PC2675Part11

/- Verified construction module PC2675TensorVariance. -/
section PC2675Part12
open Filter MeasureTheory ProbabilityTheory
open PC2675Averaging PC2675Deletion

namespace PC2675Fluctuation
noncomputable section

theorem removeNth_measurePreserving {n : ℕ} (i : Fin (n+1)) :
    MeasurePreserving (i.removeNth (α := fun _ => ℝ)) (productOnsites (n+1)) (productOnsites n) := by
  let e := insertOnsite i
  have he := insertOnsite_measurePreserving i
  have h := (measurePreserving_fst (μ := productOnsites n) (ν := uniformReal)).comp
    (MeasurePreserving.symm e he)
  convert h using 1
  funext v
  change i.removeNth v = (e.symm v).1
  have hv : e (e.symm v) = v := e.apply_symm_apply v
  conv_lhs => rw [← hv]
  simp only [e, insertOnsite_apply, Fin.removeNth_insertNth]

theorem removeNth_succ_cons {n : ℕ} (i : Fin (n+1)) (x : ℝ) (v : Fin (n+1) → ℝ) :
    i.succ.removeNth (α := fun _ => ℝ) (Fin.cons x v) =
      Fin.cons (α := fun _ => ℝ) x (i.removeNth v) := by
  have h := Fin.insertNth_succ_cons i (v i) x (i.removeNth v)
  rw [Fin.insertNth_self_removeNth] at h
  rw [← h, Fin.removeNth_insertNth]

def firstMean (n : ℕ) (f : (Fin (n+1) → ℝ) → ℝ) (v : Fin n → ℝ) : ℝ :=
  ∫ x, f (insertOnsite 0 (v,x)) ∂uniformReal

theorem firstMean_L2 {n : ℕ} {f : (Fin (n+1) → ℝ) → ℝ} (hf : Measurable f)
    (hF : MemLp f 2 (productOnsites (n+1))) :
    Measurable (firstMean n f) ∧ MemLp (firstMean n f) 2 (productOnsites n) := by
  let e := insertOnsite (0 : Fin (n+1))
  have he := insertOnsite_measurePreserving (0 : Fin (n+1))
  have h := fibre_mean_L2 (hf.comp e.measurable) (hF.comp_measurePreserving he)
  exact ⟨h.1,h.2.1⟩

/-- Every coordinate has an L² comparison function that does not see that coordinate. -/
def CenterBudget (n : ℕ) (f : (Fin (n+1) → ℝ) → ℝ) (K : ℝ) : Prop :=
  ∀ i : Fin (n+1), ∃ c : (Fin n → ℝ) → ℝ,
    Measurable c ∧ MemLp c 2 (productOnsites n) ∧
      (∫ v, (f v - c (i.removeNth v))^2 ∂productOnsites (n+1)) ≤ K

theorem variance_firstMean_le {n : ℕ} {f : (Fin (n+1) → ℝ) → ℝ} {K : ℝ}
    (hf : Measurable f) (hF : MemLp f 2 (productOnsites (n+1)))
    (hB : CenterBudget n f K) :
    variance f (productOnsites (n+1)) ≤ variance (firstMean n f) (productOnsites n) + K := by
  let i : Fin (n+1) := 0
  let e := insertOnsite i
  have he := insertOnsite_measurePreserving i
  obtain ⟨c,hc,hC,hK⟩ := hB i
  have h := variance_prod_le_center (hf.comp e.measurable)
    (hF.comp_measurePreserving he) hc hC
  change variance (fun p => f (e p)) ((productOnsites n).prod uniformReal) ≤
    variance (firstMean n f) (productOnsites n) +
      ∫ p, (f (e p)-c p.1)^2 ∂(productOnsites n).prod uniformReal at h
  rw [he.variance_fun_comp hf.aemeasurable] at h
  refine h.trans (add_le_add le_rfl (?_ : (∫ p, (f (e p)-c p.1)^2 ∂(productOnsites n).prod uniformReal) ≤ K))
  rw [← he.integral_comp' (fun v => (f v-c (i.removeNth v))^2)] at hK
  simpa only [e, insertOnsite_apply, Fin.removeNth_insertNth] using hK

/-- Keeping the remaining sites, a comparison center and its budget survive
averaging out the first site. The product law is used at both dimensions. -/
theorem center_budget_firstMean {n : ℕ} {f : (Fin (n+2) → ℝ) → ℝ} {K : ℝ}
    (hf : Measurable f) (hF : MemLp f 2 (productOnsites (n+2)))
    (hB : CenterBudget (n+1) f K) : CenterBudget n (firstMean (n+1) f) K := by
  intro i
  obtain ⟨c,hc,hC,hK⟩ := hB i.succ
  let e := insertOnsite (0 : Fin (n+2))
  let e' := insertOnsite (0 : Fin (n+1))
  let r := i.succ.removeNth (α := fun _ => ℝ)
  let F : (Fin (n+1) → ℝ) × ℝ → ℝ := f ∘ e
  let C : (Fin (n+1) → ℝ) × ℝ → ℝ := c ∘ r ∘ e
  let T : (Fin (n+1) → ℝ) × ℝ → ℝ := fun p => F p-C p
  let ν := productOnsites (n+1)
  let g := firstMean (n+1) f
  let b := firstMean n c
  have he := insertOnsite_measurePreserving (0 : Fin (n+2))
  have hr := removeNth_measurePreserving i.succ
  have hFg : Measurable F := hf.comp e.measurable
  have hCg : Measurable C := hc.comp (hr.measurable.comp e.measurable)
  have hFL : MemLp F 2 (ν.prod uniformReal) := hF.comp_measurePreserving he
  have hCL : MemLp C 2 (ν.prod uniformReal) := hC.comp_measurePreserving (hr.comp he)
  have hTL : MemLp T 2 (ν.prod uniformReal) := hFL.sub hCL
  have hTg : Measurable T := hFg.sub hCg
  have hJ : ∀ᵐ u ∂ν, (∫ x, T (u,x) ∂uniformReal) = g u - b (i.removeNth u) := by
    filter_upwards [(hFL.integrable one_le_two).prod_right_ae, (hCL.integrable one_le_two).prod_right_ae]
      with u hFu hCu
    rw [show (∫ x, T (u,x) ∂uniformReal) = (∫ x, F (u,x) ∂uniformReal) -
      ∫ x, C (u,x) ∂uniformReal from integral_sub hFu hCu]
    change g u - (∫ x, C (u,x) ∂uniformReal) = g u - b (i.removeNth u)
    congr 1
    congr 1
    funext x
    change c (i.succ.removeNth (e (u,x))) = c (e' (i.removeNth u,x))
    rw [show e (u,x) = Fin.cons x u by simp [e], show e' (i.removeNth u,x) =
      Fin.cons x (i.removeNth u) by simp [e'], removeNth_succ_cons]
  have hSq := (fibre_mean_L2 hTg hTL).2.2
  have hK' : (∫ p, (T p)^2 ∂ν.prod uniformReal) ≤ K := by
    rw [← he.integral_comp' (fun v => (f v - c (i.succ.removeNth v))^2)] at hK
    exact hK
  have hb := firstMean_L2 hc hC
  refine ⟨b,hb.1,hb.2,?_⟩
  change (∫ u, (g u-b (i.removeNth u))^2 ∂ν) ≤ K
  have hJsq : (fun u => (∫ x, T (u,x) ∂uniformReal)^2) =ᵐ[ν]
      (fun u => (g u-b (i.removeNth u))^2) := hJ.mono (fun u hu => congrArg (fun y : ℝ => y^2) hu)
  rw [← integral_congr_ae hJsq]
  exact hSq.trans hK'

/-- Product variance bound in the form used for the finite disorder models.
It is a conditional-comparison version of the Efron–Stein bound. -/
theorem variance_tensor_centers (n : ℕ) (f : (Fin (n+1) → ℝ) → ℝ) (K : ℝ)
    (hf : Measurable f) (hF : MemLp f 2 (productOnsites (n+1)))
    (hB : CenterBudget n f K) :
    variance f (productOnsites (n+1)) ≤ (n+1 : ℝ)*K := by
  induction n with
  | zero =>
    have h := variance_firstMean_le hf hF hB
    have hconst : firstMean 0 f = fun _ => firstMean 0 f (fun _ => 0) :=
      funext (fun w => congrArg (firstMean 0 f) (Subsingleton.elim w (fun _ => 0)))
    have h0 : variance (fun _ : Fin 0 → ℝ => firstMean 0 f (fun _ => 0)) (productOnsites 0) = 0 := by
      rw [variance_eq_integral measurable_const.aemeasurable]
      simp
    rw [hconst, h0] at h
    simpa using h
  | succ n ih =>
    have h := variance_firstMean_le hf hF hB
    obtain ⟨hg,hG⟩ := firstMean_L2 hf hF
    have h2 := ih (firstMean (n+1) f) hg hG (center_budget_firstMean hf hF hB)
    push_cast
    linarith only [h,h2]


end
end PC2675Fluctuation
end PC2675Part12

/- Verified construction module PC2675FrozenFinite. -/
section PC2675Part13
open MeasureTheory Matrix Filter
open PC2675Averaging PC2675Deletion

namespace PC002675

noncomputable section

/-- Indexing used only to apply the finite-dimensional induction. The physical volume,
boundary and the infinite iid disorder field remain the official definitions. -/
def volumeIndex (a b L : ℕ) :
    Fin (Fintype.card (VolumeSite a b L)) ≃ VolumeSite a b L :=
  (Fintype.equivFin _).symm

def volumeNoise (a b L : ℕ) (ω : Disorder) :
    Fin (Fintype.card (VolumeSite a b L)) → ℝ :=
  fun k => ω (volumeIndex a b L k).val

theorem measPres_volumeNoise (a b L : ℕ) :
    MeasurePreserving (volumeNoise a b L) disorderLaw
      (productOnsites (Fintype.card (VolumeSite a b L))) := by
  let f : Fin (Fintype.card (VolumeSite a b L)) → Site :=
    fun k => (volumeIndex a b L k).val
  have hf : Function.Injective f :=
    Subtype.val_injective.comp (volumeIndex a b L).injective
  refine ⟨measurable_pi_iff.2 (fun k => measurable_pi_apply (f k)), ?_⟩
  change (Measure.infinitePi (fun _ : Site => unitUniform)).map (fun ω k => ω (f k)) =
    Measure.pi (fun _ : Fin (Fintype.card (VolumeSite a b L)) => uniformReal)
  rw [Measure.map_infinitePi_infinitePi_of_inj hf, Measure.infinitePi_eq_pi]
  rfl

def orderedCleanShift (a b L : ℕ) (E : ℂ) :
    Matrix (Fin (Fintype.card (VolumeSite a b L))) (Fin (Fintype.card (VolumeSite a b L))) ℂ :=
  (Matrix.of (fun (p q : VolumeSite a b L) => hopping p.val q.val) -
    E • (1 : Matrix (VolumeSite a b L) (VolumeSite a b L) ℂ)).submatrix
      (volumeIndex a b L) (volumeIndex a b L)

theorem orderedNoise_det_eq_frozen (a b L : ℕ) (E : ℂ) (δ : ℝ) (ω : Disorder) :
    (noiseMatrix (orderedCleanShift a b L E) δ (volumeNoise a b L ω)).det =
      (finiteHamiltonian a b L δ ω - E • 1).det := by
  let e := volumeIndex a b L
  have hmatrix : noiseMatrix (orderedCleanShift a b L E) δ (volumeNoise a b L ω) =
      (finiteHamiltonian a b L δ ω - E • 1).submatrix e e := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [e, noiseMatrix, orderedCleanShift, finiteHamiltonian, volumeNoise,
        Matrix.submatrix_apply, Matrix.one_apply, sub_add_eq_add_sub]
    · have h' : e i ≠ e j := fun hij => h (e.injective hij)
      simp [e, noiseMatrix, orderedCleanShift, finiteHamiltonian, volumeNoise,
        Matrix.submatrix_apply, Matrix.one_apply, Matrix.diagonal_apply_ne, h, h']
  exact (congrArg Matrix.det hmatrix).trans
    (Matrix.det_submatrix_equiv_self e (finiteHamiltonian a b L δ ω - E • 1))

/-- Finite-amplitude logarithmic integrability and a.s. nonvanishing under the exact frozen
infinite-field law. This is one ingredient of, not a substitute for, the limit theorem. -/
theorem frozenFiniteLogDet (a b L : ℕ) (E : ℂ) (δ : ℝ) (hδ : 0 < δ) :
    (∀ᵐ ω ∂disorderLaw, (finiteHamiltonian a b L δ ω - E • 1).det ≠ 0) ∧
      Integrable (fun ω => Real.log ‖(finiteHamiltonian a b L δ ω - E • 1).det‖)
        disorderLaw := by
  obtain ⟨hn,hi⟩ := noise_finite_basic _ (orderedCleanShift a b L E) δ hδ
  have hm := measPres_volumeNoise a b L
  refine ⟨?_, ?_⟩
  · have hN : ∀ᵐ ω ∂disorderLaw,
        (noiseMatrix (orderedCleanShift a b L E) δ (volumeNoise a b L ω)).det ≠ 0 :=
      hm.quasiMeasurePreserving.ae hn
    filter_upwards [hN] with ω hω
    rw [← orderedNoise_det_eq_frozen a b L E δ ω]
    exact hω
  · have hI : Integrable (fun ω =>
        Real.log ‖(noiseMatrix (orderedCleanShift a b L E) δ (volumeNoise a b L ω)).det‖)
        disorderLaw := hm.integrable_comp_of_integrable hi
    exact hI.congr (ae_of_all _ fun ω =>
      congrArg (fun z : ℂ => Real.log ‖z‖) (orderedNoise_det_eq_frozen a b L E δ ω))

end
end PC002675
end PC2675Part13

/- Verified construction module PC2675ParityCore. -/
section PC2675Part14
/-! Solver-authored minimal-import lattice parity facts for PC-2675.
The official Hamiltonian and probability theorem are not asserted here. -/

namespace PC2675ParityCore

abbrev Site := Int × Int

def cut (p : Site) : Site := (p.1+p.2,p.1-p.2)
def uncut (q : Site) : Site := ((q.1+q.2)/2,(q.1-q.2)/2)

theorem cut_parity (p : Site) : (cut p).1 % 2 = (cut p).2 % 2 := by
  simp only [cut]
  omega

theorem uncut_cut (p : Site) : uncut (cut p) = p := by
  cases p
  apply Prod.ext <;> simp only [cut, uncut] <;> omega

theorem cut_uncut (q : Site) (hq : q.1 % 2 = q.2 % 2) : cut (uncut q) = q := by
  apply Prod.ext <;> simp only [cut, uncut] <;> omega

theorem cut_bounds_imply_box (p : Site) (A B : Int)
    (hu : -A ≤ (cut p).1 ∧ (cut p).1 ≤ A) (hv : -B ≤ (cut p).2 ∧ (cut p).2 ≤ B) :
    (-A-B ≤ p.1 ∧ p.1 ≤ A+B) ∧ (-A-B ≤ p.2 ∧ p.2 ≤ A+B) := by
  simp only [cut] at hu hv
  omega

def gridSite (i j L : Int) : Site := (i+j-L,i-j)

theorem gridSite_cut (i j L : Int) :
    cut (gridSite i j L) = (2*i-L,2*j-L) := by
  apply Prod.ext <;> simp only [cut, gridSite] <;> omega

theorem gridSite_bounded (i j L : Int)
    (hi : 0 ≤ i ∧ i ≤ L) (hj : 0 ≤ j ∧ j ≤ L) :
    (-L ≤ (cut (gridSite i j L)).1 ∧ (cut (gridSite i j L)).1 ≤ L) ∧
    (-L ≤ (cut (gridSite i j L)).2 ∧ (cut (gridSite i j L)).2 ≤ L) := by
  rw [gridSite_cut]
  omega

theorem gridSite_injective (i j i' j' L : Int)
    (h : gridSite i j L = gridSite i' j' L) : i=i' ∧ j=j' := by
  have h' := congrArg cut h
  simp only [gridSite_cut,Prod.mk.injEq] at h'
  omega

theorem even_translation_parity (u v k l : Int) (h : u % 2 = v % 2) :
    (u+2*k) % 2 = (v+2*l) % 2 := by omega

theorem pitch_cover (A u : Int) (hA : 0 ≤ A) :
    ∃ k : Int, -A ≤ u-(2*A+2)*k ∧ u-(2*A+2)*k ≤ A+1 := by
  let P : Int := 2*A+2
  have hp : 0 < P := by dsimp [P]; omega
  let k := (u+A)/P
  have hm0 : 0 ≤ (u+A)%P := Int.emod_nonneg _ (Int.ne_of_gt hp)
  have hm1 : (u+A)%P < P := Int.emod_lt_of_pos _ hp
  have h := Int.emod_add_mul_ediv (u+A) P
  refine ⟨k, ?_, ?_⟩
  · change -A ≤ u-P*k
    change (u+A)%P+P*k = u+A at h
    omega
  · change u-P*k ≤ A+1
    change (u+A)%P+P*k = u+A at h
    omega


end PC2675ParityCore
end PC2675Part14

/- Verified construction module PC2675CutCardinality. -/
section PC2675Part15
open PC2675ParityCore

namespace PC002675
noncomputable section

theorem mem_frozen_cut (a b L : ℕ) (p : PC002675.Site) :
    p ∈ domain a b L ↔ |(cut p).1| ≤ (a*L : ℕ) ∧ |(cut p).2| ≤ (b*L : ℕ) := by
  unfold domain
  simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_Icc]
  constructor
  · exact And.right
  · intro h
    have box := cut_bounds_imply_box p (↑(a*L) : ℤ) (↑(b*L) : ℤ)
      (abs_le.mp h.1) (abs_le.mp h.2)
    have rad : (↑((a+b)*L) : ℤ) = (↑(a*L) : ℤ) + (↑(b*L) : ℤ) := by push_cast; ring
    exact ⟨by rw [rad]; simpa only [neg_add_rev, sub_eq_add_neg, add_comm] using box, h⟩

/-- Quotient by two in one cut direction is injective when coupled with the other cut
coordinate: the latter determines the lost parity bit. -/
theorem cut_strip_card_upper (S : Finset PC002675.Site) (A B d : ℕ)
    (hu : ∀ p ∈ S, -(A:ℤ) ≤ (cut p).1 ∧ (cut p).1 ≤ (A:ℤ)+1)
    (hv : ∀ p ∈ S, -(B:ℤ) ≤ (cut p).2 ∧ (cut p).2 ≤ (B:ℤ)+d) :
    S.card ≤ (A+1)*(2*B+d+1) := by
  let f : (↥S) → Fin (A+1) × Fin (2*B+d+1) := fun p =>
    (⟨(((cut p.val).1+(A:ℤ))/2).toNat, by
        obtain ⟨hl,hH⟩ := hu _ p.property
        omega⟩,
      ⟨((cut p.val).2+(B:ℤ)).toNat, by
        obtain ⟨hl,hH⟩ := hv _ p.property
        omega⟩)
  have hf : Function.Injective f := by
    intro p q he
    have h₁ := congrArg (fun z : Fin (A+1) × Fin (2*B+d+1) => z.1.val) he
    have h₂ := congrArg (fun z : Fin (A+1) × Fin (2*B+d+1) => z.2.val) he
    dsimp [f] at h₁ h₂
    obtain ⟨hpL,hpU⟩ := hu _ p.property
    obtain ⟨hqL,hqU⟩ := hu _ q.property
    obtain ⟨hpL',hpU'⟩ := hv _ p.property
    obtain ⟨hqL',hqU'⟩ := hv _ q.property
    have hy : (cut p.val).2 = (cut q.val).2 := by omega
    have hparp := cut_parity p.val
    have hparq := cut_parity q.val
    have hx : (cut p.val).1 = (cut q.val).1 := by omega
    exact Subtype.ext (by
      have hh := congrArg uncut (Prod.ext hx hy : cut p.val = cut q.val)
      simpa only [uncut_cut] using hh)
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] using
    Fintype.card_le_of_injective f hf

/-- Sharp leading cardinal bound. This avoids formalizing any exact alternating remainder. -/
theorem frozen_cut_card_upper (a b L : ℕ) :
    (domain a b L).card ≤ (a*L+1)*(2*(b*L)+1) := by
  have h := cut_strip_card_upper (domain a b L) (a*L) (b*L) 0
    (fun p hp => by
      have hh := abs_le.mp ((mem_frozen_cut a b L p).mp hp).1
      exact ⟨hh.1,by omega⟩)
    (fun p hp => by simpa using abs_le.mp ((mem_frozen_cut a b L p).mp hp).2)
  simpa only [add_zero] using h

/-- For every allowed second cut coordinate, select one parity-correct first coordinate
from each of A consecutive complete pairs. Their physical inverse images are distinct. -/
theorem frozen_cut_card_lower (a b L : ℕ) :
    (a*L)*(2*(b*L)+1) ≤ (domain a b L).card := by
  let A := a*L
  let B := b*L
  let v (j : Fin (2*B+1)) : ℤ := (j.val:ℤ)-(B:ℤ)
  let u (z : Fin A × Fin (2*B+1)) : ℤ := -(A:ℤ) + 2*(z.1.val:ℤ) + (v z.2+(A:ℤ))%2
  have hpar (z : Fin A × Fin (2*B+1)) : u z % 2 = v z.2 % 2 := by
    dsimp [u]
    omega
  let f : Fin A × Fin (2*B+1) → VolumeSite a b L := fun z =>
    ⟨uncut (u z,v z.2), by
      rw [mem_frozen_cut, cut_uncut _ (hpar z)]
      change |u z| ≤ (A:ℤ) ∧ |v z.2| ≤ (B:ℤ)
      have hA := z.1.isLt
      have hB := z.2.isLt
      dsimp only [u,v]
      exact ⟨abs_le.mpr ⟨by omega,by omega⟩,abs_le.mpr ⟨by omega,by omega⟩⟩⟩
  have hf : Function.Injective f := by
    intro p q he
    have hc := congrArg (fun s : VolumeSite a b L => cut s.val) he
    change cut (uncut (u p,v p.2)) = cut (uncut (u q,v q.2)) at hc
    rw [cut_uncut _ (hpar p), cut_uncut _ (hpar q)] at hc
    have h₁ : u p=u q := congrArg Prod.fst hc
    have h₂ : v p.2=v q.2 := congrArg Prod.snd hc
    apply Prod.ext
    · apply Fin.ext
      dsimp only [u] at h₁
      rw [h₂] at h₁
      omega
    · apply Fin.ext
      dsimp only [v] at h₂
      omega
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, A, B] using
    Fintype.card_le_of_injective f hf


end
end PC002675
end PC2675Part15

/- Verified construction module PC2675FrozenVariance. -/
section PC2675Part16
open Filter MeasureTheory ProbabilityTheory Matrix
open PC2675Averaging PC2675Deletion PC2675Fluctuation PC2675ParityCore

namespace PC2675Deletion
noncomputable section

theorem scalarRootSquareBound_nonneg : 0 ≤ scalarRootSquareBound :=
  (variance_nonneg (affineRootLog 1 0) uniformReal).trans
    (affineRootLog_variance one_ne_zero 0)

theorem noise_finite_variance (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (δ : ℝ)
    (hδ : 0 < δ) : variance (logNoiseDet M δ) (productOnsites n) ≤
      (n:ℝ)*scalarRootSquareBound := by
  cases n with
  | zero =>
    have h0 : logNoiseDet M δ = fun _ => 0 := by
      funext v
      simp [logNoiseDet, Matrix.det_isEmpty, Real.log_one]
    rw [h0]
    rw [variance_eq_integral measurable_const.aemeasurable]
    simp
  | succ n =>
    simpa only [Nat.cast_succ] using variance_tensor_centers n (logNoiseDet M δ)
      scalarRootSquareBound (measurable_logNoiseDet M δ) (noise_finite_memLp _ M δ hδ)
      (fun i => ⟨onsiteCenter M i δ, measurable_onsiteCenter M i δ,
        (noise_center_budget M i δ hδ).1, (noise_center_budget M i δ hδ).2⟩)

end
end PC2675Deletion

namespace PC002675
noncomputable section

def frozenLog (a b L : ℕ) (E : ℂ) (δ : ℝ) (ω : Disorder) : ℝ :=
  Real.log ‖(finiteHamiltonian a b L δ ω - E • 1).det‖

theorem frozen_log_measureable (a b L : ℕ) (E : ℂ) (δ : ℝ) :
    Measurable (frozenLog a b L E δ) := by
  have h := (measurable_logNoiseDet (orderedCleanShift a b L E) δ).comp
    (measPres_volumeNoise a b L).measurable
  unfold frozenLog
  simpa only [Function.comp_def, logNoiseDet, orderedNoise_det_eq_frozen] using h

theorem frozen_log_memLp (a b L : ℕ) (E : ℂ) (δ : ℝ) (hδ : 0 < δ) :
    MemLp (frozenLog a b L E δ) 2 disorderLaw := by
  have h := (noise_finite_memLp _ (orderedCleanShift a b L E) δ hδ).comp_measurePreserving
    (measPres_volumeNoise a b L)
  unfold frozenLog
  simpa only [Function.comp_def, logNoiseDet, orderedNoise_det_eq_frozen] using h

theorem frozen_log_variance (a b L : ℕ) (E : ℂ) (δ : ℝ) (hδ : 0 < δ) :
    variance (frozenLog a b L E δ) disorderLaw ≤ ((domain a b L).card:ℝ)*scalarRootSquareBound := by
  have h := noise_finite_variance _ (orderedCleanShift a b L E) δ hδ
  rw [← (measPres_volumeNoise a b L).variance_fun_comp
    (measurable_logNoiseDet (orderedCleanShift a b L E) δ).aemeasurable] at h
  unfold frozenLog
  simpa only [logNoiseDet, orderedNoise_det_eq_frozen, VolumeSite, Fintype.card_coe] using h

theorem frozen_card_pos (a b L : ℕ) : 0 < (domain a b L).card :=
  Finset.card_pos.mpr ⟨(0,0), (mem_frozen_cut a b L (0,0)).mpr (by simp [cut]; constructor <;> positivity)⟩

theorem frozen_card_ge_quadratic (a b L : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ((L:ℝ)+1)^2 ≤ 4*((domain a b L).card:ℝ) := by
  by_cases hz : L=0
  · subst L
    have h : (1:ℝ) ≤ ((domain a b 0).card:ℝ) := by
      exact_mod_cast (show 1 ≤ (domain a b 0).card by exact frozen_card_pos a b 0)
    simp only [Nat.cast_zero, zero_add, one_pow]
    linarith only [h]
  · have hL' : 0 < L := Nat.pos_of_ne_zero hz
    have hL : (1:ℝ) ≤ L := by exact_mod_cast hL'
    have hA : L ≤ a*L := Nat.le_mul_of_pos_left L ha
    have hB0 : L ≤ b*L := Nat.le_mul_of_pos_left L hb
    have hB : L ≤ 2*(b*L)+1 := by omega
    have hN : (L:ℝ)^2 ≤ ((domain a b L).card:ℝ) := by
      have h := (Nat.mul_le_mul hA hB).trans (frozen_cut_card_lower a b L)
      rw [pow_two]
      exact_mod_cast h
    have hs : ((L:ℝ)+1)^2 ≤ (2*(L:ℝ))^2 := by
      gcongr
      linarith only [hL]
    nlinarith only [hs,hN]

def frozenLogPotential (a b L : ℕ) (E : ℂ) (δ : ℝ) (ω : Disorder) : ℝ :=
  (((domain a b L).card:ℝ)⁻¹)*frozenLog a b L E δ ω

theorem frozen_potential_memLp (a b L : ℕ) (E : ℂ) (δ : ℝ) (hδ : 0 < δ) :
    MemLp (frozenLogPotential a b L E δ) 2 disorderLaw :=
  (frozen_log_memLp a b L E δ hδ).const_mul _

theorem frozen_potential_variance (a b L : ℕ) (ha : 0 < a) (hb : 0 < b)
    (E : ℂ) (δ : ℝ) (hδ : 0 < δ) :
    variance (frozenLogPotential a b L E δ) disorderLaw ≤
      (4*scalarRootSquareBound)/((L:ℝ)+1)^2 := by
  let N := ((domain a b L).card : ℝ)
  let K := scalarRootSquareBound
  have hn : 0 < N := by
    change (0:ℝ) < ((domain a b L).card:ℝ)
    exact_mod_cast frozen_card_pos a b L
  have hK : 0 ≤ K := scalarRootSquareBound_nonneg
  unfold frozenLogPotential
  rw [variance_const_mul]
  change (N⁻¹)^2 * variance (frozenLog a b L E δ) disorderLaw ≤ 4*K/((L:ℝ)+1)^2
  calc
    _ ≤ (N⁻¹)^2*(N*K) := mul_le_mul_of_nonneg_left (frozen_log_variance a b L E δ hδ) (sq_nonneg _)
    _ = K/N := by field_simp [hn.ne']
    _ ≤ 4*K/((L:ℝ)+1)^2 := by
      apply (div_le_div_iff₀ hn (sq_pos_of_pos (by positivity))).2
      calc
        K*((L:ℝ)+1)^2 ≤ K*(4*N) := mul_le_mul_of_nonneg_left (frozen_card_ge_quadratic a b L ha hb) hK
        _ = 4*K*N := by ring

end
end PC002675
end PC2675Part16

/- Verified construction module PC2675PackingLimit. -/
section PC2675Part17
open Filter Set
open scoped BigOperators Topology

namespace PC2675Pressure
noncomputable section

section Packing
variable {V I : Type*} [DecidableEq V]
variable {Hop : Type*} [Zero Hop]

/-- Disjoint physical site sets with no matrix entry connecting the two, in either direction. -/
def IsSeparated (hop : V → V → Hop) (s t : Finset V) : Prop :=
  Disjoint s t ∧ ∀ p ∈ s, ∀ q ∈ t, hop p q = 0 ∧ hop q p = 0

/-- A finite log pressure with the exact deletion penalty already removed.
The physical pressure must be shown to have these properties before using any limits. -/
structure SeparatedPressure (hop : V → V → Hop) where
  value : Finset V → ℝ
  empty_eq : value ∅ = 0
  mono : Monotone value
  union_eq : ∀ {s t}, IsSeparated hop s t → value (s ∪ t) = value s + value t

theorem SeparatedPressure.nonneg {hop : V → V → Hop} (P : SeparatedPressure hop)
    (s : Finset V) : 0 ≤ P.value s :=
  by simpa only [P.empty_eq] using P.mono (Finset.empty_subset s)

theorem SeparatedPressure.biUnion_eq_sum {hop : V → V → Hop} (P : SeparatedPressure hop)
    (labels : Finset I) (core : I → Finset V)
    (hclose : ∀ i ∈ labels, ∀ j ∈ labels, i ≠ j → IsSeparated hop (core i) (core j)) :
    P.value (labels.biUnion core) = ∑ i ∈ labels, P.value (core i) := by
  classical
  induction labels using Finset.induction_on with
  | empty => simp [P.empty_eq]
  | insert i J hi ih =>
    have hi' : i ∈ insert i J := Finset.mem_insert_self i J
    have hsub {j} (hj : j ∈ J) : j ∈ insert i J := Finset.mem_insert_of_mem hj
    have hpair (j) (hj : j ∈ J) : IsSeparated hop (core i) (core j) :=
      hclose i hi' j (hsub hj) (fun he => hi (he.symm ▸ hj))
    have hcross : IsSeparated hop (core i) (J.biUnion core) := by
      refine ⟨(Finset.disjoint_biUnion_right _ _ _).2 fun j hj => (hpair j hj).1, ?_⟩
      intro p hp q hq
      obtain ⟨j, hj, hqj⟩ := Finset.mem_biUnion.mp hq
      exact (hpair j hj).2 p hp q hqj
    rw [Finset.biUnion_insert, P.union_eq hcross, Finset.sum_insert hi]
    congr 1
    exact ih (fun j hj k hk hne => hclose j (hsub hj) k (hsub hk) hne)

/-- Each covered inner site belongs to a candidate cell of capacity §m§. Each cell has one
allowed core of pressure §p≥0§. An upper bound on cell capacity suffices; exact cell counts
are not needed to infer the normalized lower bound. -/
theorem pressure_ge_inner_fraction {hop : V → V → Hop} (P : SeparatedPressure hop)
    (S inner : Finset V) (labels : Finset I) (cell core : I → Finset V)
    (m : ℕ) (hm : 0 < m) (hS : S.Nonempty) (p : ℝ) (hp : 0 ≤ p)
    (hcover : inner ⊆ labels.biUnion cell)
    (hcapacity : ∀ i ∈ labels, (cell i).card ≤ m)
    (hplace : labels.biUnion core ⊆ S)
    (hclose : ∀ i ∈ labels, ∀ j ∈ labels, i ≠ j → IsSeparated hop (core i) (core j))
    (hweight : ∀ i ∈ labels, P.value (core i) = p) :
    (inner.card : ℝ) / (S.card : ℝ) * (p / (m : ℝ)) ≤ P.value S / (S.card : ℝ) := by
  classical
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hS' : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hS
  have hcount : (inner.card : ℝ) ≤ (labels.card : ℝ) * (m : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcover).trans
      (Finset.card_biUnion_le_card_mul labels cell m hcapacity)
  have hsum : (∑ i ∈ labels, P.value (core i)) = (labels.card : ℝ) * p := by
    rw [Finset.sum_congr rfl hweight]
    simp [nsmul_eq_mul]
  have hP : (labels.card : ℝ) * p ≤ P.value S := by
    rw [← hsum, ← P.biUnion_eq_sum labels core hclose]
    exact P.mono hplace
  calc
    (inner.card : ℝ) / (S.card : ℝ) * (p / (m : ℝ)) =
      ((inner.card : ℝ) / (m : ℝ) * p) / (S.card : ℝ) := by ring
    _ ≤ ((labels.card : ℝ) * p) / (S.card : ℝ) := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((div_le_iff₀ hm').2 hcount) hp) hS'.le
    _ ≤ _ := div_le_div_of_nonneg_right hP hS'.le

end Packing

section Limits

private theorem squeeze_by_buffered_tiles
    (value tiles upperWeight : ℕ → ℝ) (innerWeight : ℕ → ℕ → ℝ)
    (hUpperWeight : Tendsto upperWeight atTop (𝓝 1))
    (hInnerWeight : ∀ n, Tendsto (innerWeight n) atTop (𝓝 1))
    (hUpper : ∀ᶠ L in atTop, value L ≤ upperWeight L * sSup (Set.range tiles))
    (hLower : ∀ n, ∀ᶠ L in atTop, innerWeight n L * tiles n ≤ value L) :
    Tendsto value atTop (𝓝 (sSup (Set.range tiles))) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro r hr
    obtain ⟨_, ⟨n,rfl⟩, hn⟩ := exists_lt_of_lt_csSup (Set.range_nonempty tiles) hr
    have hconst : Tendsto (fun _ : ℕ => tiles n) atTop (𝓝 (tiles n)) := tendsto_const_nhds
    have ht : Tendsto (fun L => innerWeight n L * tiles n) atTop (𝓝 (tiles n)) := by
      simpa only [one_mul] using (hInnerWeight n).mul hconst
    filter_upwards [(tendsto_order.mp ht).1 r hn, hLower n] with L hlh hl
    exact hlh.trans_le hl
  · intro r hr
    have hconst : Tendsto (fun _ : ℕ => sSup (Set.range tiles)) atTop
        (𝓝 (sSup (Set.range tiles))) := tendsto_const_nhds
    have ht : Tendsto (fun L => upperWeight L * sSup (Set.range tiles)) atTop
        (𝓝 (sSup (Set.range tiles))) := by
      simpa only [one_mul] using hUpperWeight.mul hconst
    filter_upwards [hUpper, (tendsto_order.mp ht).2 r hr] with L hu hv
    exact hu.trans_lt hv

/-- Two comparisons suffice. The inputs encode the geometry of actual buffered tiles:
squares in both target shapes, and tilted cells back in asymptotically large squares.
§cutCapacityRatio L§ is pitched cut-cell capacity divided by physical rhombus cardinality.
No shape independence or limiting potential is assumed. -/
theorem equal_pressure_of_two_buffered_packs
    (axisValue cutValue axisTiles axisCapacityRatio cutCapacityRatio : ℕ → ℝ)
    (axisInAxis axisInCut cutInAxis : ℕ → ℕ → ℝ)
    (hAxisCapacity : Tendsto axisCapacityRatio atTop (𝓝 1))
    (hCutCapacity : Tendsto cutCapacityRatio atTop (𝓝 1))
    (hCutCapPos : ∀ L, 0 < cutCapacityRatio L)
    (hAxisInAxis : ∀ n, Tendsto (axisInAxis n) atTop (𝓝 1))
    (hAxisInCut : ∀ n, Tendsto (axisInCut n) atTop (𝓝 1))
    (hCutInAxis : ∀ L, Tendsto (cutInAxis L) atTop (𝓝 1))
    (hAxisUpper : ∀ᶠ L in atTop,
      axisValue L ≤ axisCapacityRatio L * sSup (Set.range axisTiles))
    (hSquareLower : ∀ n, ∀ᶠ L in atTop, axisInAxis n L * axisTiles n ≤ axisValue L)
    (hCutLower : ∀ n, ∀ᶠ L in atTop, axisInCut n L * axisTiles n ≤ cutValue L)
    (hReverse : ∀ L, ∀ᶠ M in atTop,
      cutInAxis L M * (cutValue L / cutCapacityRatio L) ≤ axisValue M) :
    Tendsto axisValue atTop (𝓝 (sSup (Set.range axisTiles))) ∧
    Tendsto cutValue atTop (𝓝 (sSup (Set.range axisTiles))) := by
  have hAxis := squeeze_by_buffered_tiles axisValue axisTiles axisCapacityRatio axisInAxis
    hAxisCapacity hAxisInAxis hAxisUpper hSquareLower
  have hCutUpper (L) : cutValue L ≤ cutCapacityRatio L * sSup (Set.range axisTiles) := by
    have hconst : Tendsto (fun _ : ℕ => cutValue L / cutCapacityRatio L)
        atTop (𝓝 (cutValue L / cutCapacityRatio L)) := tendsto_const_nhds
    have hg : Tendsto (fun M => cutInAxis L M * (cutValue L / cutCapacityRatio L))
        atTop (𝓝 (cutValue L / cutCapacityRatio L)) := by
      simpa only [one_mul] using (hCutInAxis L).mul hconst
    have hh := le_of_tendsto_of_tendsto hg hAxis (hReverse L)
    simpa only [mul_comm] using (div_le_iff₀ (hCutCapPos L)).mp hh
  exact ⟨hAxis, squeeze_by_buffered_tiles cutValue axisTiles cutCapacityRatio axisInCut
    hCutCapacity hAxisInCut (Eventually.of_forall hCutUpper) hCutLower⟩

end Limits


end
end PC2675Pressure
end PC2675Part17

/- Verified construction module PC2675SitePressure. -/
section PC2675Part18
open Filter MeasureTheory Matrix
open PC2675Averaging PC2675Deletion

namespace PC002675
noncomputable section

/-- The actual open matrix on an arbitrary physical finite set, at energy E.
The diagonal term is the real onsite disorder minus the complex spectral parameter. -/
def sitePencil (S : Finset Site) (E : ℂ) (δ : ℝ) (ω : Disorder) : Matrix S S ℂ :=
  Matrix.of fun p q => hopping p.val q.val +
    if p = q then ((δ*ω p.val : ℝ) : ℂ) - E else 0

theorem sitePencil_eq_frozen (a b L : ℕ) (E : ℂ) (δ : ℝ) (ω : Disorder) :
    sitePencil (domain a b L) E δ ω = finiteHamiltonian a b L δ ω - E • 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [sitePencil, finiteHamiltonian, ← add_sub_assoc]
  · simp [sitePencil, finiteHamiltonian, h, Matrix.diagonal_apply_ne, Matrix.one_apply]

def siteOrderedClean {S : Finset Site} {n : ℕ} (e : Fin n ≃ S) (E : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => hopping (e i).val (e j).val + if i = j then -E else 0

def siteSample {S : Finset Site} {n : ℕ} (e : Fin n ≃ S) (ω : Disorder) (i : Fin n) : ℝ :=
  ω (e i).val

theorem measPres_siteSample {S : Finset Site} {n : ℕ} (e : Fin n ≃ S) :
    MeasurePreserving (siteSample e) disorderLaw (productOnsites n) := by
  let f : Fin n → Site := fun i => (e i).val
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  refine ⟨measurable_pi_iff.2 (fun i => measurable_pi_apply (f i)), ?_⟩
  change (Measure.infinitePi (fun _ : Site => unitUniform)).map (fun ω i => ω (f i)) =
    Measure.pi (fun _ : Fin n => uniformReal)
  rw [Measure.map_infinitePi_infinitePi_of_inj hf, Measure.infinitePi_eq_pi]
  rfl

theorem siteNoise_det_eq {S : Finset Site} {n : ℕ} (e : Fin n ≃ S)
    (E : ℂ) (δ : ℝ) (ω : Disorder) :
    (noiseMatrix (siteOrderedClean e E) δ (siteSample e ω)).det =
      (sitePencil S E δ ω).det := by
  have hM : noiseMatrix (siteOrderedClean e E) δ (siteSample e ω) =
      (sitePencil S E δ ω).submatrix e e := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [noiseMatrix, siteOrderedClean, siteSample, sitePencil, Matrix.submatrix_apply,
        sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
    · have h : e i ≠ e j := fun h => hij (e.injective h)
      simp [noiseMatrix, siteOrderedClean, siteSample, sitePencil,
        Matrix.submatrix_apply, Matrix.diagonal_apply_ne, hij, h]
  exact (congrArg Matrix.det hM).trans (Matrix.det_submatrix_equiv_self e _)

def siteLog (S : Finset Site) (E : ℂ) (δ : ℝ) (ω : Disorder) : ℝ :=
  Real.log ‖(sitePencil S E δ ω).det‖

theorem sitePencil_finite_basic (S : Finset Site) (E : ℂ) (δ : ℝ) (hδ : 0 < δ) :
    (∀ᵐ ω ∂disorderLaw, (sitePencil S E δ ω).det ≠ 0) ∧
      Integrable (siteLog S E δ) disorderLaw := by
  let e : Fin (Fintype.card (↥S)) ≃ S := (Fintype.equivFin (↥S)).symm
  obtain ⟨hn,hi⟩ := noise_finite_basic _ (siteOrderedClean e E) δ hδ
  have hm := measPres_siteSample e
  refine ⟨?_, ?_⟩
  · have hN : ∀ᵐ ω ∂disorderLaw,
        (noiseMatrix (siteOrderedClean e E) δ (siteSample e ω)).det ≠ 0 :=
      hm.quasiMeasurePreserving.ae hn
    filter_upwards [hN] with ω hω
    rw [← siteNoise_det_eq e E δ ω]
    exact hω
  · have hI : Integrable (fun ω => logNoiseDet (siteOrderedClean e E) δ (siteSample e ω))
        disorderLaw := hm.integrable_comp_of_integrable hi
    exact hI.congr (ae_of_all _ fun ω =>
      congrArg (fun z : ℂ => Real.log ‖z‖) (siteNoise_det_eq e E δ ω))

def siteExpected (S : Finset Site) (E : ℂ) (δ : ℝ) : ℝ :=
  ∫ ω, siteLog S E δ ω ∂disorderLaw

theorem siteExpected_ordered {S : Finset Site} {n : ℕ} (e : Fin n ≃ S) (E : ℂ) (δ : ℝ) :
    siteExpected S E δ = ∫ v, logNoiseDet (siteOrderedClean e E) δ v ∂productOnsites n := by
  have hm := measPres_siteSample e
  calc
    siteExpected S E δ = ∫ ω, logNoiseDet (siteOrderedClean e E) δ (siteSample e ω) ∂disorderLaw :=
      integral_congr_ae (ae_of_all _ fun ω =>
        congrArg (fun z : ℂ => Real.log ‖z‖) (siteNoise_det_eq e E δ ω).symm)
    _ = _ := by
      rw [← hm.map_eq]
      exact (integral_map hm.measurable.aemeasurable
        (measurable_logNoiseDet (siteOrderedClean e E) δ).aestronglyMeasurable).symm

/-- There is no independence step: direct-sum factorization is pointwise on the same field. -/
theorem sitePencil_union_det (S T : Finset Site) (E : ℂ) (δ : ℝ) (ω : Disorder)
    (hsep : PC2675Pressure.IsSeparated hopping S T) :
    (sitePencil (S ∪ T) E δ ω).det =
    (sitePencil S E δ ω).det * (sitePencil T E δ ω).det := by
  let e := Equiv.Finset.union S T hsep.1
  have hm : (sitePencil (S ∪ T) E δ ω).submatrix e e =
      Matrix.fromBlocks (sitePencil S E δ ω) 0 0 (sitePencil T E δ ω) := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · have he : e (Sum.inl i) = e (Sum.inl j) ↔ i=j :=
        ⟨fun h => Sum.inl.inj (e.injective h), fun h => by rw [h]⟩
      simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁,
        sitePencil, Matrix.of_apply, he]
      rfl
    · have he : e (Sum.inl i) ≠ e (Sum.inr j) := by
        intro h
        cases e.injective h
      simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
        sitePencil, Matrix.of_apply, ite_eq_right he, add_zero]
      simpa only [e, Equiv.Finset.union_inl, Equiv.Finset.union_inr] using
        (hsep.2 i.val i.property j.val j.property).1
    · have he : e (Sum.inr i) ≠ e (Sum.inl j) := by
        intro h
        cases e.injective h
      simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
        sitePencil, Matrix.of_apply, ite_eq_right he, add_zero]
      simpa only [e, Equiv.Finset.union_inl, Equiv.Finset.union_inr] using
        (hsep.2 j.val j.property i.val i.property).2
    · have he : e (Sum.inr i) = e (Sum.inr j) ↔ i=j :=
        ⟨fun h => Sum.inr.inj (e.injective h), fun h => by rw [h]⟩
      simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂,
        sitePencil, Matrix.of_apply, he]
      rfl
  rw [← Matrix.det_submatrix_equiv_self e (sitePencil (S ∪ T) E δ ω), hm,
    Matrix.det_fromBlocks_zero₂₁]

theorem siteExpected_union (S T : Finset Site) (E : ℂ) (δ : ℝ) (hδ : 0 < δ)
    (hsep : PC2675Pressure.IsSeparated hopping S T) :
    siteExpected (S ∪ T) E δ = siteExpected S E δ + siteExpected T E δ := by
  obtain ⟨hs,hS⟩ := sitePencil_finite_basic S E δ hδ
  obtain ⟨ht,hT⟩ := sitePencil_finite_basic T E δ hδ
  have hAE : siteLog (S ∪ T) E δ =ᵐ[disorderLaw] (fun ω => siteLog S E δ ω + siteLog T E δ ω) := by
    filter_upwards [hs,ht] with ω hnS hnT
    simp only [siteLog, sitePencil_union_det S T E δ ω hsep, norm_mul,
      Real.log_mul (norm_ne_zero_iff.mpr hnS) (norm_ne_zero_iff.mpr hnT)]
  exact (integral_congr_ae hAE).trans (integral_add hS hT)

def sitePressure (S : Finset Site) (E : ℂ) (δ : ℝ) : ℝ :=
  siteExpected S E δ - (S.card : ℝ) * (Real.log δ-1)

theorem sitePressure_union (S T : Finset Site) (E : ℂ) (δ : ℝ) (hδ : 0 < δ)
    (hsep : PC2675Pressure.IsSeparated hopping S T) :
    sitePressure (S ∪ T) E δ = sitePressure S E δ + sitePressure T E δ := by
  simp only [sitePressure, siteExpected_union S T E δ hδ hsep,
    Finset.card_union_of_disjoint hsep.1, Nat.cast_add]
  ring


end
end PC002675
end PC2675Part18

/- Verified construction module PC2675SiteDelete. -/
section PC2675Part19
open Filter MeasureTheory Matrix
open PC2675Deletion

namespace PC002675

noncomputable section

/-- Deleting a physical site corresponds to deleting its index in any finite enumeration. -/
def deleteSiteOrdering {S : Finset Site} {n : ℕ} (e : Fin (n+1) ≃ S) {x : Site} (hx : x ∈ S) :
    Fin n ≃ (S.erase x : Finset Site) := by
  let i := e.symm ⟨x,hx⟩
  let f : Fin n → ↑(S.erase x) := fun j => ⟨(e (i.succAbove j)).val, by
    refine Finset.mem_erase.mpr ⟨?_, (e (i.succAbove j)).property⟩
    intro h
    have hm : e (i.succAbove j) = e i := by
      apply Subtype.ext
      simpa [i] using h
    exact i.succAbove_ne j (e.injective hm)⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro j k h
    have hv : (e (i.succAbove j)).val = (e (i.succAbove k)).val :=
      congrArg (fun q : (S.erase x : Finset Site) => q.val) h
    exact Fin.succAbove_right_injective (p := i) (e.injective (Subtype.ext hv))
  · intro q
    let p : S := ⟨q.val, (Finset.mem_erase.mp q.property).2⟩
    have hn : e.symm p ≠ i := by
      intro h
      have he : p = (⟨x,hx⟩ : S) := (e.symm.injective h)
      exact (Finset.mem_erase.mp q.property).1 (congrArg Subtype.val he)
    obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq hn
    refine ⟨j, Subtype.ext ?_⟩
    change (e (i.succAbove j)).val = q.val
    rw [hj, e.apply_symm_apply]

theorem siteOrderedClean_erase {S : Finset Site} {n : ℕ} (e : Fin (n+1) ≃ S)
    {x : Site} (hx : x ∈ S) (E : ℂ) :
    let i := e.symm ⟨x,hx⟩
    (siteOrderedClean e E).submatrix i.succAbove i.succAbove =
      siteOrderedClean (deleteSiteOrdering e hx) E := by
  let i := e.symm ⟨x,hx⟩
  ext j k
  simp only [siteOrderedClean, Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove_right_inj]
  rfl

theorem siteExpected_erase_lower (S : Finset Site) (E : ℂ) (δ : ℝ) (hδ : 0 < δ)
    {x : Site} (hx : x ∈ S) :
    siteExpected (S.erase x) E δ + Real.log δ - 1 ≤ siteExpected S E δ := by
  have hNz : Fintype.card (↥S) ≠ 0 := by
    rw [Fintype.card_coe]
    exact (Finset.card_pos.mpr ⟨x,hx⟩).ne'
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hNz
  let e : Fin (n+1) ≃ S := (Fintype.equivFinOfCardEq hn).symm
  let i := e.symm ⟨x,hx⟩
  have h := noise_expected_delete (siteOrderedClean e E) i δ hδ
  rw [siteExpected_ordered (deleteSiteOrdering e hx), siteExpected_ordered e]
  have hN : (siteOrderedClean e E).submatrix i.succAbove i.succAbove =
      siteOrderedClean (deleteSiteOrdering e hx) E := siteOrderedClean_erase e hx E
  rw [hN] at h
  exact h

theorem sitePressure_erase_le (S : Finset Site) (E : ℂ) (δ : ℝ) (hδ : 0 < δ)
    {x : Site} (hx : x ∈ S) :
    sitePressure (S.erase x) E δ ≤ sitePressure S E δ := by
  have h := siteExpected_erase_lower S E δ hδ hx
  unfold sitePressure
  rw [Finset.cast_card_erase_of_mem hx, sub_mul, one_mul]
  linarith only [h]

theorem sitePressure_empty (E : ℂ) (δ : ℝ) : sitePressure ∅ E δ = 0 := by
  letI : IsEmpty (↥(∅ : Finset Site)) := ⟨fun x => Finset.notMem_empty _ x.property⟩
  simp [sitePressure, siteExpected, siteLog, Matrix.det_isEmpty]

theorem sitePressure_mono (E : ℂ) (δ : ℝ) (hδ : 0 < δ) :
    Monotone fun S : Finset Site => sitePressure S E δ := by
  have h (T : Finset Site) : ∀ S ⊆ T, sitePressure S E δ ≤ sitePressure T E δ := by
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      intro S hs
      by_cases hEq : S = T
      · subst S
        exact le_rfl
      have hx : ∃ x ∈ T, x ∉ S := by
        by_contra! h
        exact hEq (Finset.Subset.antisymm hs h)
      obtain ⟨x,hx,hxn⟩ := hx
      have hsub : S ⊆ T.erase x := by
        intro y hy
        exact Finset.mem_erase.mpr ⟨fun he => hxn (he ▸ hy), hs hy⟩
      exact (ih (T.erase x) (Finset.erase_ssubset hx) S hsub).trans
        (sitePressure_erase_le T E δ hδ hx)
  exact fun _ _ hST => h _ _ hST

/-- Physical instance of the pressure object used by the verified packing theorem. -/
def exactSeparatedPressure (E : ℂ) (δ : ℝ) (hδ : 0 < δ) :
    PC2675Pressure.SeparatedPressure hopping where
  value S := sitePressure S E δ
  empty_eq := sitePressure_empty E δ
  mono := sitePressure_mono E δ hδ
  union_eq h := sitePressure_union _ _ E δ hδ h


end
end PC002675
end PC2675Part19

/- Verified construction module PC2675SiteTranslate. -/
section PC2675Part20
open Filter MeasureTheory Matrix
open PC2675Deletion

namespace PC002675
noncomputable section

/-- Translate in physical coordinates, without any quotient lattice convention. -/
def siteShift (t : Site) : Site ↪ Site where
  toFun p := (p.1+t.1, p.2+t.2)
  inj' := by
    intro p q h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    apply Prod.ext
    · exact add_right_cancel hx
    · exact add_right_cancel hy

def shiftedNoise (t : Site) (ω : Disorder) : Disorder :=
  fun p => ω (siteShift t p)

theorem hopping_siteShift (t p q : Site) :
    hopping (siteShift t p) (siteShift t q) = hopping p q := by
  have hs (p : Site) : siteShift t p = (p.1+t.1, p.2+t.2) := rfl
  simp only [hopping, hs, add_sub_add_right_eq_sub, add_right_cancel_iff]

theorem measPres_shiftedNoise (t : Site) : MeasurePreserving (shiftedNoise t) disorderLaw disorderLaw := by
  refine ⟨measurable_pi_iff.2 fun p => measurable_pi_apply (siteShift t p), ?_⟩
  unfold disorderLaw shiftedNoise
  exact Measure.map_infinitePi_infinitePi_of_inj (siteShift t).injective

theorem sitePencil_shift_det (S : Finset Site) (E : ℂ) (δ : ℝ) (t : Site) (ω : Disorder) :
    (sitePencil (S.map (siteShift t)) E δ ω).det = (sitePencil S E δ (shiftedNoise t ω)).det := by
  let e := Finset.equivMap (siteShift t) S
  have he (i : S) : (e i).val = siteShift t i.val := rfl
  have hm : (sitePencil (S.map (siteShift t)) E δ ω).submatrix e e =
      sitePencil S E δ (shiftedNoise t ω) := by
    ext i j
    have hij : e i = e j ↔ i=j := e.injective.eq_iff
    simp only [sitePencil, Matrix.submatrix_apply, Matrix.of_apply, he, hij, hopping_siteShift,
      shiftedNoise]
  rw [← Matrix.det_submatrix_equiv_self e (sitePencil (S.map (siteShift t)) E δ ω), hm]

theorem siteExpected_shift (S : Finset Site) (E : ℂ) (δ : ℝ) (t : Site) :
    siteExpected (S.map (siteShift t)) E δ = siteExpected S E δ := by
  have hm := measPres_shiftedNoise t
  have hM : Measurable (siteLog S E δ) := by
    let e : Fin (Fintype.card (↥S)) ≃ S := (Fintype.equivFin (↥S)).symm
    have heq : siteLog S E δ = logNoiseDet (siteOrderedClean e E) δ ∘ siteSample e := by
      funext ω
      exact congrArg (fun z : ℂ => Real.log ‖z‖) (siteNoise_det_eq e E δ ω).symm
    rw [heq]
    exact (measurable_logNoiseDet _ _).comp (measPres_siteSample e).measurable
  calc
    siteExpected (S.map (siteShift t)) E δ = ∫ ω, siteLog S E δ (shiftedNoise t ω) ∂disorderLaw :=
      integral_congr_ae (ae_of_all _ fun ω =>
        congrArg (fun z : ℂ => Real.log ‖z‖) (sitePencil_shift_det S E δ t ω))
    _ = ∫ ω, siteLog S E δ ω ∂Measure.map (shiftedNoise t) disorderLaw :=
      (integral_map (μ := disorderLaw) hm.measurable.aemeasurable hM.aestronglyMeasurable).symm
    _ = siteExpected S E δ := by rw [hm.map_eq]; rfl

theorem sitePressure_shift (S : Finset Site) (E : ℂ) (δ : ℝ) (t : Site) :
    sitePressure (S.map (siteShift t)) E δ = sitePressure S E δ := by
  simp only [sitePressure, siteExpected_shift, Finset.card_map]


end
end PC002675
end PC2675Part20

/- Verified construction module PC2675PitchGeometry. -/
section PC2675Part21
open PC2675ParityCore

namespace PC2675Pressure

/-- Quotient labels are used only to enumerate the finitely many complete pitch cells which
intersect the inset. Negative site coordinates use Euclidean, not truncated, division. -/
def axisCell (B : ℤ) (p : Site) : Site := (p.1/B, p.2/B)

def cutCell (A B : ℤ) (p : Site) : Site :=
  (((cut p).1 + A)/(2*A+2), ((cut p).2 + B)/(2*B+2))

theorem same_quotient_displacement {x y k : ℤ} (hk : 0 < k) (h : x/k = y/k) :
    |x-y| ≤ k-1 := by
  have hxl := Int.emod_nonneg x (ne_of_gt hk)
  have hxu := Int.emod_lt_of_pos x hk
  have hyl := Int.emod_nonneg y (ne_of_gt hk)
  have hyu := Int.emod_lt_of_pos y hk
  have hx := Int.emod_add_mul_ediv x k
  have hy := Int.emod_add_mul_ediv y k
  rw [h] at hx
  exact abs_le.mpr ⟨by omega, by omega⟩

theorem same_axis_cell (B : ℤ) (hB : 0 < B) {p q : Site} (hq : axisCell B p = axisCell B q) :
    |q.1-p.1| ≤ B-1 ∧ |q.2-p.2| ≤ B-1 :=
  ⟨same_quotient_displacement hB (congrArg Prod.fst hq).symm,
    same_quotient_displacement hB (congrArg Prod.snd hq).symm⟩

/-- A whole axis pitch cell containing a point in the inset rhombus is inside the rhombus. -/
theorem axisCell_meets_inner_cut (a b L B : ℤ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hB : 0 < B) (p q : Site) (hc : axisCell B p = axisCell B q)
    (hp : |(cut p).1| ≤ a*(L-2*B) ∧ |(cut p).2| ≤ b*(L-2*B)) :
    |(cut q).1| ≤ a*L ∧ |(cut q).2| ≤ b*L := by
  obtain ⟨hdx,hdy⟩ := same_axis_cell B hB hc
  have hx := abs_le.mp hdx
  have hy := abs_le.mp hdy
  have hpx := abs_le.mp hp.1
  have hpy := abs_le.mp hp.2
  have haB : B ≤ a*B := by simpa only [one_mul] using mul_le_mul_of_nonneg_right ha hB.le
  have hbB : B ≤ b*B := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hb hB.le
  simp only [cut] at hpx hpy ⊢
  constructor
  · apply abs_le.mpr
    constructor <;> nlinarith only [hx.1, hx.2, hy.1, hy.2, hpx.1, hpx.2, haB]
  · apply abs_le.mpr
    constructor <;> nlinarith only [hx.1, hx.2, hy.1, hy.2, hpy.1, hpy.2, hbB]

/-- Sites in a single tilted pitch cell are never farther than A+B+1 in a physical coordinate. -/
theorem same_cut_cell_physical_displacement (A B : ℤ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {p q : Site} (hc : cutCell A B p = cutCell A B q) :
    |q.1-p.1| ≤ A+B+1 ∧ |q.2-p.2| ≤ A+B+1 := by
  have hu : |((cut q).1+A)-((cut p).1+A)| ≤ (2*A+2)-1 :=
    same_quotient_displacement (by omega) (congrArg Prod.fst hc).symm
  have hv : |((cut q).2+B)-((cut p).2+B)| ≤ (2*B+2)-1 :=
    same_quotient_displacement (by omega) (congrArg Prod.snd hc).symm
  have hu' := abs_le.mp hu
  have hv' := abs_le.mp hv
  simp only [cut] at hu' hv'
  exact ⟨abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩

/-- A whole tilted pitch cell containing a point in the square inset lies in the axis square. -/
theorem cutCell_meets_inner_square (A B M : ℤ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (p q : Site) (hc : cutCell A B p = cutCell A B q)
    (hx : A+B+1 ≤ p.1 ∧ p.1 < M-(A+B+1))
    (hy : A+B+1 ≤ p.2 ∧ p.2 < M-(A+B+1)) :
    (0 ≤ q.1 ∧ q.1 < M) ∧ (0 ≤ q.2 ∧ q.2 < M) := by
  obtain ⟨hdx,hdy⟩ := same_cut_cell_physical_displacement A B hA hB hc
  have hx' := abs_le.mp hdx
  have hy' := abs_le.mp hdy
  constructor <;> constructor <;> omega


end PC2675Pressure
end PC2675Part21

/- Verified construction module PC2675AxisTiles. -/
section PC2675Part22
open Filter MeasureTheory Matrix Set
open PC2675Pressure

namespace PC002675
noncomputable section

def axisSquare (n : ℕ) : Finset Site :=
  (Finset.Ico (0:ℤ) (n:ℤ)).product (Finset.Ico (0:ℤ) (n:ℤ))

theorem mem_axisSquare {p : Site} {n : ℕ} :
    p ∈ axisSquare n ↔ (0 ≤ p.1 ∧ p.1 < (n:ℤ)) ∧ (0 ≤ p.2 ∧ p.2 < (n:ℤ)) := by
  simp [axisSquare]

@[simp] theorem axisSquare_card (n : ℕ) : (axisSquare n).card = n^2 := by
  simp [axisSquare, Int.card_Ico, pow_two]

theorem axisSquare_mono : Monotone axisSquare := by
  intro n m h p hp
  obtain ⟨⟨hx,hX⟩,⟨hy,hY⟩⟩ := mem_axisSquare.mp hp
  have hc : (n:ℤ) ≤ (m:ℤ) := by exact_mod_cast h
  exact mem_axisSquare.mpr ⟨⟨hx,hX.trans_le hc⟩,⟨hy,hY.trans_le hc⟩⟩

def axisPitchOrigin (B : ℕ) (k : Site) : Site := ((B:ℤ)*k.1,(B:ℤ)*k.2)
def axisPitchCell (B : ℕ) (k : Site) : Finset Site :=
  (axisSquare B).map (siteShift (axisPitchOrigin B k))
def axisPitchCore (B : ℕ) (k : Site) : Finset Site :=
  (axisSquare (B-1)).map (siteShift (axisPitchOrigin B k))

private theorem eq_div_of_residual {x k P : ℤ} (hP : 0 < P)
    (hl : 0 ≤ x-P*k) (hu : x-P*k < P) : x/P=k := by
  have hn := Int.emod_nonneg x (ne_of_gt hP)
  have hm := Int.emod_lt_of_pos x hP
  have he := Int.emod_add_mul_ediv x P
  rcases lt_trichotomy (x/P) k with ht|ht|ht
  · have hq : P*(x/P+1) ≤ P*k := mul_le_mul_of_nonneg_left (by omega) hP.le
    rw [mul_add,mul_one] at hq
    omega
  · exact ht
  · have hq : P*(k+1) ≤ P*(x/P) := mul_le_mul_of_nonneg_left (by omega) hP.le
    rw [mul_add,mul_one] at hq
    omega

private theorem residual_of_eq_div {x k P : ℤ} (hP : 0 < P) (h : x/P=k) :
    0 ≤ x-P*k ∧ x-P*k<P := by
  have hn := Int.emod_nonneg x (ne_of_gt hP)
  have hm := Int.emod_lt_of_pos x hP
  have he := Int.emod_add_mul_ediv x P
  rw [h] at he
  omega

theorem mem_axisPitchCell {p k : Site} {B : ℕ} (hB : 0 < B) :
    p ∈ axisPitchCell B k ↔ axisCell (B:ℤ) p = k := by
  have hB' : 0 < (B:ℤ) := by exact_mod_cast hB
  constructor
  · intro hp
    obtain ⟨r,hr,rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨⟨hl,hu⟩,⟨hl',hu'⟩⟩ := mem_axisSquare.mp hr
    apply Prod.ext
    · change (r.1+(B:ℤ)*k.1)/(B:ℤ)=k.1
      exact eq_div_of_residual hB' (by omega) (by omega)
    · change (r.2+(B:ℤ)*k.2)/(B:ℤ)=k.2
      exact eq_div_of_residual hB' (by omega) (by omega)
  · intro hp
    have h₁ : p.1/(B:ℤ)=k.1 := congrArg Prod.fst hp
    have h₂ : p.2/(B:ℤ)=k.2 := congrArg Prod.snd hp
    refine Finset.mem_map.mpr ⟨(p.1-(B:ℤ)*k.1,p.2-(B:ℤ)*k.2),?_ ,?_⟩
    · exact mem_axisSquare.mpr ⟨residual_of_eq_div hB' h₁, residual_of_eq_div hB' h₂⟩
    · apply Prod.ext <;> change _ - _ + _ = _ <;> simp only [axisPitchOrigin] <;> omega

theorem axisPitchCore_subset_cell (B : ℕ) (k : Site) :
    axisPitchCore B k ⊆ axisPitchCell B k := by
  intro p hp
  obtain ⟨r,hr,rfl⟩ := Finset.mem_map.mp hp
  exact Finset.mem_map.mpr ⟨r, axisSquare_mono (Nat.sub_le _ _) hr, rfl⟩

private theorem axisPitchCore_bounds {B : ℕ} (hB : 0 < B) {k p : Site}
    (hp : p ∈ axisPitchCore B k) :
    (0 ≤ p.1-(B:ℤ)*k.1 ∧ p.1-(B:ℤ)*k.1<(B:ℤ)-1) ∧
    (0 ≤ p.2-(B:ℤ)*k.2 ∧ p.2-(B:ℤ)*k.2<(B:ℤ)-1) := by
  obtain ⟨r,hr,rfl⟩ := Finset.mem_map.mp hp
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := mem_axisSquare.mp hr
  change (0 ≤ r.1+_ - _ ∧ r.1+_ - _ < _) ∧ (0 ≤ r.2+_ - _ ∧ r.2+_ - _ < _)
  have hCast : ((B-1:ℕ):ℤ) = (B:ℤ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ B)]
    norm_num
  rw [hCast] at h₂ h₄
  simp only [axisPitchOrigin]
  exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩

private theorem gap_of_ordered_axis_cores {B k l x y : ℤ} (hB : 0 < B) (hk : k < l)
    (h : x-B*k < B-1) (h' : 0 ≤ y-B*l) : 2 ≤ y-x := by
  have hg : B*(k+1) ≤ B*l := mul_le_mul_of_nonneg_left (by omega) hB.le
  rw [mul_add,mul_one] at hg
  omega

private theorem gap_of_axis_cores {B k l x y : ℤ} (hB : 0 < B) (hk : k ≠ l)
    (hx : 0 ≤ x-B*k ∧ x-B*k < B-1) (hy : 0 ≤ y-B*l ∧ y-B*l < B-1) : 2 ≤ |x-y| := by
  rcases lt_or_gt_of_ne hk with h|h
  · have hab : y-x ≤ |x-y| := by
      simpa only [neg_sub] using neg_le_abs (x-y)
    exact (gap_of_ordered_axis_cores hB h hx.2 hy.1).trans hab
  · exact (gap_of_ordered_axis_cores hB h hy.2 hx.1).trans (le_abs_self (x-y))

theorem hopping_zero_of_physical_gap (p q : Site)
    (h : 2 ≤ |p.1-q.1| ∨ 2 ≤ |p.2-q.2|) : hopping p q = 0 := by
  rcases h with h|h
  · have hh : |p.1-q.1| ≠ 1 := by omega
    have he : p.1 ≠ q.1 := by intro he; simp [he] at h
    simp [hopping,hh,he]
  · have hh : |p.2-q.2| ≠ 1 := by omega
    have he : p.2 ≠ q.2 := by intro he; simp [he] at h
    simp [hopping,hh,he]

theorem axisPitchCores_separated {B : ℕ} (hB : 0 < B) {i j : Site} (hne : i ≠ j) :
    IsSeparated hopping (axisPitchCore B i) (axisPitchCore B j) := by
  have hgap (p q : Site) (hp : p ∈ axisPitchCore B i) (hq : q ∈ axisPitchCore B j) :
      2 ≤ |p.1-q.1| ∨ 2 ≤ |p.2-q.2| := by
    obtain ⟨hx,hy⟩ := axisPitchCore_bounds hB hp
    obtain ⟨hx',hy'⟩ := axisPitchCore_bounds hB hq
    have hB' : (0:ℤ)<B := by exact_mod_cast hB
    by_cases he : i.1=j.1
    · exact Or.inr (gap_of_axis_cores hB' (fun h => hne (Prod.ext he h)) hy hy')
    · exact Or.inl (gap_of_axis_cores hB' he hx hx')
  refine ⟨Finset.disjoint_left.mpr ?_, ?_⟩
  · intro p hp hq
    simpa using hgap p p hp hq
  · intro p hp q hq
    have h := hgap p q hp hq
    exact ⟨hopping_zero_of_physical_gap p q h,
      hopping_zero_of_physical_gap q p (by simpa only [abs_sub_comm] using h)⟩

/-- Exact finite comparison using all pitch cells which intersect the specified inset.
The geometry is supplied by the already checked cell-inset lemmas. -/
theorem pressure_axis_tiles_lower (S inner : Finset Site) (E : ℂ) (δ : ℝ) (hδ : 0 < δ)
    {B : ℕ} (hB : 0 < B) (hS : S.Nonempty)
    (hplace : ∀ p ∈ inner, ∀ q, axisCell (B:ℤ) p = axisCell (B:ℤ) q → q ∈ S) :
    (inner.card : ℝ)/(S.card : ℝ) * (sitePressure (axisSquare (B-1)) E δ / (B:ℝ)^2) ≤
      sitePressure S E δ / (S.card : ℝ) := by
  let J : Finset Site := inner.image (axisCell (B:ℤ))
  let G := exactSeparatedPressure E δ hδ
  have hcover : inner ⊆ J.biUnion (axisPitchCell B) := by
    intro p hp
    refine Finset.mem_biUnion.mpr ⟨axisCell (B:ℤ) p,Finset.mem_image_of_mem _ hp,?_⟩
    exact (mem_axisPitchCell hB).mpr rfl
  have hcore : J.biUnion (axisPitchCore B) ⊆ S := by
    intro q hq
    obtain ⟨k,hk,hq⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨p,hp,hpk⟩ := Finset.mem_image.mp hk
    exact hplace p hp q (hpk.trans ((mem_axisPitchCell hB).mp (axisPitchCore_subset_cell B k hq)).symm)
  have h := pressure_ge_inner_fraction G S inner J (axisPitchCell B) (axisPitchCore B)
    (B^2) (by positivity) hS (G.value (axisSquare (B-1))) (G.nonneg _)
    hcover (fun _ _ => by simp [axisPitchCell]) hcore
    (fun _ _ _ _ h => axisPitchCores_separated hB h)
    (fun k _ => sitePressure_shift _ E δ _)
  simpa only [G, exactSeparatedPressure, Nat.cast_pow] using h


end
end PC002675
end PC2675Part22

/- Verified construction module PC2675DetColumnBound. -/
section PC2675Part23
open Matrix
open scoped BigOperators

namespace PC2675Pressure

/-- Expanding a product of nonnegative column sums includes every term in the Leibniz formula.
This bound works for arbitrary matrices; it never assumes disorder preserves normality. -/
theorem norm_det_le_prod_colSum {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    ‖M.det‖ ≤ ∏ i : ι, ∑ j : ι, ‖M j i‖ := by
  classical
  let e : Equiv.Perm ι ↪ (ι → ι) :=
    ⟨fun σ => σ, fun σ τ h => Equiv.ext (congrFun h)⟩
  rw [Matrix.det_apply']
  calc
    ‖∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, M (σ i) i‖ ≤
      ∑ σ : Equiv.Perm ι, ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, M (σ i) i‖ :=
        norm_sum_le _ _
    _ = ∑ σ : Equiv.Perm ι, ∏ i, ‖M (σ i) i‖ := by
      apply Finset.sum_congr rfl
      intro σ _
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs <;> simp [hs, norm_prod]
    _ = ∑ f ∈ Finset.univ.map e, ∏ i, ‖M (f i) i‖ := by rw [Finset.sum_map]; rfl
    _ ≤ ∑ f : ι → ι, ∏ i, ‖M (f i) i‖ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro f _ _
      exact Finset.prod_nonneg (fun _ _ => norm_nonneg _)
    _ = ∏ i : ι, ∑ j : ι, ‖M j i‖ := (Fintype.prod_sum (fun i j => ‖M j i‖)).symm

end PC2675Pressure
end PC2675Part23

/- Verified construction module PC2675SiteUpper. -/
section PC2675Part24
open Filter MeasureTheory Matrix Set
open PC2675Averaging

namespace PC002675
noncomputable section

private def neighbors (q : Site) : Finset Site :=
  {(q.1+1,q.2), (q.1-1,q.2), (q.1,q.2+1), (q.1,q.2-1)}

private theorem card_neighbors (q : Site) : (neighbors q).card ≤ 4 := by
  unfold neighbors
  refine (Finset.card_insert_le _ _).trans ?_
  apply Nat.succ_le_succ
  refine (Finset.card_insert_le _ _).trans ?_
  apply Nat.succ_le_succ
  refine (Finset.card_insert_le _ _).trans ?_
  apply Nat.succ_le_succ
  simp

private theorem hopping_zero_outside_neighbors {p q : Site} (hn : p ∉ neighbors q) :
    hopping p q = 0 := by
  by_cases hh : |p.1-q.1| = 1 ∧ p.2=q.2
  · exfalso
    refine hn ?_
    rcases le_or_gt 0 (p.1-q.1) with h|h
    · rw [abs_of_nonneg h] at hh
      have hq : p = (q.1+1,q.2) := Prod.ext (by omega) hh.2
      simp [neighbors, hq]
    · rw [abs_of_neg h] at hh
      have hq : p = (q.1-1,q.2) := Prod.ext (by omega) hh.2
      simp [neighbors, hq]
  by_cases hv : p.1=q.1 ∧ |p.2-q.2| = 1
  · exfalso
    refine hn ?_
    rcases le_or_gt 0 (p.2-q.2) with h|h
    · rw [abs_of_nonneg h] at hv
      have hq : p = (q.1,q.2+1) := Prod.ext hv.1 (by omega)
      simp [neighbors, hq]
    · rw [abs_of_neg h] at hv
      have hq : p = (q.1,q.2-1) := Prod.ext hv.1 (by omega)
      simp [neighbors, hq]
  simp [hopping, hh, hv]

private theorem norm_hopping_le_one (p q : Site) : ‖hopping p q‖ ≤ 1 := by
  unfold hopping
  split
  · simp
  · split <;> norm_num [norm_div]

private theorem hopping_column_bound (S : Finset Site) (q : Site) :
    (∑ j : S, ‖hopping j.val q‖) ≤ 4 := by
  classical
  let J : Finset (↥S) := Finset.univ.filter (fun i => i.val ∈ neighbors q)
  have hS : J.image Subtype.val ⊆ neighbors q := by
    intro p hp
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hp
    exact (Finset.mem_filter.mp hj).2
  have hcard : J.card ≤ 4 := by
    rw [← Finset.card_image_of_injective J Subtype.val_injective]
    exact (Finset.card_le_card hS).trans (card_neighbors q)
  have he : (∑ j : S, ‖hopping j.val q‖) = ∑ j ∈ J, ‖hopping j.val q‖ := by
    unfold J
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j.val ∈ neighbors q
    · simp [h]
    · simp [h, hopping_zero_outside_neighbors h]
  rw [he]
  calc
    (∑ j ∈ J, ‖hopping j.val q‖) ≤ ∑ _ ∈ J, (1 : ℝ) :=
      Finset.sum_le_sum (fun j _ => norm_hopping_le_one j.val q)
    _ = (J.card : ℝ) := by simp
    _ ≤ 4 := by exact_mod_cast hcard

private theorem ae_noise_box : ∀ᵐ ω ∂disorderLaw, ∀ p, ω p ∈ Icc (-1 : ℝ) 1 := by
  rw [ae_all_iff]
  intro p
  have hh : MeasurePreserving (fun ω => ω p) disorderLaw unitUniform :=
    measurePreserving_eval_infinitePi (fun _ : Site => unitUniform) p
  exact hh.quasiMeasurePreserving.ae uniformReal_ae_mem

private theorem pencil_col_bound (S : Finset Site) (E : ℂ) (δ : ℝ) (hδ : 0 < δ)
    (ω : Disorder) (hω : ∀ p, ω p ∈ Icc (-1 : ℝ) 1) (i : S) :
    (∑ j : S, ‖sitePencil S E δ ω j i‖) ≤ 5+δ+‖E‖ := by
  have hdiagonal : ‖((δ*ω i.val : ℝ) : ℂ)-E‖ ≤ δ+‖E‖ := by
    have hv : |ω i.val| ≤ 1 := abs_le.mpr (hω i.val)
    calc
      ‖((δ*ω i.val : ℝ) : ℂ)-E‖ ≤ ‖((δ*ω i.val : ℝ) : ℂ)‖+‖E‖ := norm_sub_le _ _
      _ ≤ δ+‖E‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hδ]
        exact add_le_add_left (by simpa using mul_le_mul_of_nonneg_left hv hδ.le) _
  have hpt (j : S) : ‖sitePencil S E δ ω j i‖ ≤
      ‖hopping j.val i.val‖ + if j=i then δ+‖E‖ else 0 := by
    by_cases h : j=i
    · subst j
      simpa only [sitePencil, Matrix.of_apply, ite_true] using
        (norm_add_le (hopping i.val i.val) _).trans (add_le_add_right hdiagonal ‖hopping i.val i.val‖)
    · simp [sitePencil,h]
  calc
    (∑ j : S, ‖sitePencil S E δ ω j i‖) ≤
      ∑ j : S, (‖hopping j.val i.val‖ + if j=i then δ+‖E‖ else 0) :=
        Finset.sum_le_sum (fun j _ => hpt j)
    _ = (∑ j : S, ‖hopping j.val i.val‖) + (δ+‖E‖) := by
      rw [Finset.sum_add_distrib]
      simp
    _ ≤ 5+δ+‖E‖ := by linarith only [hopping_column_bound S i.val]

/-- Number of sites times a finite energy/disorder-dependent bound. The bound is independent
of the shape and does not require any non-Hermitian spectral convergence theorem. -/
theorem sitePressure_upper (S : Finset Site) (E : ℂ) (δ : ℝ) (hδ : 0 < δ) :
    sitePressure S E δ ≤ (S.card : ℝ) * (Real.log (5+δ+‖E‖)-(Real.log δ-1)) := by
  let R := 5+δ+‖E‖
  have hR : 1 ≤ R := by dsimp [R]; linarith [hδ, norm_nonneg E]
  have hlog : ∀ᵐ ω ∂disorderLaw, siteLog S E δ ω ≤ (S.card : ℝ)*Real.log R := by
    filter_upwards [ae_noise_box] with ω hω
    have hD := PC2675Pressure.norm_det_le_prod_colSum (sitePencil S E δ ω)
    have hbound : ‖(sitePencil S E δ ω).det‖ ≤ R ^ S.card := by
      refine hD.trans ?_
      have hprod : (∏ i : S, ∑ j : S, ‖sitePencil S E δ ω j i‖) ≤ ∏ _ : S, R :=
        Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
          (fun i _ => pencil_col_bound S E δ hδ ω hω i)
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_coe] using hprod
    by_cases hz : (sitePencil S E δ ω).det = 0
    · simp [siteLog, hz, mul_nonneg (by positivity : 0 ≤ (S.card : ℝ)) (Real.log_nonneg hR)]
    · exact (Real.log_le_log (norm_pos_iff.mpr hz) hbound).trans_eq (Real.log_pow R S.card)
  have hi := (sitePencil_finite_basic S E δ hδ).2
  have hE : siteExpected S E δ ≤ (S.card : ℝ)*Real.log R := by
    exact (integral_mono_ae hi (integrable_const _) hlog).trans_eq (by simp)
  exact (sub_le_sub_right hE _).trans_eq (mul_sub _ _ _).symm


end
end PC002675
end PC2675Part24

/- Verified construction module PC2675AxisMean. -/
section PC2675Part25
open Filter MeasureTheory Set
open scoped Topology
open PC2675Pressure

namespace PC002675
noncomputable section

theorem square_axis_tiles_lower (M B : ℕ) (hB : 0 < B) (hMB : 2*B ≤ M)
    (E : ℂ) (δ : ℝ) (hδ : 0 < δ) :
    ((M-2*B : ℕ) : ℝ)^2/(M:ℝ)^2 *
        (sitePressure (axisSquare (B-1)) E δ / (B:ℝ)^2) ≤
      sitePressure (axisSquare M) E δ / (M:ℝ)^2 := by
  let inner := (axisSquare (M-2*B)).map (siteShift ((B:ℤ),(B:ℤ)))
  have hS : (axisSquare M).Nonempty := by
    refine ⟨(0,0), mem_axisSquare.mpr ?_⟩
    have hM : 0 < (M:ℤ) := by exact_mod_cast (show 0 < M by omega)
    exact ⟨⟨le_rfl,hM⟩,⟨le_rfl,hM⟩⟩
  have hplace (p : Site) (hp : p ∈ inner) (q : Site)
      (h : axisCell (B:ℤ) p = axisCell (B:ℤ) q) : q ∈ axisSquare M := by
    obtain ⟨r,hr,rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨⟨hlx,hux⟩,⟨hly,huy⟩⟩ := mem_axisSquare.mp hr
    have hcast : (((M-2*B : ℕ)):ℤ) = (M:ℤ)-2*(B:ℤ) := by
      rw [Nat.cast_sub hMB]
      push_cast
      rfl
    rw [hcast] at hux huy
    have hi : (0:ℤ)<B := by exact_mod_cast hB
    obtain ⟨hx,hy⟩ := same_axis_cell (B:ℤ) hi h
    change |q.1-(r.1+(B:ℤ))|≤(B:ℤ)-1 at hx
    change |q.2-(r.2+(B:ℤ))|≤(B:ℤ)-1 at hy
    obtain ⟨h₁,h₂⟩ := abs_le.mp hx
    obtain ⟨h₃,h₄⟩ := abs_le.mp hy
    exact mem_axisSquare.mpr ⟨⟨by omega, by omega⟩,⟨by omega, by omega⟩⟩
  have h := pressure_axis_tiles_lower (axisSquare M) inner E δ hδ hB hS hplace
  simpa only [inner, Finset.card_map, axisSquare_card, Nat.cast_pow] using h

def squareValue (E : ℂ) (δ : ℝ) (n : ℕ) : ℝ :=
  sitePressure (axisSquare (n+1)) E δ / (((n+1 : ℕ):ℝ)^2)
def squareTiles (E : ℂ) (δ : ℝ) (n : ℕ) : ℝ :=
  sitePressure (axisSquare (n+1)) E δ / (((n+2 : ℕ):ℝ)^2)
def squareCapacityWeight (n : ℕ) : ℝ := (((n+2 : ℕ):ℝ)^2) / (((n+1 : ℕ):ℝ)^2)
def squareInsetWeight (B L : ℕ) : ℝ := (((L+1-2*B : ℕ):ℝ)^2) / (((L+1 : ℕ):ℝ)^2)

private theorem tendsto_shifted_nat_const_div (C : ℝ) :
    Tendsto (fun L : ℕ => C / ((L+1:ℕ):ℝ)) atTop (𝓝 0) :=
  (tendsto_const_div_atTop_nhds_zero_nat C).comp (tendsto_add_atTop_nat 1)

theorem tendsto_squareCapacityWeight : Tendsto squareCapacityWeight atTop (𝓝 1) := by
  have h : Tendsto (fun L : ℕ => 1 + 1 / ((L+1:ℕ):ℝ)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_shifted_nat_const_div 1)
  have h' : Tendsto (fun L : ℕ => (1 + 1 / ((L+1:ℕ):ℝ))^2) atTop (𝓝 1) := by
    simpa only [add_zero, one_pow] using h.pow 2
  apply h'.congr
  intro L
  unfold squareCapacityWeight
  rw [← div_pow]
  have hL : ((L+1:ℕ):ℝ) ≠ 0 := by positivity
  have hr : ((L+2:ℕ):ℝ) = ((L+1:ℕ):ℝ) + 1 := by push_cast; ring
  rw [hr, add_div, div_self hL]

theorem tendsto_squareInsetWeight (B : ℕ) :
    Tendsto (squareInsetWeight B) atTop (𝓝 1) := by
  have h : Tendsto (fun L : ℕ => 1 - ((2*B : ℕ):ℝ)/((L+1:ℕ):ℝ)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_shifted_nat_const_div (2*B:ℕ))
  have h' : Tendsto (fun L : ℕ => (1 - ((2*B : ℕ):ℝ)/((L+1:ℕ):ℝ))^2) atTop (𝓝 1) := by
    simpa only [sub_zero, one_pow] using h.pow 2
  apply h'.congr'
  filter_upwards [eventually_ge_atTop (2*B)] with L hL
  unfold squareInsetWeight
  rw [← div_pow, Nat.cast_sub (by omega : 2*B ≤ L+1), sub_div,
    div_self (by positivity : ((L+1:ℕ):ℝ) ≠ 0)]

theorem squareTiles_bddAbove (E : ℂ) (δ : ℝ) (hδ : 0 < δ) :
    BddAbove (Set.range (squareTiles E δ)) := by
  let C := Real.log (5+δ+‖E‖)-(Real.log δ-1)
  have hC : 0 ≤ C := by
    have h := sitePressure_upper (axisSquare 1) E δ hδ
    have hn := (exactSeparatedPressure E δ hδ).nonneg (axisSquare 1)
    have h' : sitePressure (axisSquare 1) E δ ≤ C := by
      simpa only [axisSquare_card, one_pow, Nat.cast_one, one_mul, C] using h
    exact hn.trans h'
  refine ⟨C, ?_⟩
  intro q hq
  obtain ⟨n,rfl⟩ := hq
  unfold squareTiles
  have h := sitePressure_upper (axisSquare (n+1)) E δ hδ
  rw [axisSquare_card, Nat.cast_pow] at h
  refine (div_le_iff₀ (by positivity)).2 (h.trans ?_)
  change (((n+1:ℕ):ℝ)^2)*C ≤ C*(((n+2:ℕ):ℝ)^2)
  rw [mul_comm C]
  apply mul_le_mul_of_nonneg_right _ hC
  gcongr
  norm_num

private theorem squareValue_div_capacity (E : ℂ) (δ : ℝ) (L : ℕ) :
    squareValue E δ L/squareCapacityWeight L = squareTiles E δ L := by
  unfold squareValue squareCapacityWeight squareTiles
  field_simp

theorem squarePressure_tendsto (E : ℂ) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (squareValue E δ) atTop (𝓝 (sSup (Set.range (squareTiles E δ)))) := by
  let weight := fun n L => squareInsetWeight (n+2) L
  have hpos (L) : 0 < squareCapacityWeight L := by unfold squareCapacityWeight; positivity
  have hUpper : ∀ᶠ L in atTop,
      squareValue E δ L ≤ squareCapacityWeight L*sSup (Set.range (squareTiles E δ)) := by
    apply Eventually.of_forall
    intro L
    have hle := le_csSup (squareTiles_bddAbove E δ hδ) (Set.mem_range_self L)
    have hdiv : squareValue E δ L / squareCapacityWeight L ≤ sSup (Set.range (squareTiles E δ)) := by
      rw [squareValue_div_capacity]
      exact hle
    exact ((div_le_iff₀ (hpos L)).mp hdiv).trans_eq (mul_comm _ _)
  have hLower (n) : ∀ᶠ L in atTop, weight n L*squareTiles E δ n ≤ squareValue E δ L := by
    filter_upwards [eventually_ge_atTop (2*(n+2))] with L hL
    have hp := square_axis_tiles_lower (L+1) (n+2) (by omega) (by omega) E δ hδ
    have he : n+2-1 = n+1 := by omega
    simpa only [he, weight, squareInsetWeight, squareTiles, squareValue] using hp
  have hReverse (L) : ∀ᶠ M in atTop,
      weight L M*(squareValue E δ L / squareCapacityWeight L) ≤ squareValue E δ M := by
    rw [squareValue_div_capacity]
    exact hLower L
  exact (equal_pressure_of_two_buffered_packs (squareValue E δ) (squareValue E δ) (squareTiles E δ)
    squareCapacityWeight squareCapacityWeight weight weight weight
    tendsto_squareCapacityWeight tendsto_squareCapacityWeight hpos
    (fun n => tendsto_squareInsetWeight (n+2)) (fun n => tendsto_squareInsetWeight (n+2))
    (fun n => tendsto_squareInsetWeight (n+2)) hUpper hLower hLower hReverse).1

/-- The deterministic expected log-potential on axis squares at each fixed positive δ. -/
theorem axis_expected_logDet_tendsto (E : ℂ) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun L : ℕ => siteExpected (axisSquare (L+1)) E δ / (((L+1:ℕ):ℝ)^2)) atTop
      (𝓝 (sSup (Set.range (squareTiles E δ)) + (Real.log δ-1))) := by
  apply (squarePressure_tendsto E δ hδ |>.add tendsto_const_nhds).congr
  intro L
  simp only [sitePressure, squareValue, axisSquare_card, Nat.cast_pow]
  field_simp <;> ring


end
end PC002675
end PC2675Part25

/- Verified construction module PC2675CutTiles. -/
section PC2675Part26
open Set Filter
open PC2675Pressure PC2675ParityCore

namespace PC002675
noncomputable section

def paddedCutCell (A B : ℕ) : Finset PC002675.Site :=
  (domain (A+1) (B+1) 1).filter fun p =>
    -(A:ℤ) ≤ (cut p).1 ∧ (cut p).1 ≤ (A:ℤ)+1 ∧
    -(B:ℤ) ≤ (cut p).2 ∧ (cut p).2 ≤ (B:ℤ)+1

theorem mem_paddedCutCell {A B : ℕ} {p : PC002675.Site} :
    p ∈ paddedCutCell A B ↔
      (-(A:ℤ) ≤ (cut p).1 ∧ (cut p).1 ≤ (A:ℤ)+1) ∧
      (-(B:ℤ) ≤ (cut p).2 ∧ (cut p).2 ≤ (B:ℤ)+1) := by
  simp only [paddedCutCell, Finset.mem_filter, mem_frozen_cut, mul_one, Nat.cast_add, Nat.cast_one, abs_le]
  omega

private theorem cut_siteShift (t p : PC002675.Site) :
    cut (siteShift t p) = ((cut p).1+(cut t).1,(cut p).2+(cut t).2) := by
  have h : siteShift t p = (p.1+t.1,p.2+t.2) := rfl
  rw [h]
  apply Prod.ext <;> simp only [cut] <;> ring

def cutPitchOrigin (A B : ℕ) (k : PC002675.Site) : PC002675.Site :=
  (((A:ℤ)+1)*k.1+((B:ℤ)+1)*k.2, ((A:ℤ)+1)*k.1-((B:ℤ)+1)*k.2)

private theorem cut_cutPitchOrigin (A B : ℕ) (k : PC002675.Site) :
    cut (cutPitchOrigin A B k) = ((2*(A:ℤ)+2)*k.1,(2*(B:ℤ)+2)*k.2) := by
  apply Prod.ext <;> simp only [cut,cutPitchOrigin] <;> ring

def cutPitchCell (A B : ℕ) (k : PC002675.Site) : Finset PC002675.Site :=
  (paddedCutCell A B).map (siteShift (cutPitchOrigin A B k))
def cutPitchCore (A B : ℕ) (k : PC002675.Site) : Finset PC002675.Site :=
  (domain A B 1).map (siteShift (cutPitchOrigin A B k))

private theorem ediv_eq_iff_core_residual {x k P : ℤ} (hP : 0 < P) :
    x/P=k ↔ 0 ≤ x-P*k ∧ x-P*k<P := by
  have hn := Int.emod_nonneg x (ne_of_gt hP)
  have hm := Int.emod_lt_of_pos x hP
  have he := Int.emod_add_mul_ediv x P
  constructor
  · intro h
    rw [h] at he
    omega
  · intro h
    rcases lt_trichotomy (x/P) k with ht|ht|ht
    · have hq : P*(x/P+1) ≤ P*k := mul_le_mul_of_nonneg_left (by omega) hP.le
      rw [mul_add,mul_one] at hq
      omega
    · exact ht
    · have hq : P*(k+1) ≤ P*(x/P) := mul_le_mul_of_nonneg_left (by omega) hP.le
      rw [mul_add,mul_one] at hq
      omega

theorem mem_cutPitchCell {A B : ℕ} {p k : PC002675.Site} :
    p ∈ cutPitchCell A B k ↔ cutCell (A:ℤ) (B:ℤ) p = k := by
  have hP : 0 < 2*(A:ℤ)+2 := by positivity
  have hQ : 0 < 2*(B:ℤ)+2 := by positivity
  constructor
  · intro hp
    obtain ⟨r,hr,rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := mem_paddedCutCell.mp hr
    unfold cutCell
    rw [cut_siteShift, cut_cutPitchOrigin]
    apply Prod.ext
    · exact (ediv_eq_iff_core_residual hP).2 ⟨by omega,by omega⟩
    · exact (ediv_eq_iff_core_residual hQ).2 ⟨by omega,by omega⟩
  · intro hp
    let t := cutPitchOrigin A B k
    let r : PC002675.Site := (p.1-t.1,p.2-t.2)
    have hshift : siteShift t r = p := by
      apply Prod.ext <;> change _ - _ + _ = _ <;> omega
    have hu : ((cut p).1+(A:ℤ))/(2*(A:ℤ)+2) = k.1 := congrArg Prod.fst hp
    have hv : ((cut p).2+(B:ℤ))/(2*(B:ℤ)+2) = k.2 := congrArg Prod.snd hp
    have hu' := (ediv_eq_iff_core_residual hP).1 hu
    have hv' := (ediv_eq_iff_core_residual hQ).1 hv
    have hcu : cut r = ((cut p).1-(cut t).1,(cut p).2-(cut t).2) := by
      apply Prod.ext <;> simp only [r,cut] <;> ring
    rw [show cut t = _ from cut_cutPitchOrigin A B k] at hcu
    refine Finset.mem_map.mpr ⟨r,mem_paddedCutCell.mpr ?_,hshift⟩
    rw [hcu]
    exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩

theorem cutPitchCore_subset_cell (A B : ℕ) (k : PC002675.Site) :
    cutPitchCore A B k ⊆ cutPitchCell A B k := by
  intro p hp
  obtain ⟨r,hr,rfl⟩ := Finset.mem_map.mp hp
  have hh := (mem_frozen_cut A B 1 r).mp hr
  simp only [mul_one] at hh
  have hu := abs_le.mp hh.1
  have hv := abs_le.mp hh.2
  exact Finset.mem_map.mpr ⟨r, mem_paddedCutCell.mpr ⟨⟨hu.1,by omega⟩,⟨hv.1,by omega⟩⟩,rfl⟩

private theorem cutPitchCore_bounds {A B : ℕ} {k p : PC002675.Site}
    (hp : p ∈ cutPitchCore A B k) :
    |(cut p).1-(2*(A:ℤ)+2)*k.1| ≤ (A:ℤ) ∧
    |(cut p).2-(2*(B:ℤ)+2)*k.2| ≤ (B:ℤ) := by
  obtain ⟨r,hr,rfl⟩ := Finset.mem_map.mp hp
  rw [cut_siteShift, cut_cutPitchOrigin]
  simp only [add_sub_cancel_right]
  simpa only [mul_one] using (mem_frozen_cut A B 1 r).mp hr

private theorem ordered_cut_gap {A k l x y : ℤ} (hA : 0 ≤ A) (hkl : k < l)
    (hx : x-(2*A+2)*k ≤ A) (hy : -A ≤ y-(2*A+2)*l) : 2 ≤ y-x := by
  have hg : (2*A+2)*(k+1) ≤ (2*A+2)*l :=
    mul_le_mul_of_nonneg_left (by omega) (by omega)
  rw [mul_add,mul_one] at hg
  omega

private theorem cut_gap {A k l x y : ℤ} (hA : 0 ≤ A) (hkl : k ≠ l)
    (hx : |x-(2*A+2)*k| ≤ A) (hy : |y-(2*A+2)*l| ≤ A) : 2 ≤ |x-y| := by
  rcases lt_or_gt_of_ne hkl with h|h
  · have hu : y-x ≤ |x-y| := by simpa only [neg_sub] using neg_le_abs (x-y)
    exact (ordered_cut_gap hA h (abs_le.mp hx).2 (abs_le.mp hy).1).trans hu
  · exact (ordered_cut_gap hA h (abs_le.mp hy).2 (abs_le.mp hx).1).trans (le_abs_self _)

theorem hopping_zero_of_cut_gap (p q : PC002675.Site)
    (h : 2 ≤ |(cut p).1-(cut q).1| ∨ 2 ≤ |(cut p).2-(cut q).2|) : hopping p q = 0 := by
  have h₁ : ¬ (|p.1-q.1|=1 ∧ p.2=q.2) := by
    rintro ⟨hh,hy⟩
    have hsum : (cut p).1-(cut q).1=p.1-q.1 := by simp [cut,hy] <;> ring
    have hdiff : (cut p).2-(cut q).2=p.1-q.1 := by simp [cut,hy] <;> ring
    simp only [hsum,hdiff,hh] at h
    omega
  have h₂ : ¬ (p.1=q.1 ∧ |p.2-q.2|=1) := by
    rintro ⟨hx,hh⟩
    have hsum : (cut p).1-(cut q).1=p.2-q.2 := by simp [cut,hx] <;> ring
    have hdiff : (cut p).2-(cut q).2= -(p.2-q.2) := by simp [cut,hx] <;> ring
    simp only [hsum,hdiff,abs_neg,hh] at h
    omega
  simp [hopping,h₁,h₂]

theorem cutPitchCores_separated (A B : ℕ) {i j : PC002675.Site} (hne : i ≠ j) :
    IsSeparated hopping (cutPitchCore A B i) (cutPitchCore A B j) := by
  have hgap (p q : PC002675.Site) (hp : p ∈ cutPitchCore A B i) (hq : q ∈ cutPitchCore A B j) :
      2 ≤ |(cut p).1-(cut q).1| ∨ 2 ≤ |(cut p).2-(cut q).2| := by
    obtain ⟨hx,hy⟩ := cutPitchCore_bounds hp
    obtain ⟨hx',hy'⟩ := cutPitchCore_bounds hq
    by_cases he : i.1=j.1
    · exact Or.inr (cut_gap (by positivity) (fun h => hne (Prod.ext he h)) hy hy')
    · exact Or.inl (cut_gap (by positivity) he hx hx')
  refine ⟨Finset.disjoint_left.mpr ?_, ?_⟩
  · intro p hp hq
    simpa using hgap p p hp hq
  · intro p hp q hq
    have h := hgap p q hp hq
    exact ⟨hopping_zero_of_cut_gap p q h,
      hopping_zero_of_cut_gap q p (by simpa only [abs_sub_comm] using h)⟩

theorem paddedCutCell_card_le (A B : ℕ) : (paddedCutCell A B).card ≤ (A+1)*(2*B+2) := by
  have h := cut_strip_card_upper (paddedCutCell A B) A B 1
    (fun _ hp => (mem_paddedCutCell.mp hp).1) (fun _ hp => (mem_paddedCutCell.mp hp).2)
  exact h

/-- Reverse finite comparison: one full tilted tile carries the pressure of one
bare rhombus core. Its capacity upper bound already has the correct leading coefficient. -/
theorem pressure_cut_tiles_lower (S inner : Finset PC002675.Site) (A B : ℕ)
    (E : ℂ) (δ : ℝ) (hδ : 0 < δ) (hS : S.Nonempty)
    (hplace : ∀ p ∈ inner, ∀ q, cutCell (A:ℤ) (B:ℤ) p = cutCell (A:ℤ) (B:ℤ) q → q ∈ S) :
    (inner.card : ℝ)/(S.card : ℝ) *
        (sitePressure (domain A B 1) E δ / (((A+1)*(2*B+2):ℕ):ℝ)) ≤
      sitePressure S E δ / (S.card : ℝ) := by
  let J : Finset PC002675.Site := inner.image (cutCell (A:ℤ) (B:ℤ))
  let G := exactSeparatedPressure E δ hδ
  have hcover : inner ⊆ J.biUnion (cutPitchCell A B) := by
    intro p hp
    exact Finset.mem_biUnion.mpr
      ⟨cutCell (A:ℤ) (B:ℤ) p, Finset.mem_image_of_mem _ hp, mem_cutPitchCell.mpr rfl⟩
  have hcore : J.biUnion (cutPitchCore A B) ⊆ S := by
    intro q hq
    obtain ⟨k,hk,hq⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨p,hp,hpk⟩ := Finset.mem_image.mp hk
    exact hplace p hp q (hpk.trans (mem_cutPitchCell.mp (cutPitchCore_subset_cell A B k hq)).symm)
  have h := pressure_ge_inner_fraction G S inner J (cutPitchCell A B) (cutPitchCore A B)
    ((A+1)*(2*B+2)) (by positivity) hS (G.value (domain A B 1)) (G.nonneg _)
    hcover (fun _ _ => by simpa only [cutPitchCell, Finset.card_map] using paddedCutCell_card_le A B) hcore
    (fun _ _ _ _ h => cutPitchCores_separated A B h)
    (fun _ _ => sitePressure_shift _ E δ _)
  exact h


end
end PC002675
end PC2675Part26

/- Verified construction module PC2675CutMean. -/
section PC2675Part27
open Filter Set
open scoped Topology
open PC2675ParityCore PC2675Pressure

namespace PC002675
noncomputable section

private theorem domain_nonempty_finset (a b L : ℕ) : (domain a b L).Nonempty :=
  ⟨(0,0),(mem_frozen_cut a b L (0,0)).mpr (by simp [cut]; constructor <;> positivity)⟩

theorem forward_axis_rhombus_pressure (a b L B : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hB : 0 < B) (hLB : 2*B ≤ L) (E : ℂ) (δ : ℝ) (hδ : 0 < δ) :
    ((domain a b (L-2*B)).card : ℝ)/((domain a b L).card : ℝ) *
      (sitePressure (axisSquare (B-1)) E δ / (B:ℝ)^2) ≤
    sitePressure (domain a b L) E δ / ((domain a b L).card : ℝ) := by
  apply pressure_axis_tiles_lower _ _ E δ hδ hB (domain_nonempty_finset a b L)
  intro p hp q hq
  apply (mem_frozen_cut a b L q).mpr
  have hI := (mem_frozen_cut a b (L-2*B) p).mp hp
  have hCast : (((L-2*B : ℕ)):ℤ) = (L:ℤ)-2*(B:ℤ) := by
    rw [Nat.cast_sub hLB]
    push_cast
    rfl
  simp only [Nat.cast_mul, hCast] at hI
  simpa only [Nat.cast_mul] using
    axisCell_meets_inner_cut (a:ℤ) (b:ℤ) (L:ℤ) (B:ℤ) (by exact_mod_cast ha)
      (by exact_mod_cast hb) (by exact_mod_cast hB) p q hq hI

def cutCellCapacity (A B : ℕ) : ℕ := (A+1)*(2*B+2)

theorem reverse_rhombus_axis_pressure (A B M : ℕ) (hM : 2*(A+B+1) ≤ M)
    (E : ℂ) (δ : ℝ) (hδ : 0 < δ) :
    (((M-2*(A+B+1):ℕ):ℝ)^2)/(M:ℝ)^2 *
      (sitePressure (domain A B 1) E δ / (cutCellCapacity A B : ℝ)) ≤
    sitePressure (axisSquare M) E δ / (M:ℝ)^2 := by
  let D := A+B+1
  let inner := (axisSquare (M-2*D)).map (siteShift ((D:ℤ),(D:ℤ)))
  have hS : (axisSquare M).Nonempty := by
    refine ⟨(0,0), mem_axisSquare.mpr ?_⟩
    have hM' : 0 < (M:ℤ) := by exact_mod_cast (show 0 < M by omega)
    exact ⟨⟨le_rfl,hM'⟩,⟨le_rfl,hM'⟩⟩
  have hplace (p : PC002675.Site) (hp : p ∈ inner) (q : PC002675.Site)
      (h : cutCell (A:ℤ) (B:ℤ) p = cutCell (A:ℤ) (B:ℤ) q) : q ∈ axisSquare M := by
    obtain ⟨r,hr,rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨⟨hlx,hux⟩,⟨hly,huy⟩⟩ := mem_axisSquare.mp hr
    have hcast : (((M-2*D : ℕ)):ℤ) = (M:ℤ)-2*(D:ℤ) := by
      rw [Nat.cast_sub hM]
      push_cast
      rfl
    rw [hcast] at hux huy
    have hD : (D:ℤ) = (A:ℤ)+(B:ℤ)+1 := by simp [D]
    apply mem_axisSquare.mpr
    refine cutCell_meets_inner_square (A:ℤ) (B:ℤ) (M:ℤ) (by positivity) (by positivity)
      (siteShift ((D:ℤ),(D:ℤ)) r) q h ?_ ?_
    · change (A:ℤ)+(B:ℤ)+1 ≤ r.1+(D:ℤ) ∧ r.1+(D:ℤ) < (M:ℤ)-((A:ℤ)+(B:ℤ)+1)
      exact ⟨by omega,by omega⟩
    · change (A:ℤ)+(B:ℤ)+1 ≤ r.2+(D:ℤ) ∧ r.2+(D:ℤ) < (M:ℤ)-((A:ℤ)+(B:ℤ)+1)
      exact ⟨by omega,by omega⟩
  have h := pressure_cut_tiles_lower (axisSquare M) inner A B E δ hδ hS hplace
  simpa only [inner, D, Finset.card_map, axisSquare_card, Nat.cast_pow, cutCellCapacity] using h

private theorem frozen_cut_size_over_scale (a b : ℕ) :
    Tendsto (fun L : ℕ => ((domain a b L).card : ℝ)/(L:ℝ)^2)
      atTop (𝓝 ((a:ℝ)*(2*(b:ℝ)))) := by
  let lo : ℕ → ℝ := fun L => (a:ℝ)*(2*(b:ℝ)+1/(L:ℝ))
  let hi : ℕ → ℝ := fun L => ((a:ℝ)+1/(L:ℝ))*(2*(b:ℝ)+1/(L:ℝ))
  have hinv : Tendsto (fun L : ℕ => (1:ℝ)/L) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have ha' : Tendsto (fun L : ℕ => (a:ℝ)+1/(L:ℝ)) atTop (𝓝 (a:ℝ)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (a:ℝ))).add hinv
  have hb' : Tendsto (fun L : ℕ => 2*(b:ℝ)+1/(L:ℝ)) atTop (𝓝 (2*(b:ℝ))) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := 2*(b:ℝ))).add hinv
  have hlo : Tendsto lo atTop (𝓝 ((a:ℝ)*(2*(b:ℝ)))) := tendsto_const_nhds.mul hb'
  have hhi : Tendsto hi atTop (𝓝 ((a:ℝ)*(2*(b:ℝ)))) := ha'.mul hb'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with L hL
    have hL' : (0:ℝ)<L := by exact_mod_cast hL
    apply (le_div_iff₀ (sq_pos_of_pos hL')).2
    have h : (((a*L)*(2*(b*L)+1):ℕ):ℝ) ≤ ((domain a b L).card : ℝ) := by
      exact_mod_cast frozen_cut_card_lower a b L
    convert h using 1
    simp only [lo, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    field_simp [hL'.ne'] <;> ring
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with L hL
    have hL' : (0:ℝ)<L := by exact_mod_cast hL
    apply (div_le_iff₀ (sq_pos_of_pos hL')).2
    have h : ((domain a b L).card : ℝ) ≤ (((a*L+1)*(2*(b*L)+1):ℕ):ℝ) := by
      exact_mod_cast frozen_cut_card_upper a b L
    convert h using 1
    simp only [hi, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    field_simp [hL'.ne'] <;> ring

theorem tendsto_cutInsetWeight (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun L : ℕ => ((domain a b (L-c)).card : ℝ)/((domain a b L).card : ℝ))
      atTop (𝓝 1) := by
  let C : ℝ := (a:ℝ)*(2*(b:ℝ))
  have ha' : (0:ℝ)<a := by exact_mod_cast ha
  have hb' : (0:ℝ)<b := by exact_mod_cast hb
  have hC : C ≠ 0 := by dsimp [C]; positivity
  have h : Tendsto (fun L : ℕ => ((domain a b L).card : ℝ)/(L:ℝ)^2) atTop (𝓝 C) :=
    frozen_cut_size_over_scale a b
  have h₁ := h.comp (tendsto_sub_atTop_nat c)
  have hc : Tendsto (fun L : ℕ => 1-(c:ℝ)/(L:ℝ)) atTop (𝓝 (1-(0:ℝ))) :=
    tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (c:ℝ))
  have hw : Tendsto (fun L : ℕ => (((L-c:ℕ):ℝ)^2)/(L:ℝ)^2) atTop (𝓝 1) := by
    have hw' : Tendsto (fun L : ℕ => (1-(c:ℝ)/(L:ℝ))^2) atTop (𝓝 1) :=
      by simpa only [sub_zero, one_pow] using hc.pow 2
    apply hw'.congr'
    filter_upwards [eventually_gt_atTop c] with L hL
    have hL' : (L:ℝ) ≠ 0 := by exact_mod_cast (show 0<L by omega).ne'
    rw [← div_pow,Nat.cast_sub hL.le,sub_div,div_self hL']
  have hd := (h₁.mul hw).div h hC
  simp only [mul_one,div_self hC] at hd
  apply hd.congr'
  filter_upwards [eventually_gt_atTop c] with L hL
  have hn : (L:ℝ) ≠ 0 := by exact_mod_cast (show 0<L by omega).ne'
  have hs : ((L-c:ℕ):ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hL).ne' 
  have hN : ((domain a b L).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr (domain_nonempty_finset a b L)).ne'
  change (((domain a b (L-c)).card:ℝ)/(((L-c:ℕ):ℝ)^2) *
      ((((L-c:ℕ):ℝ)^2)/(L:ℝ)^2)) / (((domain a b L).card:ℝ)/(L:ℝ)^2) =
      ((domain a b (L-c)).card:ℝ)/((domain a b L).card:ℝ)
  field_simp [hn,hs,hN]

def cutCapacityWeight (a b L : ℕ) : ℝ :=
  (cutCellCapacity (a*L) (b*L) : ℝ)/((domain a b L).card : ℝ)

theorem tendsto_cutCapacityWeight (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (cutCapacityWeight a b) atTop (𝓝 1) := by
  let C : ℝ := (a:ℝ)*(2*(b:ℝ))
  have ha' : (0:ℝ)<a := by exact_mod_cast ha
  have hb' : (0:ℝ)<b := by exact_mod_cast hb
  have hC : C ≠ 0 := by dsimp [C]; positivity
  have hA : Tendsto (fun L : ℕ => (a:ℝ)+1/(L:ℝ)) atTop (𝓝 (a:ℝ)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (a:ℝ))).add
      (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
  have hB : Tendsto (fun L : ℕ => 2*(b:ℝ)+2/(L:ℝ)) atTop (𝓝 (2*(b:ℝ))) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := 2*(b:ℝ))).add
      (tendsto_const_div_atTop_nhds_zero_nat (2:ℝ))
  have hCap : Tendsto (fun L : ℕ => (cutCellCapacity (a*L) (b*L):ℝ)/(L:ℝ)^2) atTop (𝓝 C) := by
    apply (hA.mul hB).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with L hL
    have hL' : (L:ℝ) ≠ 0 := by positivity
    unfold cutCellCapacity
    push_cast
    field_simp [hL'] <;> ring
  have hCard : Tendsto (fun L : ℕ => ((domain a b L).card : ℝ)/(L:ℝ)^2) atTop (𝓝 C) :=
    frozen_cut_size_over_scale a b
  have hd := hCap.div hCard hC
  simp only [div_self hC] at hd
  apply hd.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with L hL
  have hL' : (L:ℝ) ≠ 0 := by positivity
  have hN : ((domain a b L).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr (domain_nonempty_finset a b L)).ne'
  change ((cutCellCapacity (a*L) (b*L):ℝ)/(L:ℝ)^2) / (((domain a b L).card:ℝ)/(L:ℝ)^2) =
    (cutCellCapacity (a*L) (b*L):ℝ)/((domain a b L).card:ℝ)
  field_simp [hL',hN]

def cutValue (a b : ℕ) (E : ℂ) (δ : ℝ) (L : ℕ) : ℝ :=
  sitePressure (domain a b L) E δ / ((domain a b L).card : ℝ)

theorem cutPressure_tendsto (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (E : ℂ) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (cutValue a b E δ) atTop (𝓝 (sSup (Set.range (squareTiles E δ)))) := by
  let c := sSup (Set.range (squareTiles E δ))
  have hUpper (L) : cutValue a b E δ L ≤ cutCapacityWeight a b L * c := by
    let A := a*L
    let B := b*L
    let D := A+B+1
    let q := sitePressure (domain A B 1) E δ / (cutCellCapacity A B:ℝ)
    have hF : ∀ᶠ M : ℕ in atTop, squareInsetWeight D M*q ≤ squareValue E δ M := by
      filter_upwards [eventually_ge_atTop (2*D)] with M hM
      have h := reverse_rhombus_axis_pressure A B (M+1) (by omega) E δ hδ
      simpa only [squareInsetWeight, D, q, squareValue] using h
    have hT : Tendsto (fun M => squareInsetWeight D M*q) atTop (𝓝 q) :=
      by simpa only [one_mul] using (tendsto_squareInsetWeight D).mul (tendsto_const_nhds (x := q))
    have hq : q ≤ c := le_of_tendsto_of_tendsto hT (squarePressure_tendsto E δ hδ) hF
    have hD : domain A B 1 = domain a b L := by
      ext p
      simp only [mem_frozen_cut,mul_one,A,B]
    have hQ : 0 < (cutCellCapacity A B : ℝ) := by unfold cutCellCapacity; positivity
    have hN : 0 < ((domain a b L).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (domain_nonempty_finset a b L)
    have hprod := (div_le_iff₀ hQ).mp (show sitePressure (domain A B 1) E δ /
        (cutCellCapacity A B : ℝ) ≤ c from hq)
    rw [hD] at hprod
    unfold cutValue cutCapacityWeight
    apply (div_le_iff₀ hN).2
    convert hprod using 1
    change (cutCellCapacity A B:ℝ) / ((domain a b L).card : ℝ) * c *
      ((domain a b L).card:ℝ) = c*(cutCellCapacity A B:ℝ)
    field_simp <;> ring
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro x hx
    obtain ⟨_, ⟨n,rfl⟩, hn⟩ := exists_lt_of_lt_csSup (Set.range_nonempty (squareTiles E δ)) hx
    let B := n+2
    have hT : Tendsto (fun L : ℕ => ((domain a b (L-2*B)).card : ℝ)/((domain a b L).card : ℝ)
        * squareTiles E δ n) atTop (𝓝 (squareTiles E δ n)) := by
      have hconst : Tendsto (fun _ : ℕ => squareTiles E δ n) atTop (𝓝 (squareTiles E δ n)) :=
        tendsto_const_nhds
      simpa only [one_mul] using (tendsto_cutInsetWeight a b (2*B) ha hb).mul hconst
    filter_upwards [(tendsto_order.mp hT).1 x hn, eventually_ge_atTop (2*B)] with L hL hB
    refine hL.trans_le ?_
    have h := forward_axis_rhombus_pressure a b L B ha hb (by positivity) hB E δ hδ
    have he : B-1 = n+1 := by dsimp [B]
    simpa only [he,B,squareTiles,cutValue] using h
  · intro y hy
    have hT : Tendsto (fun L => cutCapacityWeight a b L*c) atTop (𝓝 c) :=
      by simpa only [one_mul] using (tendsto_cutCapacityWeight a b ha hb).mul (tendsto_const_nhds (x := c))
    filter_upwards [(tendsto_order.mp hT).2 y hy] with L hL
    exact (hUpper L).trans_lt hL

/-- Exact deterministic pressure convergence for the official rhombi, with the same
constant as the axis-square calculation and no change of disorder limit. -/
theorem frozen_expected_logDet_tendsto (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (E : ℂ) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun L : ℕ =>
      (∫ ω, Real.log ‖(finiteHamiltonian a b L δ ω - E • 1).det‖ ∂disorderLaw) /
      ((domain a b L).card : ℝ)) atTop
      (𝓝 (sSup (Set.range (squareTiles E δ)) + (Real.log δ-1))) := by
  apply (cutPressure_tendsto a b ha hb E δ hδ |>.add tendsto_const_nhds).congr
  intro L
  have hN : ((domain a b L).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr (domain_nonempty_finset a b L)).ne'
  simp only [cutValue, sitePressure, siteExpected, siteLog, sitePencil_eq_frozen]
  field_simp <;> ring


end
end PC002675
end PC2675Part27

/- Verified construction module PC2675Borel. -/
section PC2675Part28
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


end PC2675Fluctuation
end PC2675Part28

/- Verified construction module PC2675FrozenAlmostSure. -/
section PC2675Part29
open MeasureTheory Filter ProbabilityTheory Matrix Set
open scoped Topology
open PC2675Averaging PC2675Fluctuation PC2675Pressure

namespace PC002675
noncomputable section

def fixedDisorderPressure (δ : ℝ) (E : ℂ) : ℝ :=
  sSup (Set.range (squareTiles E δ)) + (Real.log δ-1)

theorem frozen_potential_mean_limit (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (δ : ℝ) (hδ : 0 < δ) (E : ℂ) :
    Tendsto (fun L : ℕ => ∫ ω, frozenLogPotential a b L E δ ω ∂disorderLaw)
      atTop (𝓝 (fixedDisorderPressure δ E)) := by
  apply (frozen_expected_logDet_tendsto a b ha hb E δ hδ).congr
  intro L
  simp only [frozenLogPotential, frozenLog, integral_const_mul, div_eq_mul_inv]
  rw [mul_comm]

/-- For each fixed positive disorder and each fixed spectral parameter, on the original
infinite-field law the normalized logarithm converges almost surely to the deterministic
pressure from the independently verified tiling argument. -/
theorem frozen_potential_ae_limit (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (δ : ℝ) (hδ : 0 < δ) (E : ℂ) :
    ∀ᵐ ω ∂disorderLaw, Tendsto (fun L : ℕ => frozenLogPotential a b L E δ ω)
      atTop (𝓝 (fixedDisorderPressure δ E)) := by
  have hc := centered_ae_tendsto_of_quadratic_variance disorderLaw
    (fun L => frozenLogPotential a b L E δ) (4*scalarRootSquareBound)
    (fun L => frozen_potential_memLp a b L E δ hδ)
    (fun L => frozen_potential_variance a b L ha hb E δ hδ)
  filter_upwards [hc] with ω hω
  have h := hω.add (frozen_potential_mean_limit a b ha hb δ hδ E)
  simp only [zero_add] at h
  exact h.congr (fun L => sub_add_cancel _ _)

theorem measurable_frozenHamiltonian (a b L : ℕ) (δ : ℝ) :
    Measurable (finiteHamiltonian a b L δ) := by
  apply measurable_pi_iff.2
  intro i
  apply measurable_pi_iff.2
  intro j
  by_cases h : i=j
  · subst j
    simp only [finiteHamiltonian, Matrix.add_apply, Matrix.of_apply, Matrix.diagonal_apply_eq]
    exact measurable_const.add (Complex.continuous_ofReal.measurable.comp
      (measurable_const.mul (measurable_pi_apply i.val)))
  · simp only [finiteHamiltonian, Matrix.add_apply, Matrix.of_apply, Matrix.diagonal_apply_ne _ h, add_zero]
    exact measurable_const

theorem frozen_potential_joint_measurable (a b L : ℕ) (δ : ℝ) :
    Measurable (fun p : Disorder × ℂ => frozenLogPotential a b L p.2 δ p.1) := by
  have hH : Measurable (fun p : Disorder × ℂ => finiteHamiltonian a b L δ p.1) :=
    (measurable_frozenHamiltonian a b L δ).comp measurable_fst
  have hshift : Measurable (fun p : Disorder × ℂ =>
    p.2 • (1 : Matrix (VolumeSite a b L) (VolumeSite a b L) ℂ)) :=
    measurable_snd.smul measurable_const
  have hM : Measurable (fun p : Disorder × ℂ => finiteHamiltonian a b L δ p.1 -
      p.2 • (1 : Matrix (VolumeSite a b L) (VolumeSite a b L) ℂ)) := by
    refine measurable_pi_iff.2 (fun i => measurable_pi_iff.2 (fun j => ?_))
    have hA := (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hH)
    have hB := (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hshift)
    exact hA.sub hB
  have hDet := continuous_id.matrix_det.measurable.comp hM
  exact measurable_const.mul (Real.measurable_log.comp hDet.norm)

theorem fixedDisorderPressure_measurable (δ : ℝ) (hδ : 0 < δ) :
    Measurable (fixedDisorderPressure δ) := by
  apply measurable_of_tendsto_metrizable (f := fun L E =>
    ∫ ω, frozenLogPotential 1 1 L E δ ω ∂disorderLaw)
  · intro L
    have hm := (frozen_potential_joint_measurable 1 1 L δ).comp
      (measurable_swap : Measurable (Prod.swap : ℂ × Disorder → Disorder × ℂ))
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  · exact tendsto_pi_nhds.mpr (fun E => frozen_potential_mean_limit 1 1
      Nat.zero_lt_one Nat.zero_lt_one δ hδ E)

/-- Quantifier order needed for the spectral limit: for almost every realization,
convergence holds for Lebesgue-almost every complex energy simultaneously. -/
theorem frozen_potential_ae_ae_limit (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᵐ ω ∂disorderLaw, ∀ᵐ E ∂(volume : Measure ℂ),
      Tendsto (fun L : ℕ => frozenLogPotential a b L E δ ω)
        atTop (𝓝 (fixedDisorderPressure δ E)) := by
  let pLim := fixedDisorderPressure δ
  let X := fun L (p : ℂ × Disorder) => frozenLogPotential a b L p.1 δ p.2 - pLim p.1
  have hm : ∀ L, Measurable (X L) := fun L =>
    (((frozen_potential_joint_measurable a b L δ).comp measurable_swap).sub
      ((fixedDisorderPressure_measurable δ hδ).comp measurable_fst))
  have hs : MeasurableSet {p : ℂ × Disorder | Tendsto (fun L => X L p) atTop (𝓝 0)} :=
    measurableSet_tendsto (𝓝 (0:ℝ)) hm
  have hf : ∀ᵐ E ∂(volume : Measure ℂ), ∀ᵐ ω ∂disorderLaw,
      Tendsto (fun L => X L (E,ω)) atTop (𝓝 0) :=
    ae_of_all _ (fun E => (frozen_potential_ae_limit a b ha hb δ hδ E).mono (fun ω h => by
      simpa only [X, pLim, sub_self] using h.sub (tendsto_const_nhds (x := pLim E))))
  have hswap := (Measure.ae_ae_comm hs).1 hf
  filter_upwards [hswap] with ω hω
  filter_upwards [hω] with E hE
  have h := hE.add (tendsto_const_nhds (x := pLim E))
  simpa only [X, zero_add, sub_add_cancel, pLim] using h


end
end PC002675
end PC2675Part29

/- Verified construction module PC2675SpectralPotential. -/
section PC2675Part30
open Filter MeasureTheory Matrix Polynomial
open scoped ENNReal Topology

namespace PC2675Fluctuation
noncomputable section

def logPotential (μ : Measure ℂ) (E : ℂ) : ℝ := ∫ z, Real.log ‖E-z‖ ∂μ

theorem integral_multiset_dirac (s : Multiset ℂ) (f : ℂ → ℝ) :
    Integrable f ((s.map Measure.dirac).sum : Measure ℂ) ∧
    (∫ z, f z ∂((s.map Measure.dirac).sum : Measure ℂ)) = (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have hz : Integrable f (Measure.dirac z) := integrable_dirac (by simp)
    simp only [Multiset.map_cons, Multiset.sum_cons]
    refine ⟨hz.add_measure ih.1, ?_⟩
    rw [integral_add_measure hz ih.1, integral_dirac, ih.2]

theorem norm_multiset_prod_eq (s : Multiset ℂ) : ‖s.prod‖ = (s.map (fun z => ‖z‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih => simp only [Multiset.prod_cons, Multiset.map_cons, norm_mul, ih]

theorem norm_det_sub_smul_eq_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (E : ℂ) :
    ‖(A-E • 1).det‖ = ‖A.charpoly.eval E‖ := by
  rw [Matrix.eval_charpoly]
  have hRel : Matrix.scalar ι E-A = -(A - E • 1) := by
    ext i j
    by_cases h : i=j
    · subst j
      simp [Matrix.scalar, Matrix.one_apply]
    · simp [Matrix.scalar, Matrix.one_apply,h]
  rw [hRel, Matrix.det_neg, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

/-- Identification with logarithmic potential of the exact *algebraic-multiplicity*
spectral measure, not with an eigenvector overlap distribution. -/
theorem spectralMeasure_logPotential {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℂ) (E : ℂ) (hA : (A - E • 1).det ≠ 0) :
    logPotential ((PC002675.spectralMeasure A : ProbabilityMeasure ℂ) : Measure ℂ) E =
      ((Fintype.card ι:ℝ)⁻¹)*Real.log ‖(A-E • 1).det‖ := by
  let S := A.charpoly.roots
  have hp := (IsAlgClosed.splits A.charpoly).eval_eq_prod_roots_of_monic A.charpoly_monic E
  have hEval : A.charpoly.eval E ≠ 0 := by
    intro he
    have hn := norm_det_sub_smul_eq_eval A E
    rw [he,norm_zero,norm_eq_zero] at hn
    exact hA hn
  have hS : ∀ z ∈ S, E-z ≠ 0 := by
    intro z hz he
    rw [sub_eq_zero.mp he] at hEval
    exact hEval (isRoot_of_mem_roots hz).eq_zero
  have hProd : ‖A.charpoly.eval E‖ = (S.map (fun z => ‖E-z‖)).prod := by
    rw [hp, norm_multiset_prod_eq, Multiset.map_map]
    rfl
  have hl : Real.log ‖A.charpoly.eval E‖ = (S.map (fun z => Real.log ‖E-z‖)).sum := by
    rw [hProd]
    have he := Real.log_multiset_prod (s := S.map (fun z => ‖E-z‖)) (by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hx
      exact norm_ne_zero_iff.mpr (hS z hz))
    simpa only [Multiset.map_map, Function.comp_apply] using he
  change (∫ z, Real.log ‖E-z‖ ∂((Fintype.card ι : ℝ≥0∞)⁻¹ • (S.map Measure.dirac).sum)) = _
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul, (integral_multiset_dirac S (fun z => Real.log ‖E-z‖)).2, ← hl,
    norm_det_sub_smul_eq_eval]


end
end PC2675Fluctuation

namespace PC002675
open PC2675Fluctuation
noncomputable section

theorem frozen_logdet_ne_zero_ae_ae (a b : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᵐ ω ∂disorderLaw, ∀ᵐ E ∂(volume : Measure ℂ),
      ∀ L : ℕ, (finiteHamiltonian a b L δ ω - E • 1).det ≠ 0 := by
  have hEach (L : ℕ) : ∀ᵐ ω ∂disorderLaw, ∀ᵐ E ∂(volume : Measure ℂ),
      (finiteHamiltonian a b L δ ω - E • 1).det ≠ 0 := by
    let D := fun p : ℂ × Disorder => (finiteHamiltonian a b L δ p.2-p.1 • 1).det
    have hM : Measurable (fun p : ℂ × Disorder =>
        finiteHamiltonian a b L δ p.2-p.1 • (1 : Matrix (VolumeSite a b L) (VolumeSite a b L) ℂ)) := by
      have hH := (measurable_frozenHamiltonian a b L δ).comp
        (measurable_snd : Measurable (Prod.snd : ℂ×Disorder → Disorder))
      have hshift : Measurable (fun p : ℂ × Disorder => p.1 •
          (1 : Matrix (VolumeSite a b L) (VolumeSite a b L) ℂ)) :=
        measurable_fst.smul measurable_const
      refine measurable_pi_iff.2 (fun i => measurable_pi_iff.2 (fun j => ?_))
      exact ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hH)).sub
        ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hshift))
    have hm : Measurable D := continuous_id.matrix_det.measurable.comp hM
    have hs : MeasurableSet {p | D p ≠ 0} := (hm (measurableSet_singleton 0)).compl
    apply (Measure.ae_ae_comm hs).1
    exact ae_of_all _ (fun E => (frozenFiniteLogDet a b L E δ hδ).1)
  filter_upwards [ae_all_iff.2 hEach] with ω hω
  exact ae_all_iff.2 hω

/-- On the same joint full-measure set, log potentials of the actual empirical
spectral measures converge. It still takes a uniqueness/compactness argument to
conclude weak convergence of the spectral measures. -/
theorem frozen_spectral_logPotential_ae_ae_limit (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᵐ ω ∂disorderLaw, ∀ᵐ E ∂(volume : Measure ℂ),
      Tendsto (fun L : ℕ =>
        logPotential ((spectralMeasure (finiteHamiltonian a b L δ ω) :
          ProbabilityMeasure ℂ) : Measure ℂ) E)
        atTop (𝓝 (fixedDisorderPressure δ E)) := by
  filter_upwards [frozen_potential_ae_ae_limit a b ha hb δ hδ, frozen_logdet_ne_zero_ae_ae a b δ hδ]
    with ω h₁ h₂
  filter_upwards [h₁,h₂] with E hp hd
  apply hp.congr
  intro L
  rw [spectralMeasure_logPotential _ _ (hd L)]
  simp only [frozenLogPotential, frozenLog, VolumeSite, Fintype.card_coe]


end
end PC002675
end PC2675Part30

/- Verified construction module PC2675CirclePotential. -/
section PC2675Part31
open Filter MeasureTheory Complex Set Real
open scoped Interval Topology ENNReal

namespace PC2675Fluctuation
noncomputable section

def angleLength : ℝ := 2 * Real.pi
def angleMeasure : Measure ℝ := volume.restrict (Ioc 0 angleLength)

theorem angleLength_pos : 0 < angleLength := mul_pos (by norm_num) Real.pi_pos
instance : IsFiniteMeasure angleMeasure := by
  unfold angleMeasure
  infer_instance

theorem angleMeasure_mass : angleMeasure.real univ = angleLength := by
  unfold angleMeasure Measure.real
  rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal angleLength_pos.le]

theorem circle_log_clip (c z : ℂ) (r : ℝ) (hr : 0 < r) :
    Real.circleAverage (fun w => Real.log ‖w-z‖) c r = Real.log (max r ‖c-z‖) := by
  rw [circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hr.ne']
  rw [Real.posLog_eq_log_max_one (mul_nonneg (inv_nonneg.mpr hr.le) (norm_nonneg _))]
  rw [← Real.log_mul hr.ne' (by positivity : max 1 (r⁻¹*‖c-z‖) ≠ 0)]
  congr 1
  rw [mul_max_of_nonneg _ _ hr.le, mul_one, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

theorem angleLog_integrable (c z : ℂ) (r : ℝ) :
    Integrable (fun θ => Real.log ‖circleMap c r θ-z‖) angleMeasure :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le angleLength_pos.le).1
    (circleIntegrable_log_norm_sub_const (c := c) (a := z) r)

theorem angleLog_integral (c z : ℂ) (r : ℝ) (hr : 0 < r) :
    (∫ θ, Real.log ‖circleMap c r θ-z‖ ∂angleMeasure) =
      angleLength * Real.log (max r ‖c-z‖) := by
  have h := circle_log_clip c z r hr
  rw [Real.circleAverage_def] at h
  change angleLength⁻¹ • (∫ θ in 0..angleLength, Real.log ‖circleMap c r θ-z‖) = _ at h
  rw [intervalIntegral.integral_of_le angleLength_pos.le, smul_eq_mul] at h
  change angleLength⁻¹ * (∫ θ, Real.log ‖circleMap c r θ-z‖ ∂angleMeasure) =
    Real.log (max r ‖c-z‖) at h
  calc
    _ = angleLength * (angleLength⁻¹ * ∫ θ, Real.log ‖circleMap c r θ-z‖ ∂angleMeasure) := by
      rw [← mul_assoc, mul_inv_cancel₀ angleLength_pos.ne', one_mul]
    _ = _ := congrArg (angleLength * ·) h

theorem angleLog_upper (c z : ℂ) (θ r R : ℝ) (hr : 0 < r) (hR : ‖z‖ ≤ R) :
    Real.log ‖circleMap c r θ-z‖ ≤ Real.log (max 1 (‖c‖+r+R)) := by
  have hs : ‖circleMap c r θ‖ ≤ ‖c‖+r := by
    have h := norm_add_le c (circleMap 0 r θ)
    rw [norm_circleMap_zero, abs_of_pos hr] at h
    simpa only [circleMap, zero_add] using h
  have h := (norm_sub_le (circleMap c r θ) z).trans (add_le_add hs hR)
  by_cases hz : circleMap c r θ-z = 0
  · simpa only [hz, norm_zero, Real.log_zero] using Real.log_nonneg (le_max_left 1 (‖c‖+r+R))
  · exact Real.log_le_log (norm_pos_iff.mpr hz) (h.trans (le_max_right _ _))

theorem angleLog_prod_integrable (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (c : ℂ) (r R : ℝ) (hr : 0 < r) (hμ : ∀ᵐ z ∂μ, ‖z‖ ≤ R) :
    Integrable (fun p : ℂ × ℝ => Real.log ‖circleMap c r p.2-p.1‖)
      (μ.prod angleMeasure) := by
  let f : ℂ × ℝ → ℝ := fun p => Real.log ‖circleMap c r p.2-p.1‖
  let C := Real.log (max 1 (‖c‖+r+R))
  have hC : 0 ≤ C := Real.log_nonneg (le_max_left _ _)
  have hf : Measurable f := Real.measurable_log.comp
    ((((continuous_circleMap c r).measurable.comp measurable_snd).sub measurable_fst).norm)
  apply (integrable_prod_iff hf.aestronglyMeasurable).2
  refine ⟨ae_of_all _ (fun z => angleLog_integrable c z r), ?_⟩
  refine (integrable_const (angleLength*(2*C-Real.log r))).mono_nonneg
    hf.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    (ae_of_all _ (fun _ => integral_nonneg (fun _ => norm_nonneg _))) ?_
  filter_upwards [hμ] with z hz
  have hI := angleLog_integrable c z r
  have hK : Integrable (fun θ => 2*C-f (z,θ)) angleMeasure := (integrable_const _).sub hI
  calc
    (∫ θ, ‖f (z,θ)‖ ∂angleMeasure) ≤ ∫ θ, 2*C-f (z,θ) ∂angleMeasure := by
      refine integral_mono hI.norm hK (fun θ => ?_)
      rw [Real.norm_eq_abs]
      have hB : f (z,θ) ≤ C := angleLog_upper c z θ r R hr hz
      exact abs_le.mpr ⟨by linarith only [hC], by linarith only [hB]⟩
    _ = angleLength*(2*C-Real.log (max r ‖c-z‖)) := by
      rw [integral_sub (integrable_const (2*C)) hI, integral_const, angleMeasure_mass, smul_eq_mul]
      change angleLength*(2*C) - (∫ θ, Real.log ‖circleMap c r θ-z‖ ∂angleMeasure) = _
      rw [angleLog_integral c z r hr]
      ring
    _ ≤ angleLength*(2*C-Real.log r) := mul_le_mul_of_nonneg_left
      (sub_le_sub_left (Real.log_le_log hr (le_max_left _ _)) _) angleLength_pos.le

def clippedPotential (μ : Measure ℂ) (r : ℝ) (c : ℂ) : ℝ :=
  ∫ z, Real.log (max r ‖c-z‖) ∂μ

theorem angleAverage_potential_eq_clipped (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (c : ℂ) (r R : ℝ) (hr : 0 < r) (hμ : ∀ᵐ z ∂μ, ‖z‖ ≤ R) :
    angleLength⁻¹ * (∫ θ, logPotential μ (circleMap c r θ) ∂angleMeasure) =
      clippedPotential μ r c := by
  have hF := angleLog_prod_integrable μ c r R hr hμ
  unfold logPotential clippedPotential
  rw [← integral_integral_swap (f := fun z θ => Real.log ‖circleMap c r θ-z‖) hF]
  simp only [angleLog_integral c _ r hr, integral_const_mul, ← mul_assoc,
    inv_mul_cancel₀ angleLength_pos.ne', one_mul]

theorem measurable_logPotential (μ : Measure ℂ) [SFinite μ] : Measurable (logPotential μ) := by
  have hf : Measurable (fun p : ℂ × ℂ => Real.log ‖p.1-p.2‖) :=
    Real.measurable_log.comp ((measurable_fst.sub measurable_snd).norm)
  exact hf.stronglyMeasurable.integral_prod_right'.measurable

/-- Translation invariance and Fubini, not polar change of coordinates, let us use
each fixed radius. Compact support only enters the legitimate angular integration. -/
theorem clippedPotential_ae_eq_of_logPotential_ae_eq (μ ν : Measure ℂ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (r R : ℝ) (hr : 0 < r)
    (hμ : ∀ᵐ z ∂μ, ‖z‖ ≤ R) (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ R)
    (h : logPotential μ =ᵐ[volume] logPotential ν) :
    clippedPotential μ r =ᵐ[volume] clippedPotential ν r := by
  let T := fun p : ℝ × ℂ => circleMap p.2 r p.1
  have hTe : T = fun p => p.2 + circleMap 0 r p.1 := by
    funext p
    simp only [T, circleMap, zero_add]
  have hT : Measurable T := by
    rw [hTe]
    exact measurable_snd.add ((continuous_circleMap 0 r).measurable.comp measurable_fst)
  have hm : MeasurableSet {p | logPotential μ (T p) = logPotential ν (T p)} :=
    measurableSet_eq_fun ((measurable_logPotential μ).comp hT) ((measurable_logPotential ν).comp hT)
  have hθ : ∀ᵐ θ ∂angleMeasure, ∀ᵐ c ∂(volume : Measure ℂ),
      logPotential μ (T (θ,c)) = logPotential ν (T (θ,c)) := by
    refine ae_of_all _ (fun θ => ?_)
    simpa only [hTe] using (measurePreserving_add_right (volume : Measure ℂ)
      (circleMap 0 r θ)).quasiMeasurePreserving.ae h
  have hc := (Measure.ae_ae_comm hm).1 hθ
  filter_upwards [hc] with c hc
  rw [← angleAverage_potential_eq_clipped μ c r R hr hμ,
    ← angleAverage_potential_eq_clipped ν c r R hr hν,
    integral_congr_ae hc]


end
end PC2675Fluctuation
end PC2675Part31

/- Verified construction module PC2675RadialKernel. -/
section PC2675Part32
open Filter MeasureTheory Metric Set Complex
open scoped Topology ENNReal CompactlySupported

namespace PC2675Fluctuation
noncomputable section

def radialKernel (r : ℝ) (w : ℂ) : ℝ :=
  Real.log (max (2*r) ‖w‖)-Real.log (max r ‖w‖)

theorem continuous_clippedLog (r : ℝ) (hr : 0 < r) :
    Continuous (fun w : ℂ => Real.log (max r ‖w‖)) :=
  (continuous_const.max continuous_norm).log (fun w => (hr.trans_le (le_max_left _ _)).ne')

theorem radialKernel_continuous (r : ℝ) (hr : 0 < r) : Continuous (radialKernel r) :=
  (continuous_clippedLog (2*r) (by positivity)).sub (continuous_clippedLog r hr)

theorem radialKernel_nonneg (r : ℝ) (hr : 0 < r) (w : ℂ) : 0 ≤ radialKernel r w :=
  sub_nonneg.mpr (Real.log_le_log (hr.trans_le (le_max_left _ _))
    (max_le_max (by linarith only [hr]) le_rfl))

theorem radialKernel_zero_of_ge {r : ℝ} {w : ℂ} (hw : 2*r ≤ ‖w‖) (hr : 0 < r) :
    radialKernel r w = 0 := by
  have hw' : r ≤ ‖w‖ := (show r ≤ 2*r by linarith only [hr]).trans hw
  simp only [radialKernel, max_eq_right hw, max_eq_right hw', sub_self]

theorem radialKernel_hasCompactSupport (r : ℝ) (hr : 0 < r) : HasCompactSupport (radialKernel r) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℂ) (2*r)) ?_
  intro w hw
  change radialKernel r w ≠ 0 at hw
  rw [mem_closedBall, dist_zero_right]
  exact (lt_of_not_ge (fun h => hw (radialKernel_zero_of_ge h hr))).le

theorem radialKernel_zero_value (r : ℝ) (hr : 0 < r) : radialKernel r 0 = Real.log 2 := by
  have hD : 0 < 2*r := by positivity
  simp only [radialKernel, norm_zero, max_eq_left hr.le, max_eq_left hD.le,
    Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hr.ne', add_sub_cancel_right]

def radialNormalizer (r : ℝ) : ℝ := ∫ w, radialKernel r w ∂(volume : Measure ℂ)

theorem radialNormalizer_pos (r : ℝ) (hr : 0 < r) : 0 < radialNormalizer r :=
  (radialKernel_continuous r hr).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (radialKernel_hasCompactSupport r hr) (radialKernel_nonneg r hr)
    (x := (0:ℂ)) (by rw [radialKernel_zero_value r hr]; exact (Real.log_pos (by norm_num)).ne')

theorem clippedLog_integrable (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (c : ℂ) (r R : ℝ) (hr : 0 < r) (hμ : ∀ᵐ z ∂μ, ‖z‖ ≤ R) :
    Integrable (fun z => Real.log (max r ‖c-z‖)) μ := by
  have hM : μ.restrict (closedBall 0 R) = μ :=
    Measure.restrict_eq_self_of_ae_mem (hμ.mono (fun z hz => by
      simpa only [mem_closedBall, dist_zero_right] using hz))
  have hC : Continuous (fun z : ℂ => Real.log (max r ‖c-z‖)) :=
    (continuous_clippedLog r hr).comp ((continuous_const : Continuous (fun _ : ℂ => c)).sub continuous_id)
  have h := hC.continuousOn.integrableOn_compact (μ := μ) (isCompact_closedBall (0:ℂ) R)
  rwa [IntegrableOn,hM] at h

theorem radial_convolution_ae_eq_of_potential (μ ν : Measure ℂ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (r R : ℝ) (hr : 0 < r)
    (hμ : ∀ᵐ z ∂μ, ‖z‖ ≤ R) (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ R)
    (h : logPotential μ =ᵐ[volume] logPotential ν) :
    (fun c => ∫ z, radialKernel r (c-z) ∂μ) =ᵐ[volume]
      (fun c => ∫ z, radialKernel r (c-z) ∂ν) := by
  have hr2 : 0 < 2*r := by positivity
  filter_upwards [clippedPotential_ae_eq_of_logPotential_ae_eq μ ν r R hr hμ hν h,
    clippedPotential_ae_eq_of_logPotential_ae_eq μ ν (2*r) R hr2 hμ hν h] with c h1 h2
  change (∫ z, radialKernel r (c-z) ∂μ) = ∫ z, radialKernel r (c-z) ∂ν
  unfold radialKernel
  rw [integral_sub (clippedLog_integrable μ c (2*r) R hr2 hμ)
      (clippedLog_integrable μ c r R hr hμ),
    integral_sub (clippedLog_integrable ν c (2*r) R hr2 hν)
      (clippedLog_integrable ν c r R hr hν)]
  change clippedPotential μ (2*r) c - clippedPotential μ r c =
    clippedPotential ν (2*r) c - clippedPotential ν r c
  rw [h1,h2]

theorem radial_test_product_compact (f : C_c(ℂ,ℝ)) (r : ℝ) (hr : 0 < r) :
    HasCompactSupport (fun p : ℂ × ℂ => f p.1 * radialKernel r (p.1-p.2)) := by
  have ht : IsCompact (tsupport (f : ℂ → ℝ)) := f.hasCompactSupport
  obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp ht.isBounded
  refine HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0:ℂ) C).prod (isCompact_closedBall (0:ℂ) (C+2*r))) ?_
  intro p hp
  have hp' : f p.1 * radialKernel r (p.1-p.2) ≠ 0 := hp
  have h1 : ‖p.1‖ ≤ C := hC _ (subset_tsupport _ (left_ne_zero_of_mul hp'))
  have h2 : ‖p.1-p.2‖ < 2*r := lt_of_not_ge
    (fun hh => right_ne_zero_of_mul hp' (radialKernel_zero_of_ge hh hr))
  have h3 : ‖p.2‖ ≤ ‖p.1‖+‖p.1-p.2‖ := by
    conv_lhs => rw [show p.2 = p.1-(p.1-p.2) by abel]
    exact norm_sub_le _ _
  change p.1 ∈ closedBall 0 C ∧ p.2 ∈ closedBall 0 (C+2*r)
  simp only [mem_closedBall, dist_zero_right]
  exact ⟨h1, by linarith only [h1,h2,h3]⟩

theorem radial_test_convolution_integral_eq (μ ν : Measure ℂ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (r R : ℝ) (hr : 0 < r)
    (hμ : ∀ᵐ z ∂μ, ‖z‖ ≤ R) (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ R)
    (h : logPotential μ =ᵐ[volume] logPotential ν) (f : C_c(ℂ,ℝ)) :
    (∫ z, (∫ y, f (z+y) * radialKernel r y ∂(volume : Measure ℂ)) ∂μ) =
      ∫ z, (∫ y, f (z+y) * radialKernel r y ∂(volume : Measure ℂ)) ∂ν := by
  let g := fun c z => f c * radialKernel r (c-z)
  have hg : Continuous (Function.uncurry g) :=
    (f.continuous.comp continuous_fst).mul ((radialKernel_continuous r hr).comp
      (continuous_fst.sub continuous_snd))
  have hgc : HasCompactSupport (Function.uncurry g) := radial_test_product_compact f r hr
  have hshift (z : ℂ) :
      (∫ y, f (z+y)*radialKernel r y ∂(volume : Measure ℂ)) =
        ∫ c, g c z ∂(volume : Measure ℂ) := by
    rw [← integral_add_right_eq_self (fun c => g c z) z]
    simp only [g, add_sub_cancel_right, add_sub_cancel_left, add_comm]
  simp_rw [hshift]
  rw [← integral_integral_swap_of_hasCompactSupport (μ := (volume : Measure ℂ)) (ν := μ) hg hgc,
    ← integral_integral_swap_of_hasCompactSupport (μ := (volume : Measure ℂ)) (ν := ν) hg hgc]
  apply integral_congr_ae
  filter_upwards [radial_convolution_ae_eq_of_potential μ ν r R hr hμ hν h] with c hc
  change (∫ z, f c * radialKernel r (c-z) ∂μ) = ∫ z, f c * radialKernel r (c-z) ∂ν
  rw [integral_const_mul, integral_const_mul]
  exact congrArg (f c * ·) hc


end
end PC2675Fluctuation
end PC2675Part32

/- Verified construction module PC2675PotentialUnique. -/
section PC2675Part33
open Filter MeasureTheory Metric Set
open scoped Topology ENNReal CompactlySupported

namespace PC2675Fluctuation
noncomputable section

def radialAverage (r : ℝ) (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  (radialNormalizer r)⁻¹ * (∫ w, f (z+w)*radialKernel r w ∂(volume : Measure ℂ))

theorem measurable_radialAverage (r : ℝ) (hr : 0 < r) {f : ℂ → ℝ} (hf : Continuous f) :
    Measurable (radialAverage r f) := by
  have hl : Measurable (fun p : ℂ × ℂ => f (p.1+p.2)*radialKernel r p.2) :=
    (hf.measurable.comp (measurable_fst.add measurable_snd)).mul
      ((radialKernel_continuous r hr).measurable.comp measurable_snd)
  exact measurable_const.mul hl.stronglyMeasurable.integral_prod_right'.measurable

theorem radial_integrand_integrable (r : ℝ) (hr : 0 < r) {f : ℂ → ℝ} (hf : Continuous f) (z : ℂ) :
    Integrable (fun w => f (z+w)*radialKernel r w) (volume : Measure ℂ) := by
  have hC : Continuous (fun w : ℂ => f (z+w)*radialKernel r w) :=
    (hf.comp ((continuous_const : Continuous (fun _ : ℂ => z)).add continuous_id)).mul
      (radialKernel_continuous r hr)
  apply hC.integrable_of_hasCompactSupport
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℂ) (2*r)) ?_
  intro w hw
  change f (z+w)*radialKernel r w ≠ 0 at hw
  rw [mem_closedBall, dist_zero_right]
  exact (lt_of_not_ge (fun hh => right_ne_zero_of_mul hw (radialKernel_zero_of_ge hh hr))).le

theorem norm_radialAverage_sub_le (r : ℝ) (hr : 0 < r) {f : ℂ → ℝ} (hf : Continuous f)
    (z : ℂ) (ε : ℝ) (hε : 0 ≤ ε)
    (hnear : ∀ w : ℂ, ‖w‖ ≤ 2*r → ‖f (z+w)-f z‖ ≤ ε) :
    ‖radialAverage r f z - f z‖ ≤ ε := by
  let K := radialNormalizer r
  have hK : 0 < K := radialNormalizer_pos r hr
  have hk : Integrable (radialKernel r) (volume : Measure ℂ) :=
    (radialKernel_continuous r hr).integrable_of_hasCompactSupport (radialKernel_hasCompactSupport r hr)
  have hi := radial_integrand_integrable r hr hf z
  let F : ℂ → ℝ := fun w => (f (z+w)-f z)*radialKernel r w
  have hI : (∫ w, F w ∂(volume : Measure ℂ)) =
      (∫ w, f (z+w)*radialKernel r w ∂(volume : Measure ℂ)) - f z*K := by
    simp only [F, sub_mul, K, radialNormalizer]
    rw [integral_sub hi (hk.const_mul _), integral_const_mul]
  have hN : (∫ w, ε*radialKernel r w ∂(volume : Measure ℂ)) = ε*K :=
    integral_const_mul ε (radialKernel r)
  have hb : ‖∫ w, F w ∂(volume : Measure ℂ)‖ ≤ ε*K := by
    rw [← hN]
    refine norm_integral_le_of_norm_le (hk.const_mul _) (ae_of_all _ (fun w => ?_))
    by_cases hw : ‖w‖ ≤ 2*r
    · change ‖(f (z+w)-f z)*radialKernel r w‖ ≤ ε*radialKernel r w
      rw [norm_mul, Real.norm_eq_abs (radialKernel r w), abs_of_nonneg (radialKernel_nonneg r hr w)]
      exact mul_le_mul_of_nonneg_right (hnear w hw) (radialKernel_nonneg r hr w)
    · simp [F,radialKernel_zero_of_ge (le_of_not_ge hw) hr]
  have he : radialAverage r f z-f z = K⁻¹*(∫ w, F w ∂(volume : Measure ℂ)) := by
    rw [hI]
    change K⁻¹*(∫ w, f (z+w)*radialKernel r w ∂(volume : Measure ℂ))-f z = _
    field_simp [hK.ne']
  rw [he, norm_mul, Real.norm_eq_abs (K⁻¹), abs_of_pos (inv_pos.mpr hK)]
  exact (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hK.le)).trans_eq (by
    rw [mul_comm ε K, ← mul_assoc, inv_mul_cancel₀ hK.ne', one_mul])

theorem radialAverage_uniform_approx (f : ℂ →C_c ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ r > 0, ∀ z, ‖radialAverage r f z-f z‖ ≤ ε := by
  have hUC := f.hasCompactSupport.uniformContinuous_of_continuous f.continuous
  obtain ⟨d,hd,hD⟩ := Metric.uniformContinuous_iff.1 hUC ε hε
  refine ⟨d/3, by positivity, fun z => ?_⟩
  apply norm_radialAverage_sub_le (d/3) (by positivity) f.continuous z ε hε.le
  intro w hw
  have hDist : dist (z+w) z < d := by
    rw [dist_eq_norm, add_sub_cancel_left]
    linarith only [hw,hd]
  exact (by simpa only [dist_eq_norm] using hD hDist :
    ‖f (z+w)-f z‖ < ε).le

theorem radialAverage_integral_error {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (f : ℂ →C_c ℝ) {r ε : ℝ} (hr : 0 < r) (hε : 0 ≤ ε)
    (h : ∀ z, ‖radialAverage r f z-f z‖ ≤ ε) :
    ‖(∫ z, radialAverage r f z ∂μ) - ∫ z, f z ∂μ‖ ≤ ε := by
  have hB := ((f.integrable (μ := μ)).norm.add (integrable_const ε))
  have hI : Integrable (radialAverage r f) μ := by
    refine hB.mono' (measurable_radialAverage r hr f.continuous).aestronglyMeasurable
      (ae_of_all _ (fun z => ?_))
    change ‖radialAverage r f z‖ ≤ ‖f z‖+ε
    have hNorm := norm_add_le (radialAverage r f z-f z) (f z)
    rw [sub_add_cancel] at hNorm
    linarith only [hNorm,h z]
  rw [← integral_sub hI f.integrable]
  exact (norm_integral_le_of_norm_le_const (ae_of_all _ h)).trans_eq (by simp)

/-- Compactly supported probability measures with equal logarithmic potential a.e.
coincide. No distributional Laplacian or π-system of balls is needed. -/
theorem measure_eq_of_logPotential_ae_eq (μ ν : Measure ℂ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (R : ℝ)
    (hμ : ∀ᵐ z ∂μ, ‖z‖ ≤ R) (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ R)
    (h : logPotential μ =ᵐ[volume] logPotential ν) : μ = ν := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  let Iμ := ∫ z, f z ∂μ
  let Iν := ∫ z, f z ∂ν
  by_contra hn
  have hD : 0 < ‖Iμ-Iν‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  let ε := ‖Iμ-Iν‖/3
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨r,hr,hU⟩ := radialAverage_uniform_approx f ε hε
  let C := ∫ z, radialAverage r f z ∂μ
  have hEq : C = ∫ z, radialAverage r f z ∂ν := by
    dsimp only [C, radialAverage]
    rw [integral_const_mul, integral_const_mul,
      radial_test_convolution_integral_eq μ ν r R hr hμ hν h f]
  have hOne : ‖C-Iμ‖ ≤ ε := radialAverage_integral_error f hr hε.le hU
  have hTwo : ‖C-Iν‖ ≤ ε := by
    rw [hEq]
    exact radialAverage_integral_error f hr hε.le hU
  have h3 : ‖Iμ-Iν‖ ≤ ‖C-Iμ‖+‖C-Iν‖ := by
    rw [norm_sub_rev C Iμ, ← sub_add_sub_cancel Iμ C Iν]
    exact norm_add_le _ _
  dsimp only [ε] at hOne hTwo
  linarith only [hD,hOne,hTwo,h3]


end
end PC2675Fluctuation
end PC2675Part33

/- Verified construction module PC2675LogPlane. -/
section PC2675Part34
open Filter MeasureTheory Set Real Complex
open scoped ENNReal Topology

namespace PC2675Fluctuation
noncomputable section

def logLoss (τ : ℝ) (w : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal ‖Real.log (max τ ‖w‖) - Real.log ‖w‖‖

theorem measurable_logLoss (τ : ℝ) : Measurable (logLoss τ) :=
  ENNReal.measurable_ofReal.comp ((Real.measurable_log.comp
    (measurable_const.max continuous_norm.measurable)).sub
    (Real.measurable_log.comp continuous_norm.measurable)).norm

theorem weighted_logLoss_le {s τ : ℝ} (hs : 0 < s) (hτ : 0 < τ) (hst : s ≤ τ) :
    s*‖Real.log (max τ s)-Real.log s‖ ≤ τ := by
  have h : 0 ≤ Real.log τ-Real.log s := sub_nonneg.mpr (Real.log_le_log hs hst)
  rw [max_eq_left hst, Real.norm_eq_abs, abs_of_nonneg h, ← Real.log_div hτ.ne' hs.ne']
  have hLog := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hτ hs)) hs.le
  have hE : s*(τ/s - 1) = τ - s := by field_simp [hs.ne']
  rw [hE] at hLog
  exact hLog.trans (sub_le_self _ hs.le)

theorem lintegral_logLoss_le (τ : ℝ) (hτ : 0 < τ) :
    (∫⁻ w : ℂ, logLoss τ w) ≤ ENNReal.ofReal (2*Real.pi*τ^2) := by
  let P := Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi
  let D := Ioc (0:ℝ) τ ×ˢ Ioo (-Real.pi) Real.pi
  have hP : MeasurableSet P := measurableSet_Ioi.prod measurableSet_Ioo
  have hD : MeasurableSet D := measurableSet_Ioc.prod measurableSet_Ioo
  have hdom : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)).restrict P,
      ENNReal.ofReal p.1 • logLoss τ (Complex.polarCoord.symm p) ≤
        D.indicator (fun _ => ENNReal.ofReal τ) p := by
    filter_upwards [ae_restrict_mem hP] with p hp
    have hs : 0 < p.1 := hp.1
    rw [logLoss, Complex.norm_polarCoord_symm, abs_of_pos hs, smul_eq_mul,
      ← ENNReal.ofReal_mul hs.le]
    by_cases hst : p.1 ≤ τ
    · rw [indicator_of_mem (show p ∈ D from ⟨⟨hs,hst⟩,hp.2⟩)]
      exact ENNReal.ofReal_le_ofReal (weighted_logLoss_le hs hτ hst)
    · simp only [max_eq_right (le_of_not_ge hst), sub_self, norm_zero, mul_zero, ENNReal.ofReal_zero,
        zero_le]
  rw [← Complex.lintegral_comp_polarCoord_symm]
  change (∫⁻ p in P, ENNReal.ofReal p.1 • logLoss τ (Complex.polarCoord.symm p)) ≤ _
  calc
    _ ≤ ∫⁻ p in P, D.indicator (fun _ => ENNReal.ofReal τ) p := lintegral_mono_ae hdom
    _ ≤ ∫⁻ p : ℝ × ℝ, D.indicator (fun _ => ENNReal.ofReal τ) p :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := by
      rw [lintegral_indicator_const hD, show D = Ioc (0:ℝ) τ ×ˢ Ioo (-Real.pi) Real.pi from rfl,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioo, sub_zero,
        sub_neg_eq_add, ← ENNReal.ofReal_mul hτ.le, ← ENNReal.ofReal_mul hτ.le]
      congr 1
      ring

theorem lintegral_logLoss_shift (τ : ℝ) (z : ℂ) :
    (∫⁻ c : ℂ, logLoss τ (c-z)) = ∫⁻ c : ℂ, logLoss τ c := by
  simp only [sub_eq_add_neg]
  exact lintegral_add_right_eq_self (logLoss τ) (-z)

theorem lintegral_logLoss_over_measure (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (τ : ℝ) (hτ : 0 < τ) :
    (∫⁻ c : ℂ, ∫⁻ z, logLoss τ (c-z) ∂μ) ≤ ENNReal.ofReal (2*Real.pi*τ^2) := by
  have hm : Measurable (Function.uncurry (fun c z : ℂ => logLoss τ (c-z))) :=
    (measurable_logLoss τ).comp (measurable_fst.sub measurable_snd)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp_rw [lintegral_logLoss_shift]
  simpa using lintegral_logLoss_le τ hτ


end
end PC2675Fluctuation
end PC2675Part34

/- Verified construction module PC2675ClippedWeak. -/
section PC2675Part35
open Filter MeasureTheory Set Metric
open scoped ENNReal Topology BoundedContinuousFunction

namespace PC2675Fluctuation
noncomputable section

theorem measurable_clippedPotential (μ : Measure ℂ) [SFinite μ] (τ : ℝ) :
    Measurable (clippedPotential μ τ) := by
  have hf : Measurable (fun p : ℂ × ℂ => Real.log (max τ ‖p.1-p.2‖)) :=
    Real.measurable_log.comp (measurable_const.max (measurable_fst.sub measurable_snd).norm)
  exact hf.stronglyMeasurable.integral_prod_right'.measurable

theorem norm_of_log_between {l u x : ℝ} (hl : 0 < l) (hx : l ≤ x) (hu : x ≤ u) :
    ‖Real.log x‖ ≤ |Real.log l|+|Real.log u| := by
  rw [Real.norm_eq_abs]
  have hLo := Real.log_le_log hl hx
  have hHi := Real.log_le_log (hl.trans_le hx) hu
  exact abs_le.mpr ⟨by linarith only [hLo, neg_abs_le (Real.log l), abs_nonneg (Real.log u)],
    by linarith only [hHi, le_abs_self (Real.log u), abs_nonneg (Real.log l)]⟩

theorem clippedPotential_norm_le (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (τ R S : ℝ) (hτ : 0 < τ) (hμ : ∀ᵐ z ∂μ, ‖z‖ ≤ R)
    (c : ℂ) (hc : ‖c‖ ≤ S) :
    ‖clippedPotential μ τ c‖ ≤ |Real.log τ|+|Real.log (max τ (S+R))| := by
  refine (norm_integral_le_of_norm_le_const (C := |Real.log τ|+|Real.log (max τ (S+R))|) ?_).trans_eq (by simp)
  filter_upwards [hμ] with z hz
  exact norm_of_log_between hτ (le_max_left _ _)
    (max_le_max le_rfl ((norm_sub_le c z).trans (add_le_add hc hz)))

/-- The lower-clipped potential is weakly continuous on measures carried by a
fixed disk. On that disk a continuous cap at the top changes no integrals. -/
theorem clippedPotential_tendsto {m : ℕ → ProbabilityMeasure ℂ} {μ : ProbabilityMeasure ℂ}
    (h : Tendsto m atTop (𝓝 μ)) (R τ : ℝ) (hτ : 0 < τ)
    (hM : ∀ n, ∀ᵐ z ∂(m n : Measure ℂ), ‖z‖ ≤ R)
    (hμ : ∀ᵐ z ∂(μ : Measure ℂ), ‖z‖ ≤ R) (c : ℂ) :
    Tendsto (fun n => clippedPotential (m n) τ c) atTop (𝓝 (clippedPotential μ τ c)) := by
  let B := max τ (‖c‖+R)
  let f := fun z : ℂ => Real.log (max τ (min B ‖c-z‖))
  have hF : Continuous f := (continuous_const.max (continuous_const.min
    ((continuous_const : Continuous (fun _ : ℂ => c)).sub continuous_id).norm)).log
      (fun z => (hτ.trans_le (le_max_left _ _)).ne')
  have hNorm (z : ℂ) : ‖f z‖ ≤ |Real.log τ|+|Real.log B| :=
    norm_of_log_between hτ (le_max_left _ _) (max_le (le_max_left _ _) (min_le_left _ _))
  let g := BoundedContinuousFunction.ofNormedAddCommGroup f hF _ hNorm
  have hEq (z : ℂ) (hz : ‖z‖ ≤ R) : g z = Real.log (max τ ‖c-z‖) := by
    change f z = _
    have hB : ‖c-z‖ ≤ B := ((norm_sub_le c z).trans (add_le_add le_rfl hz)).trans (le_max_right _ _)
    simp only [f, min_eq_right hB]
  have hIm (n : ℕ) : (∫ z, g z ∂(m n : Measure ℂ)) = clippedPotential (m n) τ c :=
    integral_congr_ae ((hM n).mono (fun z hz => hEq z hz))
  have hIμ : (∫ z, g z ∂(μ : Measure ℂ)) = clippedPotential μ τ c :=
    integral_congr_ae (hμ.mono (fun z hz => hEq z hz))
  rw [← hIμ]
  exact ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h) g).congr hIm

theorem logKernel_integrable_ae (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (R : ℝ) (hμ : ∀ᵐ z ∂μ, ‖z‖ ≤ R) :
    ∀ᵐ c ∂(volume : Measure ℂ), Integrable (fun z => Real.log ‖c-z‖) μ := by
  let F := fun c : ℂ => ∫⁻ z, logLoss 1 (c-z) ∂μ
  have hm : Measurable F := Measurable.lintegral_prod_right (f := fun c z : ℂ =>
    logLoss 1 (c-z)) ((measurable_logLoss 1).comp (measurable_fst.sub measurable_snd))
  have hb : (∫⁻ c, F c) ≠ ∞ :=
    ((lintegral_logLoss_over_measure μ 1 (by norm_num)).trans_lt ENNReal.ofReal_lt_top).ne
  filter_upwards [ae_lt_top hm hb] with c hc
  let d := fun z : ℂ => Real.log (max 1 ‖c-z‖)-Real.log ‖c-z‖
  have hd : Measurable d := (Real.measurable_log.comp (measurable_const.max
    ((measurable_const : Measurable (fun _ : ℂ => c)).sub measurable_id).norm)).sub
    (Real.measurable_log.comp ((measurable_const : Measurable (fun _ : ℂ => c)).sub measurable_id).norm)
  have hI : Integrable d μ :=
    ⟨hd.aestronglyMeasurable, (hasFiniteIntegral_iff_norm d).2 hc⟩
  have h := (clippedLog_integrable μ c 1 R (by norm_num) hμ).sub hI
  exact h.congr (ae_of_all _ (fun z => by
    change Real.log (max 1 ‖c-z‖) -
      (Real.log (max 1 ‖c-z‖)-Real.log ‖c-z‖) = Real.log ‖c-z‖
    ring))

theorem potential_clip_loss_pointwise (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (τ R : ℝ) (hτ : 0 < τ) (hμ : ∀ᵐ z ∂μ, ‖z‖ ≤ R) :
    ∀ᵐ c ∂(volume : Measure ℂ),
      ENNReal.ofReal ‖clippedPotential μ τ c-logPotential μ c‖ ≤ ∫⁻ z, logLoss τ (c-z) ∂μ := by
  filter_upwards [logKernel_integrable_ae μ R hμ] with c hc
  have hi := clippedLog_integrable μ c τ R hτ hμ
  unfold clippedPotential logPotential
  rw [← integral_sub hi hc]
  refine (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)).trans_eq ?_
  exact ofReal_integral_eq_lintegral_ofReal (hi.sub hc).norm (ae_of_all _ (fun z => norm_nonneg _))


end
end PC2675Fluctuation
end PC2675Part35

/- Verified construction module PC2675PotentialIdentify. -/
section PC2675Part36
open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

namespace PC2675Fluctuation
noncomputable section

abbrev energyBallLaw (S : ℝ) : Measure ℂ := volume.restrict (closedBall 0 S)

instance (S : ℝ) : IsFiniteMeasure (energyBallLaw S) :=
  isFiniteMeasure_restrict.2 ((isCompact_closedBall (0:ℂ) S).measure_lt_top (μ := volume)).ne

theorem clippedPotential_L1_tendsto {m : ℕ → ProbabilityMeasure ℂ} {μ : ProbabilityMeasure ℂ}
    (h : Tendsto m atTop (𝓝 μ)) (R S τ : ℝ) (hτ : 0 < τ)
    (hM : ∀ n, ∀ᵐ z ∂(m n : Measure ℂ), ‖z‖ ≤ R)
    (hμ : ∀ᵐ z ∂(μ : Measure ℂ), ‖z‖ ≤ R) :
    Tendsto (fun n => ∫⁻ c, ENNReal.ofReal ‖clippedPotential (m n) τ c -
      clippedPotential μ τ c‖ ∂energyBallLaw S) atTop (𝓝 0) := by
  let η := energyBallLaw S
  let K := |Real.log τ|+|Real.log (max τ (S+R))|
  let F := fun n c => ENNReal.ofReal ‖clippedPotential (m n) τ c - clippedPotential μ τ c‖
  have hm (n : ℕ) : Measurable (F n) := ENNReal.measurable_ofReal.comp
    (((measurable_clippedPotential (m n) τ).sub (measurable_clippedPotential μ τ)).norm)
  have hb (n : ℕ) : F n ≤ᵐ[η] (fun _ => ENNReal.ofReal (2*K)) := by
    filter_upwards [ae_restrict_mem (isClosed_closedBall (x := (0:ℂ)) (ε := S)).measurableSet] with c hc
    have hc' : ‖c‖ ≤ S := by simpa only [mem_closedBall, dist_zero_right] using hc
    have h1 := clippedPotential_norm_le (m n) τ R S hτ (hM n) c hc'
    have h2 := clippedPotential_norm_le μ τ R S hτ hμ c hc'
    have h12 : ‖clippedPotential (m n) τ c‖+‖clippedPotential μ τ c‖ ≤ K+K := add_le_add h1 h2
    exact ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans (h12.trans_eq (by ring)))
  have hK : (∫⁻ _ : ℂ, ENNReal.ofReal (2*K) ∂η) ≠ ∞ := by
    rw [lintegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top η _)
  have hp : ∀ᵐ c ∂η, Tendsto (fun n => F n c) atTop (𝓝 (0:ℝ≥0∞)) := by
    refine ae_of_all _ (fun c => ?_)
    have ht := (clippedPotential_tendsto h R τ hτ hM hμ c).sub
      (tendsto_const_nhds (x := clippedPotential μ τ c))
    have hc := (ENNReal.continuous_ofReal.tendsto _).comp ht.norm
    simpa only [F, Function.comp_def, sub_self, norm_zero, ENNReal.ofReal_zero] using hc
  simpa only [lintegral_zero] using
    tendsto_lintegral_of_dominated_convergence (f := fun _ => 0)
      (fun _ => ENNReal.ofReal (2*K)) hm hb hK hp

theorem logPotential_L1_le_clipped {m : ℕ → ProbabilityMeasure ℂ} {μ : ProbabilityMeasure ℂ}
    (R S τ : ℝ) (hτ : 0 < τ)
    (hM : ∀ n, ∀ᵐ z ∂(m n : Measure ℂ), ‖z‖ ≤ R)
    (hμ : ∀ᵐ z ∂(μ : Measure ℂ), ‖z‖ ≤ R) (n : ℕ) :
    (∫⁻ c, ENNReal.ofReal ‖logPotential (m n) c-logPotential μ c‖ ∂energyBallLaw S) ≤
      ENNReal.ofReal (2*Real.pi*τ^2) +
      (∫⁻ c, ENNReal.ofReal ‖clippedPotential (m n) τ c-clippedPotential μ τ c‖ ∂energyBallLaw S) +
      ENNReal.ofReal (2*Real.pi*τ^2) := by
  let η := energyBallLaw S
  let U := logPotential (m n)
  let V := logPotential μ
  let p := clippedPotential (m n) τ
  let q := clippedPotential μ τ
  let A := fun c => ∫⁻ z, logLoss τ (c-z) ∂(m n : Measure ℂ)
  let B := fun c => ENNReal.ofReal ‖p c - q c‖
  let C := fun c => ∫⁻ z, logLoss τ (c-z) ∂(μ : Measure ℂ)
  let D := ENNReal.ofReal (2*Real.pi*τ^2)
  have hm (ν : ProbabilityMeasure ℂ) : Measurable (fun c => ∫⁻ z, logLoss τ (c-z) ∂(ν : Measure ℂ)) :=
    Measurable.lintegral_prod_right (f := fun c z => logLoss τ (c-z))
      ((measurable_logLoss τ).comp (measurable_fst.sub measurable_snd))
  have hae : ∀ᵐ c ∂η, ENNReal.ofReal ‖U c-V c‖ ≤ A c+B c+C c := by
    filter_upwards [ae_mono Measure.restrict_le_self (potential_clip_loss_pointwise (m n) τ R hτ (hM n)),
      ae_mono Measure.restrict_le_self (potential_clip_loss_pointwise μ τ R hτ hμ)]
      with c hp hq
    have hb : ‖U c - V c‖ ≤ ‖p c-U c‖+‖p c-q c‖+‖q c-V c‖ := by
      rw [norm_sub_rev (p c) (U c)]
      calc
        _ = ‖(U c-p c)+(p c-q c)+(q c-V c)‖ := by congr 1; ring
        _ ≤ _ := (norm_add_le _ _).trans
          (add_le_add (norm_add_le _ _) le_rfl)
    have hE := ENNReal.ofReal_le_ofReal hb
    rw [ENNReal.ofReal_add (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _),
      ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)] at hE
    exact hE.trans (add_le_add (add_le_add hp le_rfl) hq)
  have hA : (∫⁻ c, A c ∂η) ≤ D :=
    (lintegral_mono' (Measure.restrict_le_self) le_rfl).trans (lintegral_logLoss_over_measure (m n) τ hτ)
  have hC : (∫⁻ c, C c ∂η) ≤ D :=
    (lintegral_mono' (Measure.restrict_le_self) le_rfl).trans (lintegral_logLoss_over_measure μ τ hτ)
  change (∫⁻ c, ENNReal.ofReal ‖U c-V c‖ ∂η) ≤ D+(∫⁻ c, B c ∂η)+D
  calc
    _ ≤ ∫⁻ c, A c+B c+C c ∂η := lintegral_mono_ae hae
    _ = (∫⁻ c, A c ∂η)+(∫⁻ c, B c ∂η)+(∫⁻ c, C c ∂η) := by
      rw [lintegral_add_right _ (hm μ), lintegral_add_left (hm (m n))]
    _ ≤ _ := add_le_add (add_le_add hA le_rfl) hC

/-- If a spectral subsequence already converges weakly and its actual log potentials
converge pointwise a.e., that pointwise function is the weak limit's log potential. -/
theorem logPotential_identify_weak_limit {m : ℕ → ProbabilityMeasure ℂ} {μ : ProbabilityMeasure ℂ}
    (h : Tendsto m atTop (𝓝 μ)) (R : ℝ)
    (hM : ∀ n, ∀ᵐ z ∂(m n : Measure ℂ), ‖z‖ ≤ R)
    (hμ : ∀ᵐ z ∂(μ : Measure ℂ), ‖z‖ ≤ R)
    {F : ℂ → ℝ} (hF : Measurable F)
    (ha : ∀ᵐ c ∂(volume : Measure ℂ), Tendsto (fun n => logPotential (m n) c)
      atTop (𝓝 (F c))) :
    F =ᵐ[volume] logPotential μ := by
  let f := fun c => ENNReal.ofReal ‖F c-logPotential μ c‖
  let g := fun n c => ENNReal.ofReal ‖logPotential (m n) c-logPotential μ c‖
  have hf : Measurable f :=
    ENNReal.measurable_ofReal.comp (hF.sub (measurable_logPotential μ)).norm
  have hg (n : ℕ) : Measurable (g n) := ENNReal.measurable_ofReal.comp
    ((measurable_logPotential (m n)).sub (measurable_logPotential μ)).norm
  have ht : ∀ᵐ c ∂(volume : Measure ℂ), Tendsto (fun n => g n c) atTop (𝓝 (f c)) := by
    filter_upwards [ha] with c hc
    exact (ENNReal.continuous_ofReal.tendsto _).comp
      (hc.sub (tendsto_const_nhds (x := logPotential μ c))).norm
  have hBall (S : ℕ) : F =ᵐ[energyBallLaw (S:ℝ)] logPotential μ := by
    let η := energyBallLaw (S:ℝ)
    have hFatou : (∫⁻ c, f c ∂η) ≤ liminf (fun n => ∫⁻ c, g n c ∂η) atTop := by
      have hrt : ∀ᵐ c ∂η, Tendsto (fun n => g n c) atTop (𝓝 (f c)) :=
        ae_mono (show η ≤ volume from Measure.restrict_le_self) ht
      have hrf : ∀ᵐ c ∂η, f c = liminf (fun n => g n c) atTop :=
        hrt.mono (fun c hc => hc.liminf_eq.symm)
      rw [lintegral_congr_ae hrf]
      exact lintegral_liminf_le hg
    have hτ (τ : ℝ) (hτ : 0 < τ) : (∫⁻ c, f c ∂η) ≤
        ENNReal.ofReal (2*Real.pi*τ^2)+ENNReal.ofReal (2*Real.pi*τ^2) := by
      let D := ENNReal.ofReal (2*Real.pi*τ^2)
      let e := fun n => ∫⁻ c, ENNReal.ofReal ‖clippedPotential (m n) τ c-clippedPotential μ τ c‖ ∂η
      have he : Tendsto e atTop (𝓝 0) := clippedPotential_L1_tendsto h R (S:ℝ) τ hτ hM hμ
      have hE : Tendsto (fun n => D + e n + D) atTop (𝓝 (D+D)) := by
        simpa only [add_zero] using (tendsto_const_nhds.add he).add
          (tendsto_const_nhds (x := D))
      have hLe : ∀ᶠ n in atTop, (∫⁻ c, g n c ∂η) ≤ D+e n+D :=
        .of_forall (fun n => logPotential_L1_le_clipped R (S:ℝ) τ hτ hM hμ n)
      have hb := liminf_le_liminf hLe
      rw [hE.liminf_eq] at hb
      exact hFatou.trans hb
    have hz : (∫⁻ c, f c ∂η) = 0 := by
      apply le_antisymm ?_ bot_le
      let u := fun n : ℕ => 1/((n:ℝ)+1)
      have hu : Tendsto u atTop (𝓝 (0:ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
      have hzero : Tendsto (fun n => ENNReal.ofReal (2*Real.pi*(u n)^2)+
        ENNReal.ofReal (2*Real.pi*(u n)^2)) atTop (𝓝 0) := by
        have hsu := (tendsto_const_nhds (x := 2*Real.pi)).mul (hu.pow 2)
        have he := (ENNReal.continuous_ofReal.tendsto _).comp hsu
        simpa only [Function.comp_apply, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero,
          ENNReal.ofReal_zero, add_zero] using he.add he
      exact ge_of_tendsto hzero (.of_forall (fun n => hτ (u n) (by dsimp [u]; positivity)))
    filter_upwards [(lintegral_eq_zero_iff hf).1 hz] with c hc
    change ENNReal.ofReal ‖F c-logPotential μ c‖ = 0 at hc
    rw [ENNReal.ofReal_eq_zero, norm_le_zero_iff, sub_eq_zero] at hc
    exact hc
  have hh : ∀ᵐ c ∂(volume : Measure ℂ), ∀ S : ℕ, c ∈ closedBall 0 (S:ℝ) →
      F c = logPotential μ c :=
    ae_all_iff.2 (fun S => (ae_restrict_iff' isClosed_closedBall.measurableSet).1 (hBall S))
  filter_upwards [hh] with c hc
  obtain ⟨S,hS⟩ := exists_nat_ge ‖c‖
  exact hc S (by simpa only [mem_closedBall, dist_zero_right] using hS)


end
end PC2675Fluctuation
end PC2675Part36

/- Verified construction module PC2675SpectralSupport. -/
section PC2675Part37
open Filter MeasureTheory Matrix Set Polynomial Metric
open scoped ENNReal
open PC2675Averaging

namespace PC002675
noncomputable section
private def frozenSpectral_neighbors (q : Site) : Finset Site :=
  {(q.1+1,q.2), (q.1-1,q.2), (q.1,q.2+1), (q.1,q.2-1)}

private theorem frozenSpectral_card_neighbors (q : Site) : (frozenSpectral_neighbors q).card ≤ 4 := by
  unfold frozenSpectral_neighbors
  refine (Finset.card_insert_le _ _).trans ?_
  apply Nat.succ_le_succ
  refine (Finset.card_insert_le _ _).trans ?_
  apply Nat.succ_le_succ
  refine (Finset.card_insert_le _ _).trans ?_
  apply Nat.succ_le_succ
  simp

private theorem frozenSpectral_hopping_zero_outside_neighbors {p q : Site} (hn : p ∉ frozenSpectral_neighbors q) :
    hopping p q = 0 := by
  by_cases hh : |p.1-q.1| = 1 ∧ p.2=q.2
  · exfalso
    refine hn ?_
    rcases le_or_gt 0 (p.1-q.1) with h|h
    · rw [abs_of_nonneg h] at hh
      have hq : p = (q.1+1,q.2) := Prod.ext (by omega) hh.2
      simp [frozenSpectral_neighbors, hq]
    · rw [abs_of_neg h] at hh
      have hq : p = (q.1-1,q.2) := Prod.ext (by omega) hh.2
      simp [frozenSpectral_neighbors, hq]
  by_cases hv : p.1=q.1 ∧ |p.2-q.2| = 1
  · exfalso
    refine hn ?_
    rcases le_or_gt 0 (p.2-q.2) with h|h
    · rw [abs_of_nonneg h] at hv
      have hq : p = (q.1,q.2+1) := Prod.ext hv.1 (by omega)
      simp [frozenSpectral_neighbors, hq]
    · rw [abs_of_neg h] at hv
      have hq : p = (q.1,q.2-1) := Prod.ext hv.1 (by omega)
      simp [frozenSpectral_neighbors, hq]
  simp [hopping, hh, hv]

private theorem frozenSpectral_norm_hopping_le_one (p q : Site) : ‖hopping p q‖ ≤ 1 := by
  unfold hopping
  split
  · simp
  · split <;> norm_num [norm_div]

private theorem frozenSpectral_hopping_column_bound (S : Finset Site) (q : Site) :
    (∑ j : S, ‖hopping j.val q‖) ≤ 4 := by
  classical
  let J : Finset (↥S) := Finset.univ.filter (fun i => i.val ∈ frozenSpectral_neighbors q)
  have hS : J.image Subtype.val ⊆ frozenSpectral_neighbors q := by
    intro p hp
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hp
    exact (Finset.mem_filter.mp hj).2
  have hcard : J.card ≤ 4 := by
    rw [← Finset.card_image_of_injective J Subtype.val_injective]
    exact (Finset.card_le_card hS).trans (frozenSpectral_card_neighbors q)
  have he : (∑ j : S, ‖hopping j.val q‖) = ∑ j ∈ J, ‖hopping j.val q‖ := by
    unfold J
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j.val ∈ frozenSpectral_neighbors q
    · simp [h]
    · simp [h, frozenSpectral_hopping_zero_outside_neighbors h]
  rw [he]
  calc
    (∑ j ∈ J, ‖hopping j.val q‖) ≤ ∑ _ ∈ J, (1 : ℝ) :=
      Finset.sum_le_sum (fun j _ => frozenSpectral_norm_hopping_le_one j.val q)
    _ = (J.card : ℝ) := by simp
    _ ≤ 4 := by exact_mod_cast hcard

private theorem frozenSpectral_ae_noise_box : ∀ᵐ ω ∂disorderLaw, ∀ p, ω p ∈ Icc (-1 : ℝ) 1 := by
  rw [ae_all_iff]
  intro p
  have hh : MeasurePreserving (fun ω => ω p) disorderLaw unitUniform :=
    measurePreserving_eval_infinitePi (fun _ : Site => unitUniform) p
  exact hh.quasiMeasurePreserving.ae uniformReal_ae_mem

private theorem frozenSpectral_pencil_col_bound (S : Finset Site) (E : ℂ) (δ : ℝ) (hδ : 0 < δ)
    (ω : Disorder) (hω : ∀ p, ω p ∈ Icc (-1 : ℝ) 1) (i : S) :
    (∑ j : S, ‖sitePencil S E δ ω j i‖) ≤ 5+δ+‖E‖ := by
  have hdiagonal : ‖((δ*ω i.val : ℝ) : ℂ)-E‖ ≤ δ+‖E‖ := by
    have hv : |ω i.val| ≤ 1 := abs_le.mpr (hω i.val)
    calc
      ‖((δ*ω i.val : ℝ) : ℂ)-E‖ ≤ ‖((δ*ω i.val : ℝ) : ℂ)‖+‖E‖ := norm_sub_le _ _
      _ ≤ δ+‖E‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hδ]
        exact add_le_add_left (by simpa using mul_le_mul_of_nonneg_left hv hδ.le) _
  have hpt (j : S) : ‖sitePencil S E δ ω j i‖ ≤
      ‖hopping j.val i.val‖ + if j=i then δ+‖E‖ else 0 := by
    by_cases h : j=i
    · subst j
      simpa only [sitePencil, Matrix.of_apply, ite_true] using
        (norm_add_le (hopping i.val i.val) _).trans (add_le_add_right hdiagonal ‖hopping i.val i.val‖)
    · simp [sitePencil,h]
  calc
    (∑ j : S, ‖sitePencil S E δ ω j i‖) ≤
      ∑ j : S, (‖hopping j.val i.val‖ + if j=i then δ+‖E‖ else 0) :=
        Finset.sum_le_sum (fun j _ => hpt j)
    _ = (∑ j : S, ‖hopping j.val i.val‖) + (δ+‖E‖) := by
      rw [Finset.sum_add_distrib]
      simp
    _ ≤ 5+δ+‖E‖ := by linarith only [frozenSpectral_hopping_column_bound S i.val]


theorem frozen_det_outside_bound (a b L : ℕ) (δ : ℝ) (hδ : 0 < δ) (ω : Disorder)
    (hw : ∀ p, ω p ∈ Icc (-1 : ℝ) 1) (E : ℂ) (hE : 5+δ < ‖E‖) :
    (finiteHamiltonian a b L δ ω-E • 1).det ≠ 0 := by
  let A := finiteHamiltonian a b L δ ω
  have hCol (i : VolumeSite a b L) : (∑ j : VolumeSite a b L, ‖A j i‖) ≤ 5+δ := by
    simpa only [sitePencil_eq_frozen, zero_smul, sub_zero, norm_zero, add_zero] using
      frozenSpectral_pencil_col_bound (domain a b L) 0 δ hδ ω hw i
  apply det_ne_zero_of_sum_col_lt_diag
  intro i
  have hNorm := norm_sub_norm_le E (A i i)
  rw [norm_sub_rev E (A i i)] at hNorm
  have hObs : ∀ j ∈ (Finset.univ.erase i), (A-E • 1) j i = A j i := by
    intro j hj
    have hji := (Finset.mem_erase.mp hj).1
    simp [Matrix.one_apply, hji]
  rw [Finset.sum_congr rfl (fun j hj => congrArg (fun x : ℂ => ‖x‖) (hObs j hj)),
    Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  change (∑ j : VolumeSite a b L, ‖A j i‖)-‖A i i‖ < ‖(A-E • 1) i i‖
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  linarith only [hCol i,hNorm,hE]

theorem spectralMeasure_no_mass_of_roots_avoided {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (A : Matrix ι ι ℂ) (S : Set ℂ) (hS : MeasurableSet S)
    (hR : ∀ z ∈ A.charpoly.roots, z ∉ S) :
    ((spectralMeasure A : ProbabilityMeasure ℂ) : Measure ℂ) S = 0 := by
  change ((Fintype.card ι : ℝ≥0∞)⁻¹ • (A.charpoly.roots.map Measure.dirac).sum : Measure ℂ) S = 0
  rw [Measure.smul_apply, smul_eq_mul]
  suffices hz : ((A.charpoly.roots.map Measure.dirac).sum : Measure ℂ) S = 0 by rw [hz,mul_zero]
  generalize hForm : A.charpoly.roots = s at hR ⊢
  clear hForm
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have hz : z ∉ S := hR z (by simp)
    simp only [Multiset.map_cons, Multiset.sum_cons, Measure.add_apply]
    rw [ih (fun z hz => hR z (Multiset.mem_cons_of_mem hz)), add_zero, Measure.dirac_apply' _ hS]
    simp [hz]

/-- Every frozen finite-volume spectrum lies in one fixed disk on a common a.s. field event. -/
theorem frozen_spectral_measures_bounded (a b : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᵐ ω ∂disorderLaw, ∀ L : ℕ, ∀ᵐ z ∂((spectralMeasure
      (finiteHamiltonian a b L δ ω) : ProbabilityMeasure ℂ) : Measure ℂ),
      ‖z‖ ≤ 5+δ := by
  filter_upwards [frozenSpectral_ae_noise_box] with ω hw
  intro L
  let A := finiteHamiltonian a b L δ ω
  have hR : ∀ z ∈ A.charpoly.roots, z ∉ (closedBall (0:ℂ) (5+δ))ᶜ := by
    intro z hz hOut
    have hE : 5+δ < ‖z‖ := by
      simpa only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] using hOut
    have hD := frozen_det_outside_bound a b L δ hδ ω hw z hE
    have hn := PC2675Fluctuation.norm_det_sub_smul_eq_eval A z
    rw [(isRoot_of_mem_roots hz).eq_zero, norm_zero, norm_eq_zero] at hn
    exact hD hn
  have hM := spectralMeasure_no_mass_of_roots_avoided A _ isClosed_closedBall.measurableSet.compl hR
  change ((spectralMeasure A : ProbabilityMeasure ℂ) : Measure ℂ) {z | ¬ ‖z‖ ≤ 5+δ} = 0
  have hEq : {z : ℂ | ¬ ‖z‖ ≤ 5+δ} = (closedBall (0:ℂ) (5+δ))ᶜ := by
    ext z
    simp only [mem_setOf_eq, mem_compl_iff, mem_closedBall, dist_zero_right]
  rw [hEq]
  exact hM


end
end PC002675
end PC2675Part37

/- Verified construction module PC2675FrozenWeak. -/
section PC2675Part38
open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace PC2675Fluctuation
noncomputable section

def ballProbabilities (R : ℝ) : Set (ProbabilityMeasure ℂ) :=
  {μ | μ (closedBall (0:ℂ) R)ᶜ = 0}

theorem ballProbabilities_compact (R : ℝ) : IsCompact (ballProbabilities R) := by
  have h := isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
    (K := fun _ : ℕ => closedBall (0:ℂ) R) (u := fun _ => 0)
    tendsto_const_nhds (fun _ => isCompact_closedBall _ _) (Or.inr (monotone_const))
  simpa only [ballProbabilities, nonpos_iff_eq_zero, forall_const] using h

theorem mem_ballProbabilities_iff (μ : ProbabilityMeasure ℂ) (R : ℝ) :
    μ ∈ ballProbabilities R ↔ ∀ᵐ z ∂(μ : Measure ℂ), ‖z‖ ≤ R := by
  change μ (closedBall (0:ℂ) R)ᶜ = 0 ↔ _
  rw [ProbabilityMeasure.null_iff_toMeasure_null, ae_iff]
  have hEq : (closedBall (0:ℂ) R)ᶜ = {z : ℂ | ¬ ‖z‖ ≤ R} := by
    ext z
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, mem_ofPred_eq]
  rw [hEq]

/-- The compact-support version of the logarithmic-potential method:
pointwise a.e. convergence of logarithmic potentials uniquely fixes weak convergence. -/
theorem weak_convergence_of_logPotential_ae_limit (m : ℕ → ProbabilityMeasure ℂ)
    (R : ℝ) (hM : ∀ n, ∀ᵐ z ∂(m n : Measure ℂ), ‖z‖ ≤ R)
    {F : ℂ → ℝ} (hF : Measurable F)
    (ha : ∀ᵐ c ∂(volume : Measure ℂ), Tendsto (fun n => logPotential (m n) c)
      atTop (𝓝 (F c))) :
    ∃ μ : ProbabilityMeasure ℂ, (∀ᵐ z ∂(μ : Measure ℂ), ‖z‖ ≤ R) ∧
      (F =ᵐ[volume] logPotential μ) ∧ Tendsto m atTop (𝓝 μ) := by
  have hS := ballProbabilities_compact R
  have hm (n : ℕ) := (mem_ballProbabilities_iff (m n) R).2 (hM n)
  obtain ⟨μ,hμ,φ,hφ,hL⟩ := hS.tendsto_subseq hm
  have hp := (mem_ballProbabilities_iff μ R).1 hμ
  have haSub (ψ : ℕ → ℕ) (hψ : StrictMono ψ) :
      ∀ᵐ c ∂(volume : Measure ℂ), Tendsto (fun n => logPotential (m (ψ n)) c)
        atTop (𝓝 (F c)) := ha.mono (fun c hc => hc.comp hψ.tendsto_atTop)
  have hμF := logPotential_identify_weak_limit hL R (fun n => hM (φ n)) hp hF (haSub φ hφ)
  refine ⟨μ,hp,hμF, hS.tendsto_nhds_of_unique_mapClusterPt (.of_forall hm) ?_⟩
  intro ν hν hCl
  obtain ⟨ψ,hψ,hLν⟩ := hCl.tendsto_subseq
  have hνp := (mem_ballProbabilities_iff ν R).1 hν
  have hνF := logPotential_identify_weak_limit hLν R (fun n => hM (ψ n)) hνp hF (haSub ψ hψ)
  exact ProbabilityMeasure.toMeasure_injective
    (measure_eq_of_logPotential_ae_eq ν μ R hνp hp (hνF.symm.trans hμF))


end
end PC2675Fluctuation

namespace PC002675
open PC2675Fluctuation
noncomputable section

theorem frozen_ae_exists_spectral_limit (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᵐ ω ∂disorderLaw, ∃ μ : ProbabilityMeasure ℂ, (∀ᵐ z ∂(μ : Measure ℂ), ‖z‖ ≤ 5+δ) ∧
    fixedDisorderPressure δ =ᵐ[volume] logPotential μ ∧
      Tendsto (fun L : ℕ => spectralMeasure (finiteHamiltonian a b L δ ω)) atTop (𝓝 μ) := by
  filter_upwards [frozen_spectral_measures_bounded a b δ hδ,
    frozen_spectral_logPotential_ae_ae_limit a b ha hb δ hδ] with ω hω hP
  exact weak_convergence_of_logPotential_ae_limit _ (5+δ) hω (fixedDisorderPressure_measurable δ hδ) hP

/-- First official limit, retaining exactly the same field, all positive a,b, and a
deterministic limit independent of rhombus shape. The limit δ↓0 is separate. -/
theorem frozen_exists_fixed_spectral_limit (δ : ℝ) (hδ : 0 < δ) :
    ∃ μ : ProbabilityMeasure ℂ,
      (∀ᵐ z ∂(μ : Measure ℂ), ‖z‖ ≤ 5+δ) ∧
      fixedDisorderPressure δ =ᵐ[volume] logPotential μ ∧
      ∀ a b : ℕ, 0 < a → 0 < b →
        ∀ᵐ ω ∂disorderLaw,
          Tendsto (fun L : ℕ => spectralMeasure (finiteHamiltonian a b L δ ω)) atTop (𝓝 μ) := by
  obtain ⟨ω,μ,hμ,hF,_⟩ := (frozen_ae_exists_spectral_limit 1 1 Nat.zero_lt_one Nat.zero_lt_one δ hδ).exists
  refine ⟨μ,hμ,hF,?_⟩
  intro a b ha hb
  filter_upwards [frozen_ae_exists_spectral_limit a b ha hb δ hδ] with ω hω
  obtain ⟨ν,hν,hνF,hνT⟩ := hω
  have hEq : ν=μ := ProbabilityMeasure.toMeasure_injective
    (measure_eq_of_logPotential_ae_eq ν μ (5+δ) hν hμ (hνF.symm.trans hF))
  simpa only [hEq] using hνT


end
end PC002675
end PC2675Part38

/- Verified construction module PC2675BlochLaw. -/
section PC2675Part39
open Filter MeasureTheory Set Complex
open scoped ENNReal Topology

namespace PC2675Zero
noncomputable section

def angularUnitBox : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
def angularLebesgue : Measure (ℝ × ℝ) := volume.restrict angularUnitBox

instance : IsProbabilityMeasure angularLebesgue where
  measure_univ := by
    rw [angularLebesgue, Measure.restrict_apply_univ, angularUnitBox, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]

theorem angular_support : angularLebesgue.support = angularUnitBox := by
  have hK : IsClosed angularUnitBox := isClosed_Icc.prod isClosed_Icc
  have hInt : interior angularUnitBox = Ioo 0 1 ×ˢ Ioo 0 1 := by
    simp only [angularUnitBox, interior_prod_eq, interior_Icc]
  have hDense : closure (interior angularUnitBox) = angularUnitBox := by
    rw [hInt, closure_prod_eq]
    change closure (Ioo (0:ℝ) 1) ×ˢ closure (Ioo (0:ℝ) 1) = Icc 0 1 ×ˢ Icc 0 1
    simp only [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]
  refine Subset.antisymm ?_ ?_
  · exact angularLebesgue.support_subset_of_isClosed hK (ae_restrict_mem hK.measurableSet)
  · rw [← hDense]
    apply Measure.isClosed_support.closure_subset_iff.mpr
    have h := Measure.interior_inter_support (μ := (volume : Measure (ℝ × ℝ))) (s := angularUnitBox)
    rwa [Measure.support_eq_univ, inter_univ] at h

def blochPush (p : ℝ × ℝ) : ℂ := (2:ℂ) * (Real.cos (Real.pi*p.1):ℝ) +
  Complex.I * (Real.cos (Real.pi*p.2):ℝ)

theorem continuous_blochPush : Continuous blochPush := by
  unfold blochPush
  fun_prop

def blochLaw : ProbabilityMeasure ℂ :=
  ⟨angularLebesgue.map blochPush, (Measure.isProbabilityMeasure_map_iff continuous_blochPush.measurable.aemeasurable).2 inferInstance⟩

def blochRectangle : Set ℂ := {z | |z.re| ≤ 2 ∧ |z.im| ≤ 1}

theorem blochPush_re (p : ℝ × ℝ) : (blochPush p).re = 2*Real.cos (Real.pi*p.1) := by
  simp [blochPush, Complex.mul_re, ← Complex.ofReal_cos, ← Complex.ofReal_mul]

theorem blochPush_im (p : ℝ × ℝ) : (blochPush p).im = Real.cos (Real.pi*p.2) := by
  simp [blochPush, Complex.mul_im, ← Complex.ofReal_cos, ← Complex.ofReal_mul]

theorem blochPush_image : blochPush '' angularUnitBox = blochRectangle := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨p,_,rfl⟩
    change |(blochPush p).re| ≤ 2 ∧ |(blochPush p).im| ≤ 1
    rw [blochPush_re,blochPush_im,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have h := Real.abs_cos_le_one (Real.pi*p.1)
    exact ⟨by linarith only [h], Real.abs_cos_le_one _⟩
  · intro z hz
    change |z.re| ≤ 2 ∧ |z.im| ≤ 1 at hz
    obtain ⟨hl,hu⟩ := abs_le.mp hz.1
    obtain ⟨hl',hu'⟩ := abs_le.mp hz.2
    let x := Real.arccos (z.re/2)
    let y := Real.arccos z.im
    have hx : x ∈ Icc (0:ℝ) Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    have hy : y ∈ Icc (0:ℝ) Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    have hs (w : ℝ) (hw : w ∈ Icc (0:ℝ) Real.pi) : w/Real.pi ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg hw.1 Real.pi_pos.le,
        (div_le_iff₀ Real.pi_pos).2 (by simpa only [one_mul] using hw.2)⟩
    refine ⟨(x/Real.pi,y/Real.pi),⟨hs x hx,hs y hy⟩,?_⟩
    apply Complex.ext
    · rw [blochPush_re]
      change 2*Real.cos (Real.pi*(x/Real.pi)) = z.re
      rw [show Real.pi*(x/Real.pi)=x by field_simp [Real.pi_ne_zero]]
      rw [show Real.cos x = z.re/2 from Real.cos_arccos (by linarith only [hl]) (by linarith only [hu])]
      ring
    · rw [blochPush_im]
      change Real.cos (Real.pi*(y/Real.pi)) = z.im
      rw [show Real.pi*(y/Real.pi)=y by field_simp [Real.pi_ne_zero]]
      exact Real.cos_arccos hl' hu'

/-- The limiting Bloch law has exactly the physical rectangle as support. This
identifies the geometry of the candidate, not yet the actual δ→0 limit. -/
theorem blochLaw_support : (blochLaw : Measure ℂ).support = blochRectangle := by
  rw [← blochPush_image]
  have hK : IsCompact angularUnitBox := isCompact_Icc.prod isCompact_Icc
  have hK' : IsClosed angularUnitBox := hK.isClosed
  have hC := (hK.image continuous_blochPush).isClosed
  have hm : (blochLaw : Measure ℂ) = angularLebesgue.map blochPush := rfl
  refine Subset.antisymm (Measure.support_subset_of_isClosed hC ?_) ?_
  · rw [hm]
    exact (ae_map_iff continuous_blochPush.measurable.aemeasurable hC.measurableSet).2
      ((ae_restrict_mem hK'.measurableSet : ∀ᵐ p ∂angularLebesgue, p ∈ angularUnitBox).mono
        (fun p hp => mem_image_of_mem _ hp))
  · rintro _ ⟨p,hp,rfl⟩
    rw [Measure.support_eq_forall_isOpen]
    intro U hU hOpen
    rw [hm, Measure.map_apply continuous_blochPush.measurable hOpen.measurableSet]
    have hps : p ∈ angularLebesgue.support := angular_support.symm ▸ hp
    exact (Measure.mem_support_iff_forall p).1 hps _ ((hOpen.preimage continuous_blochPush).mem_nhds hU)


end
end PC2675Zero
end PC2675Part39

/- Verified construction module PC2675GridRiemann. -/
section PC2675Part40
open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace PC2675Zero
noncomputable section

def unitOpenVolume : Measure ℝ := volume.restrict (Ico 0 1)

instance : IsProbabilityMeasure unitOpenVolume where
  measure_univ := by rw [unitOpenVolume, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]

def sineGridPoint (n : ℕ) (j : Fin (n+1)) : ℝ := ((j.val:ℝ)+1)/((n:ℝ)+2)

def sineGridQuantile (n : ℕ) (x : ℝ) : ℝ := ((⌊((n:ℝ)+1)*x⌋₊:ℕ)+1:ℝ)/((n:ℝ)+2)

theorem sineGridQuantile_measurable (n : ℕ) : Measurable (sineGridQuantile n) := by
  unfold sineGridQuantile
  fun_prop

def sineGridCell (n : ℕ) (j : Fin (n+1)) : Set ℝ :=
  Ico ((j.val:ℝ)/((n:ℝ)+1)) (((j.val:ℝ)+1)/((n:ℝ)+1))

theorem sineGridCell_subset (n : ℕ) (j : Fin (n+1)) :
    sineGridCell n j ⊆ Ico (0:ℝ) 1 := by
  rintro x ⟨hl,hu⟩
  have hp : 0 < (n:ℝ)+1 := by positivity
  have hJ : (j.val:ℝ)+1 ≤ (n:ℝ)+1 := by
    have hj : j.val≤n := by omega
    exact_mod_cast Nat.succ_le_succ hj
  exact ⟨(div_nonneg (Nat.cast_nonneg _) hp.le).trans hl,
    hu.trans_le ((div_le_iff₀ hp).2 (by simpa only [one_mul] using hJ))⟩

theorem sineGridCell_measure (n : ℕ) (j : Fin (n+1)) :
    unitOpenVolume (sineGridCell n j) = ENNReal.ofReal (1/((n:ℝ)+1)) := by
  have hm : MeasurableSet (sineGridCell n j) := measurableSet_Ico
  rw [unitOpenVolume, Measure.restrict_apply hm,
    inter_eq_left.mpr (sineGridCell_subset n j), sineGridCell, Real.volume_Ico]
  congr 1
  ring

theorem exists_mem_sineGridCell (n : ℕ) {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    ∃ j : Fin (n+1), x ∈ sineGridCell n j := by
  let m := (n:ℝ)+1
  have hm : 0 < m := by dsimp [m]; positivity
  have hNon : 0 ≤ m*x := mul_nonneg hm.le hx.1
  have hFloor : ⌊m*x⌋₊ < n+1 := (Nat.floor_lt hNon).2 (by
    simpa [m] using mul_lt_mul_of_pos_left hx.2 hm)
  let j : Fin (n+1) := ⟨⌊m*x⌋₊,hFloor⟩
  refine ⟨j,?_⟩
  change (j.val:ℝ)/m ≤ x ∧ x < ((j.val:ℝ)+1)/m
  exact ⟨(div_le_iff₀ hm).2 (by simpa only [mul_comm x m] using Nat.floor_le hNon),
    (lt_div_iff₀ hm).2 (by simpa only [mul_comm x m] using Nat.lt_floor_add_one (m*x))⟩

theorem floor_eq_of_mem_sineGridCell (n : ℕ) (j : Fin (n+1)) {x : ℝ}
    (hx : x ∈ sineGridCell n j) :
    ⌊((n:ℝ)+1)*x⌋₊ = j.val := by
  let m := (n:ℝ)+1
  have hm : 0 < m := by dsimp [m]; positivity
  have hx' := sineGridCell_subset n j hx
  apply (Nat.floor_eq_iff (mul_nonneg hm.le hx'.1)).2
  change (j.val:ℝ) ≤ m*x ∧ m*x < (j.val:ℝ)+1
  exact ⟨by have h := (div_le_iff₀ hm).1 hx.1; simpa only [mul_comm x m] using h,
    by have h := (lt_div_iff₀ hm).1 hx.2; simpa only [mul_comm x m] using h⟩

theorem sineGridQuantile_eq_of_mem (n : ℕ) (j : Fin (n+1)) {x : ℝ}
    (hx : x ∈ sineGridCell n j) : sineGridQuantile n x = sineGridPoint n j := by
  simp only [sineGridQuantile,sineGridPoint,floor_eq_of_mem_sineGridCell n j hx]

theorem sineGridCell_unique (n : ℕ) {i j : Fin (n+1)} {x : ℝ}
    (hi : x ∈ sineGridCell n i) (hj : x ∈ sineGridCell n j) : i=j :=
  Fin.ext ((floor_eq_of_mem_sineGridCell n i hi).symm.trans (floor_eq_of_mem_sineGridCell n j hj))

theorem integral_quantile_eq_grid_sum (n : ℕ) (f : ℝ → ℝ) :
    (∫ x, f (sineGridQuantile n x) ∂unitOpenVolume) =
      (∑ j : Fin (n+1), f (sineGridPoint n j))/((n:ℝ)+1) := by
  let h := fun j : Fin (n+1) => (sineGridCell n j).indicator (fun _ => f (sineGridPoint n j))
  have hInt (j : Fin (n+1)) : Integrable (h j) unitOpenVolume :=
    (integrable_const _).indicator measurableSet_Ico
  have he : (fun x => f (sineGridQuantile n x)) =ᵐ[unitOpenVolume]
      (fun x => ∑ j, h j x) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ico 0 1) measurableSet_Ico]
      with x hx
    obtain ⟨j,hj⟩ := exists_mem_sineGridCell n hx
    rw [sineGridQuantile_eq_of_mem n j hj, Finset.sum_eq_single j]
    · simp only [h, indicator_of_mem hj]
    · intro k _ hk
      apply indicator_of_notMem
      exact fun hh => hk (sineGridCell_unique n hh hj)
    · simp
  rw [integral_congr_ae he, integral_finsetSum Finset.univ (fun j _ => hInt j)]
  have hj (j : Fin (n+1)) : (∫ x, h j x ∂unitOpenVolume) =
      f (sineGridPoint n j)/((n:ℝ)+1) := by
    have hm : MeasurableSet (sineGridCell n j) := measurableSet_Ico
    simp only [h, integral_indicator hm, integral_const, measureReal_restrict_apply MeasurableSet.univ,
      univ_inter, measureReal_def, sineGridCell_measure, ENNReal.toReal_ofReal (by positivity : 0 ≤ 1/((n:ℝ)+1)),
      smul_eq_mul]
    ring
  simp_rw [hj, Finset.sum_div]

theorem sineGridQuantile_tendsto {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    Tendsto (fun n => sineGridQuantile n x) atTop (𝓝 x) := by
  let e := fun n : ℕ => 1/((n:ℝ)+2)
  have he : Tendsto e atTop (𝓝 0) := (tendsto_one_div_add_atTop_nhds_zero_nat.comp
    (StrictMono.tendsto_atTop (by intro a b h; exact Nat.succ_lt_succ h : StrictMono Nat.succ))).congr
    (fun n => by simp [e,Nat.cast_succ,add_assoc] <;> ring)
  have hSmall (n : ℕ) : ‖sineGridQuantile n x-x‖ ≤ e n := by
    let m := (n:ℝ)+1
    have hm : 0 < m := by dsimp [m]; positivity
    have hmx : 0 ≤ m*x := mul_nonneg hm.le hx.1
    have hl := Nat.lt_floor_add_one (m*x)
    have hu := Nat.floor_le hmx
    change ‖((⌊m*x⌋₊:ℝ)+1)/((n:ℝ)+2)-x‖ ≤ 1/((n:ℝ)+2)
    rw [Real.norm_eq_abs]
    have hd : (0:ℝ)<(n:ℝ)+2 := by positivity
    have heq : (n:ℝ)+2=m+1 := by dsimp [m]; ring
    rw [heq]
    refine abs_le.mpr ⟨?_,?_⟩
    · apply le_sub_iff_add_le.2
      have hp : 0 < m+1 := by positivity
      calc
        -(1/(m+1))+x = (-1+x*(m+1))/(m+1) := by field_simp [hp.ne']
        _ ≤ _ := (div_le_div_iff_of_pos_right hp).2 (by nlinarith only [hl,hx.2])
    · apply sub_le_iff_le_add.2
      have hp : 0 < m+1 := by positivity
      calc
        _ ≤ (1+x*(m+1))/(m+1) := (div_le_div_iff_of_pos_right hp).2
          (by nlinarith only [hu,hx.1])
        _ = 1/(m+1)+x := by field_simp [hp.ne']
  apply Metric.tendsto_nhds.2
  intro ε hε
  have heps := (tendsto_order.mp he).2 ε hε
  filter_upwards [heps] with n hn
  rw [dist_eq_norm]
  exact (hSmall n).trans_lt hn

def unitOpenProbability : ProbabilityMeasure ℝ := ⟨unitOpenVolume,inferInstance⟩

def oneDimensionalSineGrid (n : ℕ) : ProbabilityMeasure ℝ :=
  unitOpenProbability.map (sineGridQuantile n)

theorem oneDimensionalSineGrid_tendsto :
    Tendsto oneDimensionalSineGrid atTop (𝓝 unitOpenProbability) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2
  intro f
  have hMeas (n) : Measurable (fun x => f (sineGridQuantile n x)) :=
    f.continuous.measurable.comp (sineGridQuantile_measurable n)
  have hd : Tendsto (fun n => ∫ x, f (sineGridQuantile n x) ∂unitOpenVolume)
      atTop (𝓝 (∫ x, f x ∂unitOpenVolume)) := by
    exact tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      (fun n => (hMeas n).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (fun x => f.norm_coe_le_norm _))
      ((ae_restrict_mem measurableSet_Ico :
        ∀ᵐ x ∂unitOpenVolume, x ∈ Ico (0:ℝ) 1).mono
        (fun x hx => f.continuous.continuousAt.tendsto.comp (sineGridQuantile_tendsto hx)))
  apply hd.congr
  intro n
  unfold oneDimensionalSineGrid
  change (∫ x, f (sineGridQuantile n x) ∂unitOpenVolume) =
    ∫ x, f x ∂unitOpenVolume.map (sineGridQuantile n)
  exact (integral_map (sineGridQuantile_measurable n).aemeasurable
    f.continuous.measurable.aestronglyMeasurable).symm


end
end PC2675Zero
end PC2675Part40

/- Verified construction module PC2675SineOneD. -/
section PC2675Part41
open Matrix Set

namespace PC2675Zero
noncomputable section

def sineAngle {n : ℕ} (j : Fin n) : ℝ := Real.pi*((j:ℕ)+1)/(n+1)
def sineAmplitude {n : ℕ} (j : Fin n) (k : ℕ) : ℝ := Real.sin (sineAngle j * k)
def sineEigenvalue {n : ℕ} (j : Fin n) : ℝ := 2*Real.cos (sineAngle j)

def pathHop (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j =>
  (if i.val+1=j.val then 1 else 0) + (if j.val+1=i.val then 1 else 0))

theorem sineAngle_mem {n : ℕ} (j : Fin n) : sineAngle j ∈ Ioo 0 Real.pi := by
  have hJ : ((j:ℕ):ℝ)+1 < (n:ℝ)+1 := by exact_mod_cast Nat.succ_lt_succ j.isLt
  have hN : 0 < (n:ℝ)+1 := by positivity
  refine ⟨by unfold sineAngle; positivity, ?_⟩
  unfold sineAngle
  exact (div_lt_iff₀ hN).2 (mul_lt_mul_of_pos_left hJ Real.pi_pos)

theorem sineEigenvalue_injective (n : ℕ) : Function.Injective (sineEigenvalue (n := n)) := by
  intro i j hij
  have hI := sineAngle_mem i
  have hJ := sineAngle_mem j
  have h := Real.strictAntiOn_cos.injOn (Ioo_subset_Icc_self hI) (Ioo_subset_Icc_self hJ)
    (by dsimp only [sineEigenvalue] at hij; linarith only [hij])
  have hh : ((i:ℕ):ℝ) = ((j:ℕ):ℝ) := by
    unfold sineAngle at h
    have hp : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hn : (n:ℝ)+1 ≠ 0 := by positivity
    field_simp [hn,hp] at h
    nlinarith only [h, Real.pi_pos]
  exact Fin.ext (by exact_mod_cast hh)

@[simp] theorem sineAmplitude_zero {n : ℕ} (j : Fin n) : sineAmplitude j 0 = 0 := by
  simp [sineAmplitude]

@[simp] theorem sineAmplitude_right {n : ℕ} (j : Fin n) : sineAmplitude j (n+1) = 0 := by
  have hN : (n:ℝ)+1 ≠ 0 := by positivity
  have hAngle : sineAngle j * ((n+1:ℕ):ℝ) = ((j.val+1:ℕ):ℝ)*Real.pi := by
    simp only [sineAngle,Nat.cast_add,Nat.cast_one]
    field_simp [hN]
  rw [sineAmplitude,hAngle,Real.sin_nat_mul_pi]

theorem sineAmplitude_rec {n : ℕ} (j : Fin n) (k : ℕ) :
    sineAmplitude j (k+2)+sineAmplitude j k = sineEigenvalue j*sineAmplitude j (k+1) := by
  unfold sineAmplitude sineEigenvalue
  have h1 : sineAngle j*((k+2:ℕ):ℝ) = sineAngle j*((k+1:ℕ):ℝ)+sineAngle j := by push_cast; ring
  have h2 : sineAngle j*(k:ℝ) = sineAngle j*((k+1:ℕ):ℝ)-sineAngle j := by push_cast; ring
  rw [h1,h2,Real.sin_add,Real.sin_sub]
  ring

theorem path_right_sum {n : ℕ} (i j : Fin n) :
    (∑ q : Fin n, (if i.val+1=q.val then (1:ℝ) else 0)*sineAmplitude j (q.val+1)) =
      sineAmplitude j (i.val+2) := by
  by_cases hi : i.val+1<n
  · let q : Fin n := ⟨i.val+1,hi⟩
    rw [Finset.sum_eq_single q]
    · simp [q]
    · intro r _ hr
      have hne : i.val+1 ≠ r.val := (fun h => hr (Fin.ext h.symm))
      simp [hne]
    · simp
  · have he : i.val+1=n := by omega
    have ht : ∀ q : Fin n, i.val+1 ≠ q.val := fun q h => hi (h ▸ q.isLt)
    simp only [ht, ite_false, zero_mul, Finset.sum_const_zero]
    rw [show i.val+2=n+1 by omega,sineAmplitude_right]

theorem path_left_sum {n : ℕ} (i j : Fin n) :
    (∑ q : Fin n, (if q.val+1=i.val then (1:ℝ) else 0)*sineAmplitude j (q.val+1)) =
      sineAmplitude j i.val := by
  by_cases hi : 0 < i.val
  · let q : Fin n := ⟨i.val-1,by omega⟩
    have hq : q.val+1=i.val := by dsimp [q]; omega
    rw [Finset.sum_eq_single q]
    · simp [hq]
    · intro r _ hr
      have hne : r.val+1 ≠ i.val := fun h => hr (Fin.ext (by omega))
      simp [hne]
    · simp
  · have he : i.val=0 := by omega
    simp [he]

theorem sine_path_eigenvector {n : ℕ} (j : Fin n) :
    pathHop n *ᵥ (fun i => sineAmplitude j (i.val+1)) =
      fun i => sineEigenvalue j*sineAmplitude j (i.val+1) := by
  funext i
  simp only [mulVec, dotProduct, pathHop, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
  rw [path_right_sum i j,path_left_sum i j,sineAmplitude_rec]

theorem sine_path_vector_nonzero {n : ℕ} (j : Fin n) :
    (fun i : Fin n => sineAmplitude j (i.val+1)) ≠ 0 := by
  intro he
  let i : Fin n := ⟨0, Nat.zero_lt_of_lt j.isLt⟩
  have h := congrFun he i
  have hp := Real.sin_pos_of_pos_of_lt_pi (sineAngle_mem j).1 (sineAngle_mem j).2
  exact hp.ne' (by simpa [i,sineAmplitude] using h)


end
end PC2675Zero
end PC2675Part41

/- Verified construction module PC2675DetNorm. -/
section PC2675Part42
open Matrix Polynomial
open scoped Matrix.Norms.L2Operator

namespace PC2675Fluctuation
noncomputable section

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem complex_roots_card (A : Matrix ι ι ℂ) : A.charpoly.roots.card = Fintype.card ι := by
  rw [← (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim]

theorem norm_charpoly_root_le (A : Matrix ι ι ℂ) {z : ℂ} (hz : z ∈ A.charpoly.roots) :
    ‖z‖ ≤ ‖A‖ :=
  spectrum.norm_le_norm_of_mem (Matrix.mem_spectrum_of_isRoot_charpoly (isRoot_of_mem_roots hz))

theorem norm_det_le_opNorm_pow (A : Matrix ι ι ℂ) {C : ℝ} (hC : ‖A‖ ≤ C) :
    ‖A.det‖ ≤ C^(Fintype.card ι) := by
  rw [Matrix.det_eq_prod_roots_charpoly, norm_multiset_prod_eq, ← complex_roots_card A]
  have h := Multiset.prod_map_le_prod_map₀ (s := A.charpoly.roots) (fun z => ‖z‖) (fun _ => C)
    (fun z _ => norm_nonneg z) (fun _ hz => (norm_charpoly_root_le A hz).trans hC)
  simpa only [Multiset.map_const', Multiset.prod_replicate] using h

theorem norm_det_one_add_lower (B : Matrix ι ι ℂ) {ε : ℝ} (hε : ε < 1) (hB : ‖B‖ ≤ ε) :
    (1-ε)^(Fintype.card ι) ≤ ‖(1 + B).det‖ := by
  have hRel : B-(-1:ℂ) • 1 = 1+B := by simp [sub_neg_eq_add,add_comm]
  have hN := norm_det_sub_smul_eq_eval B (-1)
  rw [hRel] at hN
  rw [hN, (IsAlgClosed.splits B.charpoly).eval_eq_prod_roots_of_monic B.charpoly_monic,
    norm_multiset_prod_eq, Multiset.map_map, ← complex_roots_card B]
  have hM := Multiset.prod_map_le_prod_map₀ (s := B.charpoly.roots)
    (fun _ => 1-ε) (fun z => ‖(-1:ℂ)-z‖) (fun _ _ => sub_nonneg.mpr hε.le)
    (fun z hz => by
      have ht := norm_sub_norm_le (-1:ℂ) z
      simp only [norm_neg, norm_one] at ht
      linarith only [ht,(norm_charpoly_root_le B hz).trans hB])
  simpa only [Multiset.map_const', Multiset.prod_replicate, Function.comp_apply] using hM

theorem log_det_near_identity_abs (B : Matrix ι ι ℂ) {ε : ℝ} (hε : ε < 1) (hB : ‖B‖ ≤ ε) :
    (1+B).det ≠ 0 ∧ |Real.log ‖(1+B).det‖| ≤ -(Fintype.card ι : ℝ)*Real.log (1-ε) := by
  have h0 : 0 ≤ ε := (norm_nonneg B).trans hB
  have hp : 0 < 1-ε := sub_pos.mpr hε
  have hlo := norm_det_one_add_lower B hε hB
  have hn : 0 < ‖(1+B).det‖ := (pow_pos hp _).trans_le hlo
  have hup := norm_det_le_opNorm_pow (1+B) ((norm_add_le _ _).trans
    (by simpa only [norm_one] using add_le_add le_rfl hB : ‖(1 : Matrix ι ι ℂ)‖+‖B‖ ≤ 1+ε))
  have hL := Real.log_le_log (pow_pos hp _) hlo
  have hU := Real.log_le_log hn hup
  have hd : 0 < 1+ε := by positivity
  have hRatio : Real.log (1+ε) + Real.log (1-ε) ≤ 0 := by
    rw [← Real.log_mul hd.ne' hp.ne', ← Real.log_one]
    exact Real.log_le_log (mul_pos hd hp) (by nlinarith only [sq_nonneg ε])
  rw [Real.log_pow] at hL hU
  refine ⟨norm_pos_iff.mp hn, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith only [hL]
  · have hh := mul_le_mul_of_nonneg_left hRatio (show 0 ≤ (Fintype.card ι:ℝ) by positivity)
    nlinarith only [hU,hh]

/-- Diagonal factorization provides an upper bound with uniform error at fixed
cutoff. Unlike a singular-value or normality argument on the dirty matrix, the
bound only uses its explicit clean diagonal and the norm of its perturbation. -/
theorem clipped_diagonal_logdet_upper (u : ι → ℂ) (B : Matrix ι ι ℂ) (τ δ : ℝ)
    (hτ : 0 < τ) (hB : ‖B‖ ≤ δ) (hdet : (diagonal u+B).det ≠ 0) :
    Real.log ‖(diagonal u+B).det‖ ≤ (∑ i, Real.log (max τ ‖u i‖)) +
      (Fintype.card ι : ℝ)*Real.log (1+δ/τ) := by
  let s := fun i : ι => max τ ‖u i‖
  let S : Matrix ι ι ℂ := diagonal (fun i => (s i:ℂ))
  let T : Matrix ι ι ℂ := diagonal (fun i => ((s i)⁻¹:ℝ))
  let A := diagonal u+B
  have hs (i : ι) : 0 < s i := hτ.trans_le (le_max_left _ _)
  have hTS : T*S = 1 := by
    rw [show T*S = diagonal (fun i => ((((s i)⁻¹*s i:ℝ)):ℂ)) by
      simp only [T,S,diagonal_mul_diagonal,Complex.ofReal_mul]]
    ext i j
    by_cases h : i=j
    · subst j
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Complex.ofReal_mul, Complex.ofReal_inv]
      exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hs i).ne')
    · simp [h]
  have hT : ‖T‖ ≤ τ⁻¹ := by
    dsimp only [T]
    rw [l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hτ.le)).2
    intro i
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hs i).le)]
    exact inv_le_inv₀ (hs i) hτ |>.2 (le_max_left _ _)
  have hD : ‖diagonal u*T‖ ≤ 1 := by
    dsimp only [T]
    rw [diagonal_mul_diagonal,l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).2
    intro i
    rw [norm_mul,Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hs i).le)]
    exact (mul_inv_le_iff₀ (hs i)).2 (by simp [s])
  have hC : ‖A*T‖ ≤ 1+δ/τ := by
    dsimp only [A]
    rw [add_mul,div_eq_mul_inv]
    exact (norm_add_le _ _).trans (add_le_add hD
      ((norm_mul_le _ _).trans (mul_le_mul hB hT (norm_nonneg _) ((norm_nonneg _).trans hB))))
  have he : A*T*S=A := by rw [mul_assoc,hTS,mul_one]
  have hDetEq : (A*T).det*S.det=A.det := by rw [← Matrix.det_mul, he]
  have hA' : 0 < ‖A.det‖ := norm_pos_iff.mpr hdet
  have hFirst : (A*T).det ≠ 0 := by
    intro hzero
    rw [hzero,zero_mul] at hDetEq
    exact hdet hDetEq.symm
  have hSecond : S.det ≠ 0 := by
    intro hzero
    rw [hzero,mul_zero] at hDetEq
    exact hdet hDetEq.symm
  have hlogS : Real.log ‖S.det‖ = ∑ i, Real.log (s i) := by
    dsimp only [S]
    rw [det_diagonal,norm_prod]
    simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hs _)]
    exact Real.log_prod (fun i _ => (hs i).ne')
  have hlogC := Real.log_le_log (norm_pos_iff.mpr hFirst) (norm_det_le_opNorm_pow _ hC)
  rw [Real.log_pow] at hlogC
  change Real.log ‖A.det‖ ≤ _
  rw [← hDetEq, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hFirst) (norm_ne_zero_iff.mpr hSecond),hlogS]
  exact (add_le_add hlogC le_rfl).trans_eq (by rw [add_comm])

end
end
end PC2675Fluctuation
end PC2675Part42

/- Verified construction module PC2675SineUnitary. -/
section PC2675Part43
open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

namespace PC2675Zero
noncomputable section

def sineVector {n : ℕ} (j : Fin n) (i : Fin n) : ℝ := sineAmplitude j (i.val+1)

theorem sineV_eigen {n : ℕ} (j : Fin n) :
    pathHop n *ᵥ sineVector j = sineEigenvalue j • sineVector j :=
  sine_path_eigenvector j

theorem pathHop_symmetric (n : ℕ) : (pathHop n).IsSymm := by
  ext i j
  simp only [pathHop,transpose_apply,Matrix.of_apply]
  rw [add_comm]

theorem sineV_orthog {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    sineVector i ⬝ᵥ sineVector j = 0 := by
  have h := (pathHop_symmetric n).dotProduct_mulVec_comm (x := sineVector i) (y := sineVector j)
  rw [sineV_eigen j,sineV_eigen i,dotProduct_smul,dotProduct_smul,
    dotProduct_comm (sineVector j) (sineVector i)] at h
  have hne : sineEigenvalue i ≠ sineEigenvalue j := fun he => hij (sineEigenvalue_injective n he)
  by_contra hNon
  exact hne (mul_right_cancel₀ hNon h.symm)

def sineLength {n : ℕ} (j : Fin n) : ℝ := Real.sqrt (sineVector j ⬝ᵥ sineVector j)

theorem sineV_dot_self_nonneg {n : ℕ} (j : Fin n) :
    0 ≤ sineVector j ⬝ᵥ sineVector j :=
  Finset.sum_nonneg (fun i _ => mul_self_nonneg (sineVector j i))

theorem sineLength_pos {n : ℕ} (j : Fin n) : 0 < sineLength j :=
  Real.sqrt_pos.2 (lt_of_le_of_ne (sineV_dot_self_nonneg j)
    (fun h => sine_path_vector_nonzero j (dotProduct_self_eq_zero.mp h.symm)))

theorem sineLength_mul_self {n : ℕ} (j : Fin n) :
    sineLength j*sineLength j = sineVector j ⬝ᵥ sineVector j :=
  Real.mul_self_sqrt (sineV_dot_self_nonneg j)

def sineOrtho (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i j => sineVector j i / sineLength j)

theorem sineOrtho_transpose_mul (n : ℕ) : (sineOrtho n)ᵀ * sineOrtho n = 1 := by
  ext i j
  have h (k : Fin n) :
      (sineVector i k/sineLength i)*(sineVector j k/sineLength j) =
      sineVector i k*sineVector j k/(sineLength i*sineLength j) :=
    div_mul_div_comm _ _ _ _
  simp only [Matrix.mul_apply,transpose_apply,sineOrtho,Matrix.of_apply,h,← Finset.sum_div]
  change (sineVector i ⬝ᵥ sineVector j)/(sineLength i*sineLength j) = (1 : Matrix (Fin n) (Fin n) ℝ) i j
  by_cases hij : i=j
  · subst j
    rw [sineLength_mul_self]
    exact (div_self (ne_of_gt (lt_of_le_of_ne (sineV_dot_self_nonneg i)
      (fun h => sine_path_vector_nonzero i (dotProduct_self_eq_zero.mp h.symm))))).trans
      (Matrix.one_apply_eq _).symm
  · rw [sineV_orthog hij, zero_div, Matrix.one_apply_ne hij]

theorem pathHop_mul_sineOrtho (n : ℕ) :
    pathHop n * sineOrtho n = sineOrtho n * diagonal (fun j => sineEigenvalue j) := by
  ext i j
  rw [Matrix.mul_diagonal]
  simp only [Matrix.mul_apply, sineOrtho, Matrix.of_apply, ← mul_div_assoc, ← Finset.sum_div]
  have h := congrFun (sineV_eigen j) i
  change (pathHop n *ᵥ sineVector j) i = sineEigenvalue j * sineVector j i at h
  change (pathHop n *ᵥ sineVector j) i / sineLength j =
    sineVector j i / sineLength j * sineEigenvalue j
  rw [h]
  ring

def sineUnitary (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := (sineOrtho n).map Complex.ofRealHom

def pathComplex (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := (pathHop n).map Complex.ofRealHom

theorem sineUnitary_star_mul (n : ℕ) : (sineUnitary n)ᴴ * sineUnitary n = 1 := by
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M.map Complex.ofRealHom)
    (sineOrtho_transpose_mul n)
  have hStar : (sineUnitary n)ᴴ = ((sineOrtho n)ᵀ).map Complex.ofRealHom := by
    ext i j
    simp [sineUnitary,Matrix.conjTranspose_apply]
  rw [hStar,sineUnitary]
  simpa only [Matrix.map_mul, Matrix.map_one _ (map_zero Complex.ofRealHom) (map_one Complex.ofRealHom)] using h

theorem sineUnitary_mem_unitary (n : ℕ) : sineUnitary n ∈ unitary (Matrix (Fin n) (Fin n) ℂ) :=
  Unitary.mem_iff.mpr ⟨sineUnitary_star_mul n, mul_eq_one_comm.mp (sineUnitary_star_mul n)⟩

theorem pathComplex_mul_sineUnitary (n : ℕ) :
    pathComplex n * sineUnitary n = sineUnitary n * diagonal (fun j : Fin n => (sineEigenvalue j:ℂ)) := by
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M.map Complex.ofRealHom)
    (pathHop_mul_sineOrtho n)
  have hD : (diagonal (fun j : Fin n => sineEigenvalue j)).map Complex.ofRealHom =
      diagonal (fun j : Fin n => (sineEigenvalue j:ℂ)) := by
    ext i j
    by_cases h : i=j <;> simp [h,Complex.ofRealHom]
  simpa only [pathComplex,sineUnitary,Matrix.map_mul,hD] using h


end
end PC2675Zero
end PC2675Part43

/- Verified construction module PC2675AxisSine. -/
section PC2675Part44
open Matrix Set
open scoped Kronecker Matrix.Norms.L2Operator
open PC002675

namespace PC2675Zero
noncomputable section

abbrev Grid (n : ℕ) := Fin n × Fin n

def axisIndex (n : ℕ) : Grid n ≃ ↥(axisSquare n) where
  toFun p := ⟨((p.1.val:ℤ),(p.2.val:ℤ)), mem_axisSquare.mpr
    ⟨⟨by positivity, by change (p.1.val:ℤ) < (n:ℤ); exact_mod_cast p.1.isLt⟩,
      ⟨by positivity, by change (p.2.val:ℤ) < (n:ℤ); exact_mod_cast p.2.isLt⟩⟩⟩
  invFun q := (
    ⟨q.val.1.toNat, by have h := (mem_axisSquare.mp q.property).1; omega⟩,
    ⟨q.val.2.toNat, by have h := (mem_axisSquare.mp q.property).2; omega⟩)
  left_inv p := by ext <;> simp
  right_inv q := by
    apply Subtype.ext
    exact Prod.ext (Int.toNat_of_nonneg (mem_axisSquare.mp q.property).1.1)
      (Int.toNat_of_nonneg (mem_axisSquare.mp q.property).2.1)

def gridClean (n : ℕ) : Matrix (Grid n) (Grid n) ℂ :=
  pathComplex n ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) +
    (Complex.I/2) • ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ pathComplex n)

def gridUnitary (n : ℕ) : Matrix (Grid n) (Grid n) ℂ :=
  sineUnitary n ⊗ₖ sineUnitary n

def gridMode {n : ℕ} (p : Grid n) : ℂ :=
  (sineEigenvalue p.1 : ℂ) + (Complex.I/2)*(sineEigenvalue p.2 : ℂ)

theorem gridMode_as_blochPush {n : ℕ} (p : Grid n) :
    gridMode p = blochPush (((p.1.val:ℝ)+1)/((n:ℝ)+1),((p.2.val:ℝ)+1)/((n:ℝ)+1)) := by
  have ha (j : Fin n) : sineAngle j = Real.pi*(((j.val:ℝ)+1)/((n:ℝ)+1)) := by
    unfold sineAngle
    ring
  simp only [gridMode,sineEigenvalue,ha,blochPush,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

theorem gridUnitary_mem (n : ℕ) : gridUnitary n ∈ unitary (Matrix (Grid n) (Grid n) ℂ) := by
  have hStar : (gridUnitary n)ᴴ*gridUnitary n=1 := by
    simp only [gridUnitary, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      sineUnitary_star_mul, Matrix.one_kronecker_one]
  exact Unitary.mem_iff.mpr ⟨hStar,mul_eq_one_comm.mp hStar⟩

theorem gridClean_mul_gridUnitary (n : ℕ) :
    gridClean n * gridUnitary n = gridUnitary n * diagonal (gridMode (n := n)) := by
  let U := sineUnitary n
  let A := pathComplex n
  let I₀ : Matrix (Fin n) (Fin n) ℂ := 1
  let D := diagonal (fun j : Fin n => (sineEigenvalue j:ℂ))
  have hA : A*U = U*D := pathComplex_mul_sineUnitary n
  have hI₁ : I₀*U=U := one_mul U
  have hI₂ : U*I₀=U := mul_one U
  have hx : (A ⊗ₖ I₀)*(U ⊗ₖ U) = (U ⊗ₖ U)*(D ⊗ₖ I₀) := by
    rw [← Matrix.mul_kronecker_mul, hA, hI₁, ← Matrix.mul_kronecker_mul,hI₂]
  have hy : (I₀ ⊗ₖ A)*(U ⊗ₖ U) = (U ⊗ₖ U)*(I₀ ⊗ₖ D) := by
    rw [← Matrix.mul_kronecker_mul, hA, hI₁, ← Matrix.mul_kronecker_mul,hI₂]
  have hd : D ⊗ₖ I₀ + (Complex.I/2) • (I₀ ⊗ₖ D) = diagonal (gridMode (n:=n)) := by
    let J : Matrix (Fin n) (Fin n) ℂ := diagonal (fun _ => 1)
    have hJ : I₀ = J := Matrix.diagonal_one.symm
    rw [hJ]
    dsimp only [D,J]
    rw [Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_kronecker_diagonal]
    ext p q
    by_cases h : p=q <;> simp [h,gridMode]
  change (A ⊗ₖ I₀ + (Complex.I/2) • (I₀ ⊗ₖ A))*(U ⊗ₖ U) = _
  rw [add_mul, smul_mul_assoc,hx,hy, ← mul_smul_comm, ← mul_add,hd]
  rfl

private theorem fin_adj_int {n : ℕ} (i j : Fin n) :
    |(i.val:ℤ)-(j.val:ℤ)|=1 ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  by_cases h : 0 ≤ (i.val:ℤ)-(j.val:ℤ)
  · rw [abs_of_nonneg h]
    omega
  · rw [abs_of_neg (lt_of_not_ge h)]
    omega

theorem pathComplex_apply {n : ℕ} (i j : Fin n) :
    pathComplex n i j = if |(i.val:ℤ)-(j.val:ℤ)|=1 then 1 else 0 := by
  simp only [fin_adj_int]
  by_cases h₁ : i.val+1=j.val
  · have h₂ : j.val+1 ≠ i.val := by omega
    simp [pathComplex,pathHop,h₁,h₂]
  · by_cases h₂ : j.val+1=i.val <;> simp [pathComplex,pathHop,h₁,h₂]

theorem gridClean_apply (n : ℕ) (p q : Grid n) :
    gridClean n p q = hopping (axisIndex n p).val (axisIndex n q).val := by
  have hX : ((p.1.val:ℤ) = (q.1.val:ℤ)) ↔ p.1=q.1 := by
    constructor
    · intro h
      exact Fin.ext (by exact_mod_cast h)
    · intro h
      rw [h]
  have hY : ((p.2.val:ℤ) = (q.2.val:ℤ)) ↔ p.2=q.2 := by
    constructor
    · intro h
      exact Fin.ext (by exact_mod_cast h)
    · intro h
      rw [h]
  simp only [gridClean,Matrix.add_apply,Matrix.smul_apply,kronecker_apply,pathComplex_apply,
    Matrix.one_apply, smul_eq_mul, hopping, axisIndex, hX,hY]
  by_cases h₁ : |(p.1.val:ℤ)-(q.1.val:ℤ)|=1 <;>
  by_cases h₂ : |(p.2.val:ℤ)-(q.2.val:ℤ)|=1 <;>
  by_cases h₃ : p.1=q.1 <;> by_cases h₄ : p.2=q.2 <;>
  simp_all [pathComplex_apply, Matrix.one_apply, hX, hY]

def gridNoise (n : ℕ) (δ : ℝ) (ω : Disorder) : Matrix (Grid n) (Grid n) ℂ :=
  diagonal (fun p => ((δ*ω (axisIndex n p).val:ℝ):ℂ))

theorem axisPencil_reindex_grid (n : ℕ) (E : ℂ) (δ : ℝ) (ω : Disorder) :
    (sitePencil (axisSquare n) E δ ω).submatrix (axisIndex n) (axisIndex n) =
      gridClean n+gridNoise n δ ω-E • 1 := by
  ext p q
  simp only [sitePencil,Matrix.submatrix_apply,Matrix.of_apply,Matrix.sub_apply,Matrix.add_apply,
    gridClean_apply,gridNoise]
  by_cases h : p=q
  · subst q
    simp [← sub_eq_add_neg,sub_add_eq_add_sub] <;> ring
  · have h' : axisIndex n p ≠ axisIndex n q := fun he => h ((axisIndex n).injective he)
    simp [h,h',Matrix.one_apply]

theorem gridNoise_opNorm_le (n : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) (ω : Disorder)
    (hω : ∀ p, ω p ∈ Icc (-1:ℝ) 1) : ‖gridNoise n δ ω‖≤δ := by
  unfold gridNoise
  rw [l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg hδ).2
  intro p
  rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg hδ]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (abs_le.mpr (hω (axisIndex n p).val)) hδ


end
end PC2675Zero
end PC2675Part44

/- Verified construction module PC2675DetLower. -/
section PC2675Part45
open Matrix
open scoped Matrix.Norms.L2Operator

namespace PC2675Fluctuation
noncomputable section

/-- Away from the clean eigenvalues, multiplying by the diagonal inverse
reduces the log-determinant comparison to one perturbation of the identity. -/
theorem diagonal_logdet_compare (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (u : ι → ℂ) (B : Matrix ι ι ℂ) (η δ : ℝ) (hη : 0 < η)
    (hu : ∀ i, η ≤ ‖u i‖) (hB : ‖B‖ ≤ δ) (hsmall : δ/η < 1) :
    (diagonal u+B).det ≠ 0 ∧
    |Real.log ‖(diagonal u+B).det‖ - ∑ i, Real.log ‖u i‖| ≤
      -(Fintype.card ι : ℝ)*Real.log (1-δ/η) := by
  let D := diagonal u
  let Dinv : Matrix ι ι ℂ := diagonal (fun i => (u i)⁻¹)
  let C := B*Dinv
  have hn (i : ι) : 0 < ‖u i‖ := hη.trans_le (hu i)
  have hInvD : Dinv*D=1 := by
    dsimp only [Dinv,D]
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases h : i=j
    · subst j
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      exact inv_mul_cancel₀ (norm_pos_iff.mp (hn i))
    · simp [h]
  have hN : ‖Dinv‖ ≤ η⁻¹ := by
    dsimp only [Dinv]
    rw [l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hη.le)).2
    intro i
    rw [norm_inv]
    exact (inv_le_inv₀ (hn i) hη).2 (hu i)
  have hC : ‖C‖ ≤ δ/η := by
    rw [div_eq_mul_inv]
    exact (norm_mul_le B Dinv).trans
      (mul_le_mul hB hN (norm_nonneg _) ((norm_nonneg _).trans hB))
  have hFactor : (1+C)*D=diagonal u+B := by
    rw [add_mul, one_mul, show C*D=B*(Dinv*D) by rw [← mul_assoc], hInvD, mul_one]
  obtain ⟨hcd,hlog⟩ := log_det_near_identity_abs C hsmall hC
  have hD : D.det ≠ 0 := by
    rw [show D.det=∏ i, u i by exact Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 (fun i _ => norm_pos_iff.mp (hn i))
  rw [← hFactor, Matrix.det_mul, norm_mul, Real.log_mul
    (norm_ne_zero_iff.mpr hcd) (norm_ne_zero_iff.mpr hD)]
  have hlogD : Real.log ‖D.det‖ = ∑ i, Real.log ‖u i‖ := by
    dsimp only [D]
    rw [Matrix.det_diagonal,norm_prod]
    exact Real.log_prod (fun i _ => (hn i).ne')
  rw [hlogD, add_sub_cancel_right]
  exact ⟨mul_ne_zero hcd hD,hlog⟩


end
end PC2675Fluctuation
end PC2675Part45

/- Verified construction module PC2675AxisLogCompare. -/
section PC2675Part46
open Filter MeasureTheory Matrix Set
open scoped Matrix.Norms.L2Operator
open PC002675 PC2675Fluctuation PC2675Averaging

namespace PC2675Zero
noncomputable section

def modalNoise (n : ℕ) (δ : ℝ) (ω : Disorder) : Matrix (Grid n) (Grid n) ℂ :=
  (gridUnitary n)ᴴ*gridNoise n δ ω*gridUnitary n

theorem modalNoise_opNorm_le {n : ℕ} (δ : ℝ) (hδ : 0 ≤ δ) (ω : Disorder)
    (hω : ∀ p, ω p ∈ Icc (-1:ℝ) 1) : ‖modalNoise n δ ω‖ ≤ δ := by
  change ‖star (gridUnitary n) * gridNoise n δ ω * gridUnitary n‖ ≤ δ
  rw [CStarRing.norm_mul_mem_unitary _ (gridUnitary_mem n),
    CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (gridUnitary_mem n))]
  exact gridNoise_opNorm_le n δ hδ ω hω

theorem modal_axisPencil (n : ℕ) (E : ℂ) (δ : ℝ) (ω : Disorder) :
    (gridUnitary n)ᴴ * (gridClean n+gridNoise n δ ω-E • 1) * gridUnitary n =
      diagonal (fun p => gridMode p-E) + modalNoise n δ ω := by
  let U := gridUnitary n
  have hu : Uᴴ*U=1 := (gridUnitary_mem n).1
  have hc : Uᴴ*gridClean n*U = diagonal (gridMode (n := n)) := by
    rw [mul_assoc, gridClean_mul_gridUnitary]
    change Uᴴ*(U*diagonal (gridMode (n := n)))=_
    rw [← mul_assoc,hu,one_mul]
  have hi : Uᴴ*(E • 1)*U = E • 1 := by
    rw [mul_smul_comm, mul_one, smul_mul_assoc, hu]
  have hd : diagonal (gridMode (n := n)) - E • 1 =
      diagonal (fun p => gridMode p-E) := by
    ext p q
    by_cases h : p=q <;> simp [h]
  change Uᴴ * (gridClean n+gridNoise n δ ω-E • 1) * U = _
  rw [mul_sub,sub_mul,mul_add,add_mul,hc,hi, ← sub_add_eq_add_sub,hd]
  rfl

theorem axisPencil_det_modal (n : ℕ) (E : ℂ) (δ : ℝ) (ω : Disorder) :
    (sitePencil (axisSquare n) E δ ω).det =
      (diagonal (fun p => gridMode p-E) + modalNoise n δ ω).det := by
  let U := gridUnitary n
  let P := gridClean n+gridNoise n δ ω-E • 1
  have hu : Uᴴ*U=1 := (gridUnitary_mem n).1
  have hUdet : Uᴴ.det*U.det=1 := by rw [← Matrix.det_mul,hu,Matrix.det_one]
  have hd : (Uᴴ*P*U).det=P.det := by
    simp only [Matrix.det_mul]
    rw [mul_right_comm, hUdet, one_mul]
  rw [← modal_axisPencil, hd]
  dsimp only [P]
  rw [← axisPencil_reindex_grid]
  exact (Matrix.det_submatrix_equiv_self (axisIndex n) _).symm

theorem ae_frozen_noise_box : ∀ᵐ ω ∂disorderLaw, ∀ p, ω p ∈ Icc (-1:ℝ) 1 := by
  rw [ae_all_iff]
  intro p
  have hh : MeasurePreserving (fun ω => ω p) disorderLaw unitUniform :=
    measurePreserving_eval_infinitePi (fun _ : Site => unitUniform) p
  exact hh.quasiMeasurePreserving.ae uniformReal_ae_mem

theorem axis_expected_logdet_upper (n : ℕ) (hn : 0 < n) (E : ℂ) (δ τ : ℝ)
    (hδ : 0 < δ) (hτ : 0 < τ) :
    siteExpected (axisSquare n) E δ ≤ (∑ p : Grid n, Real.log (max τ ‖gridMode p-E‖)) +
      (n:ℝ)^2 * Real.log (1+δ/τ) := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨hne,hInt⟩ := sitePencil_finite_basic (axisSquare n) E δ hδ
  have hBound : ∀ᵐ ω ∂disorderLaw, siteLog (axisSquare n) E δ ω ≤
      (∑ p : Grid n, Real.log (max τ ‖gridMode p-E‖))+(n:ℝ)^2*Real.log (1+δ/τ) := by
    filter_upwards [hne,ae_frozen_noise_box] with ω hω hBox
    rw [axisPencil_det_modal] at hω
    have h := clipped_diagonal_logdet_upper (fun p : Grid n => gridMode p-E)
      (modalNoise n δ ω) τ δ hτ (modalNoise_opNorm_le δ hδ.le ω hBox) hω
    unfold siteLog
    rw [axisPencil_det_modal]
    simpa only [Grid, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, pow_two] using h
  exact (integral_mono_ae hInt (integrable_const _) hBound).trans_eq (by simp)

theorem axis_logdet_compare_off (n : ℕ) (hn : 0 < n) (E : ℂ) (δ η : ℝ)
    (hδ : 0 < δ) (hη : 0 < η) (hsmall : δ/η < 1)
    (hE : ∀ p : Grid n, η ≤ ‖gridMode p-E‖) (ω : Disorder)
    (hω : ∀ p, ω p ∈ Icc (-1:ℝ) 1) :
    |siteLog (axisSquare n) E δ ω - ∑ p : Grid n, Real.log ‖gridMode p-E‖| ≤
      -(n:ℝ)^2*Real.log (1-δ/η) := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have h := (diagonal_logdet_compare (Grid n) (fun p => gridMode p-E) (modalNoise n δ ω)
    η δ hη hE (modalNoise_opNorm_le δ hδ.le ω hω) hsmall).2
  unfold siteLog
  rw [axisPencil_det_modal]
  simpa only [Grid,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,pow_two] using h


end
end PC2675Zero
end PC2675Part46

/- Verified construction module PC2675CleanGridLimit. -/
section PC2675Part47
open Filter MeasureTheory Set Matrix Polynomial
open scoped Topology ENNReal CompactlySupported
open PC002675 PC2675Fluctuation

namespace PC2675Zero
noncomputable section

theorem angularLebesgue_eq_unitOpen_prod : angularLebesgue = unitOpenVolume.prod unitOpenVolume := by
  rw [unitOpenVolume, restrict_Ico_eq_restrict_Icc, Measure.prod_restrict,
    ← Measure.volume_eq_prod, angularLebesgue, angularUnitBox]

theorem oneDimensionalSineGrid_integral (n : ℕ) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ x, f x ∂(oneDimensionalSineGrid n : Measure ℝ)) =
      (∑ j : Fin (n+1), f (sineGridPoint n j))/((n:ℝ)+1) := by
  change (∫ x, f x ∂unitOpenVolume.map (sineGridQuantile n)) = _
  rw [integral_map (sineGridQuantile_measurable n).aemeasurable hf.aestronglyMeasurable]
  exact integral_quantile_eq_grid_sum n f

def mappedSineGrid (n : ℕ) : ProbabilityMeasure ℂ :=
  ((oneDimensionalSineGrid n).prod (oneDimensionalSineGrid n)).map blochPush

theorem mappedSineGrid_tendsto : Tendsto mappedSineGrid atTop (𝓝 blochLaw) := by
  let m := fun n => (oneDimensionalSineGrid n).prod (oneDimensionalSineGrid n)
  let p := unitOpenProbability.prod unitOpenProbability
  have hp : Tendsto m atTop (𝓝 p) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
      (oneDimensionalSineGrid_tendsto.prodMk_nhds oneDimensionalSineGrid_tendsto)
  have hpush := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous m p hp continuous_blochPush
  have hEq : p.map blochPush = blochLaw := by
    apply ProbabilityMeasure.toMeasure_injective
    change (unitOpenVolume.prod unitOpenVolume).map blochPush = angularLebesgue.map blochPush
    rw [angularLebesgue_eq_unitOpen_prod]
  rwa [hEq] at hpush

theorem mappedSineGrid_integral (n : ℕ) {f : ℂ → ℝ} (hf : Continuous f) (B : ℝ)
    (hB : ∀ z, ‖f z‖ ≤ B) :
    (∫ z, f z ∂(mappedSineGrid n : Measure ℂ)) =
      (∑ p : Grid (n+1), f (gridMode p))/((n:ℝ)+1)^2 := by
  let ν := (oneDimensionalSineGrid n : Measure ℝ)
  let F : ℝ × ℝ → ℝ := f ∘ blochPush
  have hF : Continuous F := hf.comp continuous_blochPush
  have hIF : Integrable F (ν.prod ν) :=
    Integrable.of_bound hF.measurable.aestronglyMeasurable B (ae_of_all _ fun p => hB (blochPush p))
  change (∫ z, f z ∂(ν.prod ν).map blochPush) = _
  rw [integral_map continuous_blochPush.measurable.aemeasurable hf.measurable.aestronglyMeasurable]
  change (∫ p, F p ∂ν.prod ν) = _
  rw [integral_prod F hIF]
  have hInner (x : ℝ) : (∫ y, F (x,y) ∂ν) =
      (∑ j : Fin (n+1), F (x,sineGridPoint n j))/((n:ℝ)+1) :=
    oneDimensionalSineGrid_integral n ((hF.comp (continuous_const.prodMk continuous_id)).measurable)
  simp_rw [hInner]
  rw [integral_div, integral_finsetSum Finset.univ (fun j _ => ?_)]
  · have hOuter (j : Fin (n+1)) : (∫ x, F (x,sineGridPoint n j) ∂ν) =
        (∑ i : Fin (n+1), F (sineGridPoint n i,sineGridPoint n j))/((n:ℝ)+1) :=
      oneDimensionalSineGrid_integral n ((hF.comp (continuous_id.prodMk continuous_const)).measurable)
    simp_rw [hOuter, ← Finset.sum_div, div_div, ← pow_two]
    congr 1
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply congrArg f
    simpa only [sineGridPoint,Nat.cast_succ,add_assoc,one_add_one_eq_two] using
      (gridMode_as_blochPush (i,j)).symm
  · exact Integrable.of_bound ((hF.comp (continuous_id.prodMk continuous_const)).measurable).aestronglyMeasurable B
      (ae_of_all _ fun x => hB (blochPush (x,sineGridPoint n j)))

theorem diagonal_roots_multiset {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ℂ) :
    (diagonal u).charpoly.roots = (Finset.univ : Finset ι).val.map u := by
  rw [Matrix.charpoly_diagonal]
  have h := Polynomial.roots_multiset_prod_X_sub_C ((Finset.univ : Finset ι).val.map u)
  simpa only [Finset.prod, Multiset.map_map, Function.comp_def] using h

def cleanGridLaw (n : ℕ) : ProbabilityMeasure ℂ :=
  spectralMeasure (diagonal (gridMode (n := n+1)))

theorem cleanGridLaw_integral (n : ℕ) (f : ℂ → ℝ) :
    (∫ z, f z ∂(cleanGridLaw n : Measure ℂ)) =
      (∑ p : Grid (n+1), f (gridMode p))/((n:ℝ)+1)^2 := by
  change (∫ z, f z ∂((Fintype.card (Grid (n+1)):ℝ≥0∞)⁻¹ •
      (((diagonal (gridMode (n:=n+1))).charpoly.roots.map Measure.dirac).sum))) = _
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    (integral_multiset_dirac _ _).2, diagonal_roots_multiset, Multiset.map_map]
  simp only [Grid, Fintype.card_prod,Fintype.card_fin,Nat.cast_succ,Nat.cast_mul,pow_two,Finset.sum,
    div_eq_mul_inv, mul_comm, Function.comp_apply]

theorem cleanGridLaw_eq_mapped (n : ℕ) : cleanGridLaw n = mappedSineGrid n := by
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  obtain ⟨B,hB⟩ := f.continuous.bounded_above_of_compact_support f.hasCompactSupport
  exact (cleanGridLaw_integral n (fun z => f z)).trans
    (mappedSineGrid_integral n (f := fun z => f z) f.continuous B hB).symm

theorem cleanGridLaw_tendsto : Tendsto cleanGridLaw atTop (𝓝 blochLaw) :=
  mappedSineGrid_tendsto.congr (fun n => (cleanGridLaw_eq_mapped n).symm)

theorem norm_gridMode_le_three {n : ℕ} (p : Grid n) : ‖gridMode p‖ ≤ 3 := by
  rw [gridMode_as_blochPush]
  unfold blochPush
  apply (norm_add_le _ _).trans
  have hTwo : ‖(2:ℂ)‖ = (2:ℝ) := by simpa using Complex.norm_natCast 2
  simp only [norm_mul, hTwo, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, one_mul]
  linarith only [Real.abs_cos_le_one (Real.pi*(((p.1.val:ℝ)+1)/((n:ℝ)+1))),
    Real.abs_cos_le_one (Real.pi*(((p.2.val:ℝ)+1)/((n:ℝ)+1)))]

theorem cleanGridLaw_ae_norm_le_three (n : ℕ) :
    ∀ᵐ z ∂(cleanGridLaw n : Measure ℂ), ‖z‖ ≤ 3 := by
  let A := diagonal (gridMode (n:=n+1))
  change (∀ᵐ z ∂(spectralMeasure A : Measure ℂ), ‖z‖ ≤ 3)
  rw [ae_iff]
  apply spectralMeasure_no_mass_of_roots_avoided A _ (measurableSet_le continuous_norm.measurable measurable_const).compl
  intro z hz
  rw [show A.charpoly.roots=(Finset.univ : Finset (Grid (n+1))).val.map gridMode from diagonal_roots_multiset _] at hz
  obtain ⟨p,_,rfl⟩ := Multiset.mem_map.mp hz
  change ¬ ¬ ‖gridMode p‖ ≤ 3
  exact not_not.mpr (norm_gridMode_le_three p)

theorem blochLaw_ae_norm_le_three : ∀ᵐ z ∂(blochLaw : Measure ℂ), ‖z‖ ≤ 3 := by
  change ∀ᵐ z ∂angularLebesgue.map blochPush, ‖z‖ ≤ 3
  have hMeas : MeasurableSet {z : ℂ | ‖z‖ ≤ (3:ℝ)} :=
    measurableSet_le continuous_norm.measurable measurable_const
  refine (ae_map_iff continuous_blochPush.measurable.aemeasurable hMeas).2 (ae_of_all _ (fun p => ?_))
  unfold blochPush
  apply (norm_add_le _ _).trans
  have hTwo : ‖(2:ℂ)‖ = (2:ℝ) := by simpa using Complex.norm_natCast 2
  simp only [norm_mul, hTwo, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_I, one_mul]
  linarith only [Real.abs_cos_le_one (Real.pi*p.1),Real.abs_cos_le_one (Real.pi*p.2)]


end
end PC2675Zero
end PC2675Part47

/- Verified construction module PC2675AxisSpectral. -/
section PC2675Part48
open Filter MeasureTheory Set Metric Matrix Polynomial
open scoped Topology ENNReal Matrix.Norms.L2Operator
open PC002675 PC2675Fluctuation

namespace PC2675Zero
noncomputable section

def axisModalHamiltonian (n : ℕ) (δ : ℝ) (ω : Disorder) : Matrix (Grid (n+1)) (Grid (n+1)) ℂ :=
  diagonal (gridMode (n:=n+1)) + modalNoise (n+1) δ ω

def axisDirtyLaw (n : ℕ) (δ : ℝ) (ω : Disorder) : ProbabilityMeasure ℂ :=
  spectralMeasure (axisModalHamiltonian n δ ω)

def axisSamplePotential (n : ℕ) (E : ℂ) (δ : ℝ) (ω : Disorder) : ℝ :=
  siteLog (axisSquare (n+1)) E δ ω / ((n:ℝ)+1)^2

def axisMeanPotential (n : ℕ) (E : ℂ) (δ : ℝ) : ℝ :=
  siteExpected (axisSquare (n+1)) E δ / ((n:ℝ)+1)^2

theorem axis_modal_shift_det (n : ℕ) (E : ℂ) (δ : ℝ) (ω : Disorder) :
    (axisModalHamiltonian n δ ω-E • 1).det = (sitePencil (axisSquare (n+1)) E δ ω).det := by
  rw [axisPencil_det_modal]
  congr 1
  ext i j
  by_cases h : i=j
  · subst j
    simp [axisModalHamiltonian] <;> ring
  · simp [axisModalHamiltonian,h]

theorem axisModal_norm_bound (n : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) (ω : Disorder)
    (hω : ∀ p, ω p ∈ Icc (-1:ℝ) 1) : ‖axisModalHamiltonian n δ ω‖ ≤ 3+δ := by
  unfold axisModalHamiltonian
  have hD : ‖(diagonal (gridMode (n:=n+1)) : Matrix (Grid (n+1)) (Grid (n+1)) ℂ)‖ ≤ 3 := by
    rw [l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 3)).2 norm_gridMode_le_three
  exact (norm_add_le _ _).trans (add_le_add hD (modalNoise_opNorm_le δ hδ ω hω))

theorem axisDirtyLaw_ae_support (n : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) (ω : Disorder)
    (hω : ∀ p, ω p ∈ Icc (-1:ℝ) 1) :
    ∀ᵐ z ∂(axisDirtyLaw n δ ω : Measure ℂ), ‖z‖ ≤ 3+δ := by
  rw [ae_iff]
  apply spectralMeasure_no_mass_of_roots_avoided (axisModalHamiltonian n δ ω) _
    (measurableSet_le continuous_norm.measurable measurable_const).compl
  intro z hz
  change ¬ ¬ ‖z‖ ≤ 3+δ
  exact not_not.mpr ((norm_charpoly_root_le (axisModalHamiltonian n δ ω) hz).trans
    (axisModal_norm_bound n δ hδ ω hω))

theorem axis_modal_det_ae_ne (n : ℕ) (δ : ℝ) (ω : Disorder) :
    ∀ᵐ E ∂(volume : Measure ℂ), (axisModalHamiltonian n δ ω-E • 1).det ≠ 0 := by
  let A := axisModalHamiltonian n δ ω
  let S : Set ℂ := ((A.charpoly.roots.toFinset : Finset ℂ) : Set ℂ)
  have hs : volume S = 0 := (Finset.finite_toSet (A.charpoly.roots.toFinset)).measure_zero volume
  have h : ∀ᵐ E ∂(volume : Measure ℂ), E ∉ S := by
    rw [ae_iff]
    have hSet : {z : ℂ | ¬ z ∉ S} = S := by ext z; simp
    rwa [hSet]
  filter_upwards [h] with E hE
  change (A - E • 1).det ≠ 0
  have hp : A.charpoly ≠ 0 := A.charpoly_monic.ne_zero
  intro hz
  have hZ := norm_det_sub_smul_eq_eval A E
  rw [hz,norm_zero,eq_comm,norm_eq_zero] at hZ
  exact hE (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).2 hZ))

theorem axisSamplePotential_eq_logPotential_ae (n : ℕ) (δ : ℝ) (ω : Disorder) :
    (fun E => axisSamplePotential n E δ ω) =ᵐ[volume] logPotential (axisDirtyLaw n δ ω) := by
  filter_upwards [axis_modal_det_ae_ne n δ ω] with E hE
  unfold axisDirtyLaw
  rw [spectralMeasure_logPotential _ _ hE, axis_modal_shift_det]
  simp only [axisSamplePotential,siteLog,Grid,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,
    Nat.cast_succ,pow_two,div_eq_mul_inv,mul_comm]

theorem cleanGridLaw_logPotential (n : ℕ) (E : ℂ) :
    logPotential (cleanGridLaw n) E =
      (∑ p : Grid (n+1), Real.log ‖gridMode p-E‖)/((n:ℝ)+1)^2 := by
  rw [logPotential,cleanGridLaw_integral]
  simp only [norm_sub_rev E _]

def axisBadSet (n : ℕ) (η : ℝ) : Set ℂ :=
  ⋃ p : Grid (n+1), ball (gridMode p) η

theorem axisBadSet_measurable (n : ℕ) (η : ℝ) : MeasurableSet (axisBadSet n η) :=
  MeasurableSet.iUnion (fun _ => isOpen_ball.measurableSet)

theorem norm_mode_sub_ge_off_bad {n : ℕ} {η : ℝ} {E : ℂ} (hE : E ∉ axisBadSet n η)
    (p : Grid (n+1)) : η ≤ ‖gridMode p-E‖ := by
  by_contra hn
  have hLt : ‖gridMode p-E‖ < η := lt_of_not_ge hn
  refine hE (mem_iUnion.mpr ⟨p,?_⟩)
  rw [mem_ball,dist_eq_norm,norm_sub_rev E (gridMode p)]
  exact hLt

theorem axisBadSet_area_le (n : ℕ) (η : ℝ) (hη : 0 < η) :
    (volume : Measure ℂ) (axisBadSet n η) ≤ ENNReal.ofReal (((n:ℝ)+1)^2*(Real.pi*η^2)) := by
  have h := measure_iUnion_le (μ := (volume : Measure ℂ))
    (fun p : Grid (n+1) => ball (gridMode p) η)
  apply h.trans (le_of_eq ?_)
  simp_rw [Complex.volume_ball]
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hp : ENNReal.ofReal Real.pi = (NNReal.pi : ℝ≥0∞) := by
    rw [← NNReal.coe_real_pi]
    exact ENNReal.ofReal_coe_nnreal
  have hw : ENNReal.ofReal (Real.pi * η^2) = ENNReal.ofReal η ^ 2 * ↑NNReal.pi := by
    rw [ENNReal.ofReal_mul Real.pi_nonneg, ENNReal.ofReal_pow hη.le, hp, mul_comm]
  rw [← hw, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_succ]
  congr 1
  ring

theorem axisMeanPotential_eq_integral (n : ℕ) (E : ℂ) (δ : ℝ) :
    axisMeanPotential n E δ = ∫ ω, axisSamplePotential n E δ ω ∂disorderLaw := by
  simp only [axisMeanPotential,axisSamplePotential,siteExpected,integral_div]

theorem measurable_axisSamplePotential (n : ℕ) (δ : ℝ) :
    Measurable (fun p : ℂ × Disorder => axisSamplePotential n p.1 δ p.2) := by
  let S := axisSquare (n+1)
  have hM : Measurable (fun p : ℂ × Disorder => sitePencil S p.1 δ p.2) := by
    refine measurable_pi_iff.2 (fun i => measurable_pi_iff.2 (fun j => ?_))
    by_cases h : i=j
    · subst j
      simp only [sitePencil,Matrix.of_apply,ite_true]
      exact measurable_const.add ((Complex.continuous_ofReal.measurable.comp
        (measurable_const.mul ((measurable_pi_apply i.val).comp measurable_snd))).sub measurable_fst)
    · simp only [sitePencil,Matrix.of_apply,h,ite_false,add_zero]
      exact measurable_const
  have hD := continuous_id.matrix_det.measurable.comp hM
  exact (Real.measurable_log.comp hD.norm).div measurable_const


end
end PC2675Zero
end PC2675Part48

/- Verified construction module PC2675PotentialL1Weak. -/
section PC2675Part49
open Filter MeasureTheory Set Metric
open scoped Topology ENNReal

namespace PC2675Fluctuation
noncomputable section

def potentialDist (S : ℝ) (f g : ℂ → ℝ) : ℝ≥0∞ :=
  ∫⁻ c, ENNReal.ofReal ‖f c-g c‖ ∂energyBallLaw S

theorem potentialDist_symm (S : ℝ) (f g : ℂ → ℝ) :
    potentialDist S f g = potentialDist S g f := by
  unfold potentialDist
  simp only [norm_sub_rev]

theorem potentialDist_triangle (S : ℝ) {f g h : ℂ → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    potentialDist S f h ≤ potentialDist S f g + potentialDist S g h := by
  unfold potentialDist
  have hm : Measurable (fun c => ENNReal.ofReal ‖f c-g c‖) := ENNReal.measurable_ofReal.comp (hf.sub hg).norm
  rw [← lintegral_add_left hm]
  apply lintegral_mono
  intro c
  change ENNReal.ofReal ‖f c-h c‖ ≤ ENNReal.ofReal ‖f c-g c‖ + ENNReal.ofReal ‖g c-h c‖
  rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = ‖(f c-g c)+(g c-h c)‖ := by rw [sub_add_sub_cancel]
    _ ≤ _ := norm_add_le _ _

theorem potentialDist_congr {S : ℝ} {f g f' g' : ℂ → ℝ}
    (hf : f =ᵐ[volume] f') (hg : g =ᵐ[volume] g') :
    potentialDist S f g = potentialDist S f' g' := by
  refine lintegral_congr_ae ?_
  have hfr : f =ᵐ[energyBallLaw S] f' := ae_mono Measure.restrict_le_self hf
  have hgr : g =ᵐ[energyBallLaw S] g' := ae_mono Measure.restrict_le_self hg
  filter_upwards [hfr,hgr] with c hc hc'
  rw [hc,hc']

theorem ae_eq_of_potentialDist_zero {f g : ℂ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ S : ℕ, potentialDist S f g = 0) : f =ᵐ[volume] g := by
  have hm : Measurable (fun c => ENNReal.ofReal ‖f c-g c‖) :=
    ENNReal.measurable_ofReal.comp (hf.sub hg).norm
  have hB (S : ℕ) : f =ᵐ[energyBallLaw (S:ℝ)] g := by
    filter_upwards [(lintegral_eq_zero_iff hm).1 (h S)] with c hc
    change ENNReal.ofReal ‖f c-g c‖ = 0 at hc
    rwa [ENNReal.ofReal_eq_zero,norm_le_zero_iff,sub_eq_zero] at hc
  have hA : ∀ᵐ c ∂(volume : Measure ℂ), ∀ S : ℕ, c ∈ closedBall 0 (S:ℝ) → f c=g c :=
    ae_all_iff.2 (fun S => (ae_restrict_iff' isClosed_closedBall.measurableSet).1 (hB S))
  filter_upwards [hA] with c hc
  obtain ⟨S,hS⟩ := exists_nat_ge ‖c‖
  exact hc S (by simpa only [mem_closedBall,dist_zero_right] using hS)

theorem clip_const_small {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ τ > (0:ℝ), ENNReal.ofReal (2*Real.pi*τ^2)+ENNReal.ofReal (2*Real.pi*τ^2) < ε := by
  let τn := fun n : ℕ => 1/((n:ℝ)+1)
  have hτn : Tendsto τn atTop (𝓝 (0:ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hR := (tendsto_const_nhds (x := 2*Real.pi)).mul (hτn.pow 2)
  have hA' := (ENNReal.continuous_ofReal.tendsto _).comp hR
  have hA : Tendsto (fun n => ENNReal.ofReal (2*Real.pi*(τn n)^2)) atTop (𝓝 (0:ℝ≥0∞)) := by
    simpa only [Function.comp_def, zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,ENNReal.ofReal_zero] using hA'
  have hB : Tendsto (fun n => ENNReal.ofReal (2*Real.pi*(τn n)^2) +
      ENNReal.ofReal (2*Real.pi*(τn n)^2)) atTop (𝓝 0) := by simpa only [add_zero] using hA.add hA
  obtain ⟨n,hn⟩ := ((tendsto_order.mp hB).2 ε hε).exists
  exact ⟨τn n, by dsimp [τn]; positivity,hn⟩

theorem logPotential_L1_tendsto_of_weak {m : ℕ → ProbabilityMeasure ℂ} {μ : ProbabilityMeasure ℂ}
    (h : Tendsto m atTop (𝓝 μ)) (R S : ℝ)
    (hM : ∀ n, ∀ᵐ z ∂(m n : Measure ℂ), ‖z‖ ≤ R)
    (hμ : ∀ᵐ z ∂(μ : Measure ℂ), ‖z‖ ≤ R) :
    Tendsto (fun n => potentialDist S (logPotential (m n)) (logPotential μ)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun a ha => (not_lt_of_ge (show (0:ℝ≥0∞) ≤ a from zero_le) ha).elim, fun e he => ?_⟩
  obtain ⟨τ,hτ,hSmall⟩ := clip_const_small he
  let D := ENNReal.ofReal (2*Real.pi*τ^2)
  let eN := fun n => potentialDist S (clippedPotential (m n) τ) (clippedPotential μ τ)
  have hD : Tendsto eN atTop (𝓝 0) := clippedPotential_L1_tendsto h R S τ hτ hM hμ
  have hS : Tendsto (fun n => D + eN n + D) atTop (𝓝 (D+D)) := by
    simpa only [add_zero] using (tendsto_const_nhds.add hD).add (tendsto_const_nhds (x:=D))
  filter_upwards [(tendsto_order.mp hS).2 e hSmall] with n hn
  exact (logPotential_L1_le_clipped R S τ hτ hM hμ n).trans_lt hn

/-- Uniformly tight compact spectral measures are pinned by local L¹
convergence of their potentials, without extracting an a.e.-convergent energy
subsequence. -/
theorem weak_tendsto_of_logPotential_L1 (m : ℕ → ProbabilityMeasure ℂ) (μ : ProbabilityMeasure ℂ)
    (R : ℝ) (hM : ∀ n, ∀ᵐ z ∂(m n : Measure ℂ), ‖z‖ ≤ R)
    (hμ : ∀ᵐ z ∂(μ : Measure ℂ), ‖z‖ ≤ R)
    (hL : ∀ S : ℕ, Tendsto (fun n => potentialDist S (logPotential (m n)) (logPotential μ))
      atTop (𝓝 0)) :
    Tendsto m atTop (𝓝 μ) := by
  have hS := ballProbabilities_compact R
  have hm (n : ℕ) := (mem_ballProbabilities_iff (m n) R).2 (hM n)
  refine hS.tendsto_nhds_of_unique_mapClusterPt (.of_forall hm) ?_
  intro ν hν hCl
  have hN := (mem_ballProbabilities_iff ν R).1 hν
  obtain ⟨φ,hφ,hCon⟩ := hCl.tendsto_subseq
  have hEq : logPotential ν =ᵐ[(volume : Measure ℂ)] logPotential μ := by
    refine ae_eq_of_potentialDist_zero (measurable_logPotential ν) (measurable_logPotential μ) (fun S => ?_)
    let A := fun n => potentialDist S (logPotential (m (φ n))) (logPotential ν)
    let B := fun n => potentialDist S (logPotential (m (φ n))) (logPotential μ)
    have hA : Tendsto A atTop (𝓝 0) := logPotential_L1_tendsto_of_weak hCon R S
      (fun n => hM (φ n)) hN
    have hB : Tendsto B atTop (𝓝 0) := (hL S).comp hφ.tendsto_atTop
    have hZ : Tendsto (fun n => A n+B n) atTop (𝓝 0) := by simpa only [zero_add] using hA.add hB
    refine le_antisymm (ge_of_tendsto hZ (.of_forall (fun n => ?_))) zero_le
    have hTri := potentialDist_triangle S (f := logPotential ν)
      (g := logPotential (m (φ n))) (h := logPotential μ)
      (measurable_logPotential ν) (measurable_logPotential (m (φ n)))
    rwa [potentialDist_symm S (logPotential ν) (logPotential (m (φ n)))] at hTri
  exact ProbabilityMeasure.toMeasure_injective
    (measure_eq_of_logPotential_ae_eq ν μ R hN hμ hEq)


end
end PC2675Fluctuation
end PC2675Part49

/- Verified construction module PC2675AxisMeanCompare. -/
section PC2675Part50
open Filter MeasureTheory Set Metric NNReal
open scoped Topology ENNReal
open PC002675 PC2675Fluctuation

namespace PC2675Zero
noncomputable section

def clipDiskBound (S R τ : ℝ) : ℝ := |Real.log τ|+|Real.log (max τ (S+R))|

def axisCompareBudget (n : ℕ) (S δ η τ : ℝ) : ℝ≥0∞ :=
  energyBallLaw S univ * ENNReal.ofReal (-Real.log (1-δ/η)) +
    ENNReal.ofReal (((n:ℝ)+1)^2*(Real.pi*η^2)) * ENNReal.ofReal (2*clipDiskBound S 4 τ) +
    ENNReal.ofReal (2*Real.pi*τ^2)+ENNReal.ofReal (2*Real.pi*τ^2)

theorem measurable_integratedLogLoss (μ : Measure ℂ) [SFinite μ] (τ : ℝ) :
    Measurable (fun c : ℂ => ∫⁻ z, logLoss τ (c-z) ∂μ) :=
  Measurable.lintegral_prod_right (f := fun c z => logLoss τ (c-z))
    ((measurable_logLoss τ).comp (measurable_fst.sub measurable_snd))

theorem axisSamplePotential_norm_off (n : ℕ) (E : ℂ) (δ η : ℝ)
    (hδ : 0 < δ) (hη : 0 < η) (hsmall : δ/η < 1) (hE : E ∉ axisBadSet n η)
    (ω : Disorder) (hω : ∀ p, ω p ∈ Icc (-1:ℝ) 1) :
    ‖axisSamplePotential n E δ ω-logPotential (cleanGridLaw n) E‖ ≤
      -Real.log (1-δ/η) := by
  rw [cleanGridLaw_logPotential,axisSamplePotential,Real.norm_eq_abs]
  let x := siteLog (axisSquare (n+1)) E δ ω
  let y := ∑ p : Grid (n+1), Real.log ‖gridMode p-E‖
  let d := ((n:ℝ)+1)^2
  change |x/d-y/d| ≤ _
  have hd : 0 < d := by dsimp [d]; positivity
  rw [← sub_div x y d,abs_div,abs_of_pos hd]
  apply (div_le_iff₀ hd).2
  have ho := axis_logdet_compare_off (n+1) (by omega) E δ η hδ hη hsmall
    (fun p => norm_mode_sub_ge_off_bad hE p) ω hω
  simpa only [x,y,d,Nat.cast_succ,neg_mul,mul_neg,mul_comm] using ho

theorem axisSamplePotential_dist_le (n : ℕ) (S δ η τ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hη : 0 < η) (hsmall : δ/η < 1) (hτ : 0 < τ)
    (ω : Disorder) (hω : ∀ p, ω p ∈ Icc (-1:ℝ) 1) :
    potentialDist S (fun E => axisSamplePotential n E δ ω) (logPotential (cleanGridLaw n)) ≤
      axisCompareBudget n S δ η τ := by
  let β := energyBallLaw S
  let ν := axisDirtyLaw n δ ω
  let μ := cleanGridLaw n
  let F := fun c : ℂ => axisSamplePotential n c δ ω
  let C := ENNReal.ofReal (2*clipDiskBound S 4 τ)
  let J := ENNReal.ofReal (-Real.log (1-δ/η))
  let A := fun c : ℂ => ∫⁻ z, logLoss τ (c-z) ∂(ν : Measure ℂ)
  let B := fun c : ℂ => ∫⁻ z, logLoss τ (c-z) ∂(μ : Measure ℂ)
  let X := axisBadSet n η
  have hX : MeasurableSet X := axisBadSet_measurable n η
  have hν : ∀ᵐ z ∂(ν : Measure ℂ), ‖z‖ ≤ (4:ℝ) :=
    (axisDirtyLaw_ae_support n δ hδ.le ω hω).mono (fun z hz => hz.trans (by linarith))
  have hμ : ∀ᵐ z ∂(μ : Measure ℂ), ‖z‖ ≤ (4:ℝ) :=
    (cleanGridLaw_ae_norm_le_three n).mono (fun z hz => hz.trans (by norm_num))
  have hball : ∀ᵐ c ∂β, c ∈ closedBall 0 S := ae_restrict_mem isClosed_closedBall.measurableSet
  have hF : F =ᵐ[β] logPotential ν := ae_mono Measure.restrict_le_self
    (axisSamplePotential_eq_logPotential_ae n δ ω)
  have hA := ae_mono (μ := β) Measure.restrict_le_self (potential_clip_loss_pointwise ν τ 4 hτ hν)
  have hB := ae_mono (μ := β) Measure.restrict_le_self (potential_clip_loss_pointwise μ τ 4 hτ hμ)
  have hBound : ∀ᵐ c ∂β, ENNReal.ofReal ‖F c-logPotential μ c‖ ≤
      J + X.indicator (fun _ => C) c + A c+B c := by
    filter_upwards [hF,hA,hB,hball] with c hc hca hcb hcbal
    by_cases hmem : c ∈ X
    · rw [Set.indicator_of_mem hmem, hc]
      have hc' : ‖c‖ ≤ S := by simpa only [mem_closedBall,dist_zero_right] using hcbal
      let p := clippedPotential ν τ c
      let q := clippedPotential μ τ c
      have hC : ENNReal.ofReal ‖p-q‖ ≤ C := by
        apply ENNReal.ofReal_le_ofReal
        have ha := clippedPotential_norm_le ν τ 4 S hτ hν c hc'
        have hb := clippedPotential_norm_le μ τ 4 S hτ hμ c hc'
        change ‖p‖ ≤ clipDiskBound S 4 τ at ha
        change ‖q‖ ≤ clipDiskBound S 4 τ at hb
        exact (norm_sub_le p q).trans (by linarith)
      have hb : ‖logPotential ν c-logPotential μ c‖ ≤
          ‖p-logPotential ν c‖+‖p-q‖+‖q-logPotential μ c‖ := by
        rw [norm_sub_rev p (logPotential ν c)]
        calc
          _ = ‖(logPotential ν c-p)+(p-q)+(q-logPotential μ c)‖ := by congr 1; ring
          _ ≤ _ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have hle := ENNReal.ofReal_le_ofReal hb
      rw [ENNReal.ofReal_add (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _),
        ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)] at hle
      exact hle.trans ((add_le_add (add_le_add hca hC) hcb).trans
        (by calc A c+C+B c = C+A c+B c := by rw [add_comm (A c) C]
                _ ≤ J+C+A c+B c := by gcongr; exact le_add_self))
    · have hf := ENNReal.ofReal_le_ofReal (axisSamplePotential_norm_off n c δ η hδ hη hsmall hmem ω hω)
      exact hf.trans (by
        calc J ≤ J+X.indicator (fun _ => C) c := le_self_add
             _ ≤ J+X.indicator (fun _ => C) c + A c := le_self_add
             _ ≤ _ := le_self_add)
  have hI : (∫⁻ c, X.indicator (fun _ => C) c ∂β) ≤
      ENNReal.ofReal (((n:ℝ)+1)^2*(Real.pi*η^2))*C := by
    rw [lintegral_indicator hX,lintegral_const,Measure.restrict_apply_univ,mul_comm C]
    simpa only [mul_comm C] using
      (mul_le_mul_right ((Measure.restrict_le_self (μ := volume) (s := closedBall 0 S) X).trans
        (axisBadSet_area_le n η hη)) C)
  have hAint : (∫⁻ c, A c ∂β) ≤ ENNReal.ofReal (2*Real.pi*τ^2) :=
    (lintegral_mono' Measure.restrict_le_self le_rfl).trans (lintegral_logLoss_over_measure ν τ hτ)
  have hBint : (∫⁻ c, B c ∂β) ≤ ENNReal.ofReal (2*Real.pi*τ^2) :=
    (lintegral_mono' Measure.restrict_le_self le_rfl).trans (lintegral_logLoss_over_measure μ τ hτ)
  calc
    _ ≤ ∫⁻ c, J+X.indicator (fun _ => C) c+A c+B c ∂β := lintegral_mono_ae hBound
    _ = β univ*J+(∫⁻ c, X.indicator (fun _ => C) c ∂β)
          +(∫⁻ c, A c ∂β)+(∫⁻ c, B c ∂β) := by
      rw [lintegral_add_right _ (measurable_integratedLogLoss μ τ),
        lintegral_add_right _ (measurable_integratedLogLoss ν τ),
        lintegral_add_left measurable_const,lintegral_const,mul_comm J]
    _ ≤ _ := add_le_add (add_le_add (add_le_add le_rfl hI) hAint) hBint

theorem axisMeanPotential_dist_le (n : ℕ) (S δ η τ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hη : 0 < η) (hsmall : δ/η < 1) (hτ : 0 < τ) :
    potentialDist S (fun E => axisMeanPotential n E δ) (logPotential (cleanGridLaw n)) ≤
      axisCompareBudget n S δ η τ := by
  let ν := disorderLaw
  let β := energyBallLaw S
  let G := logPotential (cleanGridLaw n)
  let f := fun E ω => ENNReal.ofReal ‖axisSamplePotential n E δ ω-G E‖
  have hm : Measurable (Function.uncurry f) := ENNReal.measurable_ofReal.comp
    ((measurable_axisSamplePotential n δ).sub
      ((measurable_logPotential (cleanGridLaw n)).comp measurable_fst)).norm
  have hPoint (E : ℂ) : ENNReal.ofReal ‖axisMeanPotential n E δ-G E‖ ≤
      ∫⁻ ω, f E ω ∂ν := by
    have hInt : Integrable (fun ω => axisSamplePotential n E δ ω) ν :=
      (sitePencil_finite_basic (axisSquare (n+1)) E δ hδ).2.div_const _
    have hconst : (∫ _ω, G E ∂ν) = G E := by simp [ν]
    rw [axisMeanPotential_eq_integral, ← hconst, ← integral_sub hInt (integrable_const _)]
    exact (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)).trans_eq
      (ofReal_integral_eq_lintegral_ofReal (hInt.sub (integrable_const _)).norm
        (ae_of_all _ (fun _ => norm_nonneg _)))
  calc
    _ ≤ ∫⁻ E, ∫⁻ ω, f E ω ∂ν ∂β := lintegral_mono hPoint
    _ = ∫⁻ ω, ∫⁻ E, f E ω ∂β ∂ν := lintegral_lintegral_swap hm.aemeasurable
    _ ≤ ∫⁻ _ω, axisCompareBudget n S δ η τ ∂ν := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_frozen_noise_box] with ω hω
      exact axisSamplePotential_dist_le n S δ η τ hδ hδ1 hη hsmall hτ ω hω
    _ = _ := by simp [ν]


end
end PC2675Zero
end PC2675Part50

/- Verified construction module PC2675ZeroScales. -/
section PC2675Part51
open Filter MeasureTheory Set Metric
open scoped Topology ENNReal
open PC002675 PC2675Fluctuation

namespace PC2675Zero
noncomputable section

def noiseQuarter (δ : ℝ) : ℝ := δ ^ (1/4 : ℝ)
def compareSide (δ : ℝ) : ℕ := ⌊(noiseQuarter δ)⁻¹⌋₊
def compareRadius (δ : ℝ) : ℝ := (noiseQuarter δ)^2
def fillFraction (n : ℕ) : ℝ := ((n:ℝ)+1)^2/((n:ℝ)+2)^2

theorem noiseQuarter_pos {δ : ℝ} (hδ : 0 < δ) : 0 < noiseQuarter δ :=
  Real.rpow_pos_of_pos hδ _
theorem noiseQuarter_pow_four {δ : ℝ} (hδ : 0 < δ) : (noiseQuarter δ)^4 = δ := by
  unfold noiseQuarter
  rw [← Real.rpow_natCast,← Real.rpow_mul hδ.le]
  norm_num
theorem noiseQuarter_tendsto : Tendsto noiseQuarter (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h := (Real.continuousAt_rpow_const 0 (1/4) (Or.inr (by norm_num))).tendsto
  change Tendsto (fun δ : ℝ => δ ^ (1/4:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 0)
  simpa only [Real.zero_rpow (by norm_num : (1/4:ℝ) ≠ 0)] using
    h.mono_left nhdsWithin_le_nhds

theorem compareSide_tendsto : Tendsto compareSide (𝓝[>] (0:ℝ)) atTop := by
  have h := tendsto_rpow_neg_nhdsGT_zero (show -(1/4:ℝ)<0 by norm_num)
  refine (tendsto_nat_floor_atTop.comp h).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with δ hδ
  simp only [compareSide,Function.comp_def,noiseQuarter,Real.rpow_neg (le_of_lt hδ.out)]

theorem noise_pos_small_ae : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ < 1 ∧ noiseQuarter δ < 1 := by
  have hid : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  filter_upwards [eventually_mem_nhdsWithin, (tendsto_order.mp hid).2 1 zero_lt_one,
    (tendsto_order.mp noiseQuarter_tendsto).2 1 zero_lt_one] with δ ha hb hc
  exact ⟨ha,hb,hc⟩

theorem noise_over_compareRadius {δ : ℝ} (hδ : 0 < δ) : δ / compareRadius δ = compareRadius δ := by
  have hu := noiseQuarter_pos hδ
  apply (div_eq_iff (by unfold compareRadius; positivity)).2
  calc
    δ = (noiseQuarter δ)^4 := (noiseQuarter_pow_four hδ).symm
    _ = _ := by unfold compareRadius; ring

theorem compare_disk_area_tendsto :
    Tendsto (fun δ : ℝ => ((compareSide δ:ℝ)+1)^2*(Real.pi*(compareRadius δ)^2))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let g := fun δ : ℝ => Real.pi*(noiseQuarter δ+(noiseQuarter δ)^2)^2
  have hg : Tendsto g (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hh := (tendsto_const_nhds (x := Real.pi)).mul
      ((noiseQuarter_tendsto.add (noiseQuarter_tendsto.pow 2)).pow 2)
    simpa only [g,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,mul_zero] using hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
  · exact .of_forall (fun δ => by positivity)
  · filter_upwards [noise_pos_small_ae] with δ hδ
    let u := noiseQuarter δ
    have hu : 0 < u := noiseQuarter_pos hδ.1
    have hf : (compareSide δ:ℝ) ≤ u⁻¹ := Nat.floor_le (by positivity)
    have hs : ((compareSide δ:ℝ)+1)*u^2 ≤ u+u^2 := by
      calc
        _ ≤ (u⁻¹+1)*u^2 := by gcongr
        _ = _ := by field_simp [hu.ne'] <;> ring
    have hp : 0 ≤ ((compareSide δ:ℝ)+1)*u^2 := by positivity
    have hf' := pow_le_pow_left₀ hp hs 2
    calc
      _ = Real.pi*(((compareSide δ:ℝ)+1)*u^2)^2 := by dsimp only [compareRadius, u]; ring
      _ ≤ g δ := mul_le_mul_of_nonneg_left hf' Real.pi_nonneg

theorem fillFraction_bounds (n : ℕ) :
    0 ≤ fillFraction n ∧ fillFraction n ≤ 1 ∧ 1-fillFraction n ≤ 2/((n:ℝ)+2) := by
  have hn : 0 < (n:ℝ)+2 := by positivity
  refine ⟨by unfold fillFraction; positivity, ?_, ?_⟩
  · unfold fillFraction
    apply (div_le_iff₀ (sq_pos_of_pos hn)).2
    rw [one_mul]
    exact pow_le_pow_left₀ (by positivity : 0 ≤ (n:ℝ)+1) (by linarith) 2
  · unfold fillFraction
    have he : 2/((n:ℝ)+2) - (1-((n:ℝ)+1)^2/((n:ℝ)+2)^2) = 1/((n:ℝ)+2)^2 := by
      field_simp [hn.ne']; ring
    exact sub_nonneg.mp (by rw [he]; positivity)

theorem fill_shortfall_le_noiseQuarter {δ : ℝ} (hδ : 0 < δ) :
     1-fillFraction (compareSide δ) ≤ 2*noiseQuarter δ := by
  let u := noiseQuarter δ
  have hu : 0 < u := noiseQuarter_pos hδ
  have hF : u⁻¹ < (compareSide δ:ℝ)+1 := Nat.lt_floor_add_one _
  refine (fillFraction_bounds _).2.2.trans ?_
  apply (div_le_iff₀ (by positivity)).2
  have hM := mul_le_mul_of_nonneg_left (show u⁻¹ ≤ (compareSide δ:ℝ)+2 by linarith) hu.le
  rw [mul_inv_cancel₀ hu.ne'] at hM
  linarith only [hM]

theorem fill_shortfall_tendsto :
    Tendsto (fun δ => 1-fillFraction (compareSide δ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h : Tendsto (fun δ => 2*noiseQuarter δ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (2:ℝ))).mul noiseQuarter_tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall (fun δ => sub_nonneg.mpr (fillFraction_bounds _).2.1))
    (noise_pos_small_ae.mono fun δ hδ => fill_shortfall_le_noiseQuarter hδ.1)

theorem fill_shortfall_log_tendsto :
    Tendsto (fun δ => (1-fillFraction (compareSide δ))*(1-Real.log δ))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hLog := tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : 0 < (1/4:ℝ))
  have H : Tendsto (fun δ : ℝ => 2*(noiseQuarter δ-Real.log δ*noiseQuarter δ))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [noiseQuarter,mul_zero,sub_zero] using
      (tendsto_const_nhds (x := (2:ℝ))).mul (noiseQuarter_tendsto.sub hLog)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H ?_ ?_
  · filter_upwards [noise_pos_small_ae] with δ hδ
    exact mul_nonneg (sub_nonneg.mpr (fillFraction_bounds _).2.1)
      (by have hL := Real.log_nonpos hδ.1.le hδ.2.1.le; linarith)
  · filter_upwards [noise_pos_small_ae] with δ hδ
    have hp : 0 ≤ 1-Real.log δ := by have hL := Real.log_nonpos hδ.1.le hδ.2.1.le; linarith
    calc
      _ ≤ 2*noiseQuarter δ*(1-Real.log δ) :=
        mul_le_mul_of_nonneg_right (fill_shortfall_le_noiseQuarter hδ.1) hp
      _ = _ := by ring

theorem ofReal_tendsto_zero {α : Type*} {l : Filter α} {f : α → ℝ}
    (h : Tendsto f l (𝓝 0)) : Tendsto (fun x => ENNReal.ofReal (f x)) l (𝓝 0) := by
  simpa only [Function.comp_def,ENNReal.ofReal_zero] using
    (ENNReal.continuous_ofReal.tendsto (0:ℝ)).comp h

theorem axisCompareBudget_tendsto (S τ : ℝ) :
    Tendsto (fun δ => axisCompareBudget (compareSide δ) S δ (compareRadius δ) τ)
      (𝓝[>] (0:ℝ))
      (𝓝 (ENNReal.ofReal (2*Real.pi*τ^2)+ENNReal.ofReal (2*Real.pi*τ^2))) := by
  have hn : Tendsto (fun δ => compareRadius δ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [compareRadius,zero_pow (by decide : (2:ℕ) ≠ 0)] using noiseQuarter_tendsto.pow 2
  have hl : Tendsto (fun δ => -Real.log (1-δ/compareRadius δ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hOne : Tendsto (fun δ => 1-compareRadius δ) (𝓝[>] (0:ℝ)) (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub hn
    have hh : Tendsto (fun δ => -Real.log (1-compareRadius δ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa only [Function.comp_def,Real.log_one,neg_zero] using
        ((Real.continuousAt_log one_ne_zero).tendsto.comp hOne).neg
    refine hh.congr' ?_
    filter_upwards [noise_pos_small_ae] with δ hδ
    rw [noise_over_compareRadius hδ.1]
  have hJ := ENNReal.Tendsto.const_mul (ofReal_tendsto_zero hl)
    (a := energyBallLaw S univ) (Or.inr (measure_lt_top (energyBallLaw S) univ).ne)
  have hA := ENNReal.Tendsto.mul_const (ofReal_tendsto_zero compare_disk_area_tendsto)
    (b := ENNReal.ofReal (2*clipDiskBound S 4 τ)) (Or.inr ENNReal.ofReal_ne_top)
  simpa only [axisCompareBudget,mul_zero,zero_mul,zero_add] using
    ((hJ.add hA).add (tendsto_const_nhds (x := ENNReal.ofReal (2*Real.pi*τ^2)))).add
      (tendsto_const_nhds (x := ENNReal.ofReal (2*Real.pi*τ^2)))

theorem compare_mean_to_clean_limit (S : ℝ) :
    Tendsto (fun δ => potentialDist S (fun E => axisMeanPotential (compareSide δ) E δ)
        (logPotential (cleanGridLaw (compareSide δ)))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun a ha => (not_lt_of_ge (show (0:ℝ≥0∞) ≤ a from zero_le) ha).elim, fun e he => ?_⟩
  obtain ⟨τ,hτ,hε⟩ := clip_const_small he
  have h := (tendsto_order.mp (axisCompareBudget_tendsto S τ)).2 e hε
  filter_upwards [h,noise_pos_small_ae] with δ hA hδ
  have hη : 0 < compareRadius δ := sq_pos_of_pos (noiseQuarter_pos hδ.1)
  have hdiv : δ/compareRadius δ < 1 := by
    rw [noise_over_compareRadius hδ.1,compareRadius]
    nlinarith only [hδ.2.2, noiseQuarter_pos hδ.1,
      mul_pos (sub_pos.mpr hδ.2.2) (show 0 < noiseQuarter δ+1 by linarith [noiseQuarter_pos hδ.1])]
  exact (axisMeanPotential_dist_le _ S δ _ τ hδ.1 hδ.2.1.le hη hdiv hτ).trans_lt hA

theorem mean_to_bloch_limit (S : ℝ) :
    Tendsto (fun δ => potentialDist S (fun E => axisMeanPotential (compareSide δ) E δ)
      (logPotential blochLaw)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hQ := (logPotential_L1_tendsto_of_weak cleanGridLaw_tendsto 3 S
    cleanGridLaw_ae_norm_le_three blochLaw_ae_norm_le_three).comp compareSide_tendsto
  have hSum : Tendsto (fun δ => potentialDist S (fun E => axisMeanPotential (compareSide δ) E δ)
      (logPotential (cleanGridLaw (compareSide δ))) +
      potentialDist S (logPotential (cleanGridLaw (compareSide δ))) (logPotential blochLaw))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by simpa only [zero_add,Function.comp_def] using
        (compare_mean_to_clean_limit S).add hQ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum
    (.of_forall fun _ => zero_le) (.of_forall fun δ => ?_)
  apply potentialDist_triangle S _ (measurable_logPotential _)
  simpa only [axisMeanPotential_eq_integral] using
    (measurable_axisSamplePotential (compareSide δ) δ).stronglyMeasurable.integral_prod_right'.measurable


end
end PC2675Zero
end PC2675Part51

/- Verified construction module PC2675ZeroPressure. -/
section PC2675Part52
open Filter MeasureTheory Set Metric
open scoped Topology ENNReal
open PC002675 PC2675Fluctuation

namespace PC2675Zero
noncomputable section

theorem pressure_le_bloch_clipped (δ τ : ℝ) (hδ : 0 < δ) (hτ : 0 < τ) (E : ℂ) :
    fixedDisorderPressure δ E ≤ clippedPotential blochLaw τ E+Real.log (1+δ/τ) := by
  have hA : Tendsto (fun n => axisMeanPotential n E δ) atTop
      (𝓝 (fixedDisorderPressure δ E)) := by
    simpa only [axisMeanPotential, Nat.cast_succ, fixedDisorderPressure] using
      axis_expected_logDet_tendsto E δ hδ
  have hB := (clippedPotential_tendsto cleanGridLaw_tendsto 3 τ hτ
    cleanGridLaw_ae_norm_le_three blochLaw_ae_norm_le_three E).add
    (tendsto_const_nhds (x := Real.log (1+δ/τ)))
  apply le_of_tendsto_of_tendsto hA hB (.of_forall fun n => ?_)
  have h := axis_expected_logdet_upper (n+1) (by omega) E δ τ hδ hτ
  change axisMeanPotential n E δ ≤ clippedPotential (cleanGridLaw n) τ E + Real.log (1+δ/τ)
  rw [clippedPotential,cleanGridLaw_integral]
  simp only [norm_sub_rev E]
  unfold axisMeanPotential
  apply (div_le_iff₀ (by positivity)).2
  have hd : ((n:ℝ)+1)^2 ≠ 0 := by positivity
  simp only [Nat.cast_succ] at h
  rw [add_mul,div_mul_cancel₀ _ hd,mul_comm (Real.log _)]
  exact h

theorem pressure_ge_axis_tile (δ : ℝ) (hδ : 0 < δ) (E : ℂ) (n : ℕ) :
    fillFraction n * axisMeanPotential n E δ+(1-fillFraction n)*(Real.log δ-1) ≤
      fixedDisorderPressure δ E := by
  unfold fixedDisorderPressure
  have h := le_csSup (squareTiles_bddAbove E δ hδ) (mem_range_self n)
  refine (le_of_eq ?_).trans (add_le_add h le_rfl)
  simp only [squareTiles,sitePressure,axisSquare_card,Nat.cast_pow,Nat.cast_succ,
    fillFraction,axisMeanPotential]
  have h1 : ((n:ℝ)+1) ≠ 0 := by positivity
  have h2 : ((n:ℝ)+1+1) ≠ 0 := by positivity
  have h3 : ((n:ℝ)+2) ≠ 0 := by positivity
  rw [show (n:ℝ)+1+1=(n:ℝ)+2 by ring] at h2 ⊢
  field_simp
  <;> ring

theorem logPotential_L1_finite (μ : ProbabilityMeasure ℂ) (R S : ℝ)
    (hμ : ∀ᵐ z ∂(μ : Measure ℂ), ‖z‖ ≤ R) :
    (∫⁻ c, ENNReal.ofReal ‖logPotential μ c‖ ∂energyBallLaw S) ≠ ∞ := by
  let A := fun c : ℂ => ∫⁻ z, logLoss 1 (c-z) ∂(μ : Measure ℂ)
  let C := ENNReal.ofReal (clipDiskBound S R 1)
  let β := energyBallLaw S
  have hA := ae_mono (μ := β) Measure.restrict_le_self
    (potential_clip_loss_pointwise μ 1 R (by norm_num) hμ)
  have hball : ∀ᵐ c ∂β, c ∈ closedBall 0 S := ae_restrict_mem isClosed_closedBall.measurableSet
  have hb : ∀ᵐ c ∂β, ENNReal.ofReal ‖logPotential μ c‖ ≤ C+A c := by
    filter_upwards [hA,hball] with c hca hc
    have hC := ENNReal.ofReal_le_ofReal (clippedPotential_norm_le μ 1 R S (by norm_num) hμ c
      (by simpa only [mem_closedBall,dist_zero_right] using hc))
    have h := ENNReal.ofReal_le_ofReal (norm_add_le
      (logPotential μ c-clippedPotential μ 1 c) (clippedPotential μ 1 c))
    rw [sub_add_cancel,ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
      norm_sub_rev (logPotential μ c) (clippedPotential μ 1 c)] at h
    exact h.trans ((add_le_add hca hC).trans_eq (add_comm _ _))
  have hI : (∫⁻ c, A c ∂β) ≤ ENNReal.ofReal (2*Real.pi*1^2) :=
    (lintegral_mono' Measure.restrict_le_self le_rfl).trans
      (lintegral_logLoss_over_measure μ 1 (by norm_num))
  have hP : (∫⁻ c, C+A c ∂β) ≤ C * β univ+ENNReal.ofReal (2*Real.pi*1^2) := by
    rw [lintegral_add_left measurable_const,lintegral_const]
    exact add_le_add le_rfl hI
  exact ((lintegral_mono_ae hb).trans_lt (hP.trans_lt
    (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _), ENNReal.ofReal_lt_top⟩))).ne

theorem pressure_dist_bound (δ τ S : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hτ : 0 < τ) :
    potentialDist S (fixedDisorderPressure δ) (logPotential blochLaw) ≤
      ENNReal.ofReal (2*Real.pi*τ^2) +
      energyBallLaw S univ*ENNReal.ofReal (Real.log (1+δ/τ)) +
      potentialDist S (fun E => axisMeanPotential (compareSide δ) E δ) (logPotential blochLaw) +
      ENNReal.ofReal (1-fillFraction (compareSide δ)) *
        (∫⁻ c, ENNReal.ofReal ‖logPotential blochLaw c‖ ∂energyBallLaw S) +
      energyBallLaw S univ*ENNReal.ofReal ((1-fillFraction (compareSide δ))*(1-Real.log δ)) := by
  let β := energyBallLaw S
  let P := fixedDisorderPressure δ
  let m := compareSide δ
  let V := logPotential blochLaw
  let A := fun E => axisMeanPotential m E δ
  let s := 1-fillFraction m
  let D := fun c : ℂ => ∫⁻ z, logLoss τ (c-z) ∂(blochLaw : Measure ℂ)
  let C := Real.log (1+δ/τ)
  let F := fun c => ENNReal.ofReal ‖A c-V c‖
  let W := fun c => ENNReal.ofReal ‖V c‖
  let T := s*(1-Real.log δ)
  have hs : 0 ≤ s := sub_nonneg.mpr (fillFraction_bounds _).2.1
  have hL : 0 ≤ 1-Real.log δ := by
    linarith only [Real.log_nonpos hδ.le hδ1]
  have hC : 0 ≤ C := Real.log_nonneg (by have := div_pos hδ hτ; linarith)
  have hT : 0 ≤ T := mul_nonneg hs hL
  have hD := ae_mono (μ := β) Measure.restrict_le_self
    (potential_clip_loss_pointwise blochLaw τ 3 hτ blochLaw_ae_norm_le_three)
  have hBound : ∀ᵐ c ∂β, ENNReal.ofReal ‖P c-V c‖ ≤
      D c+ENNReal.ofReal C+F c+ENNReal.ofReal s*W c+ENNReal.ofReal T := by
    filter_upwards [hD] with c hc
    have hu := pressure_le_bloch_clipped δ τ hδ hτ c
    have hl := pressure_ge_axis_tile δ hδ c m
    change P c ≤ clippedPotential blochLaw τ c+C at hu
    change fillFraction m*A c+s*(Real.log δ-1) ≤ P c at hl
    have hf := fillFraction_bounds m
    have hUpper : P c-V c ≤ ‖clippedPotential blochLaw τ c-V c‖+C := by
      rw [Real.norm_eq_abs]
      have hle := le_abs_self (clippedPotential blochLaw τ c-V c)
      linarith only [hu,hle]
    have hw : fillFraction m*(V c-A c) ≤ ‖A c-V c‖ := by
      rw [Real.norm_eq_abs,abs_sub_comm]
      exact (mul_le_mul_of_nonneg_left (le_abs_self (V c-A c)) hf.1).trans
        ((mul_le_mul_of_nonneg_right hf.2.1 (abs_nonneg _)).trans_eq (one_mul _))
    have hLower : V c-P c ≤ ‖A c-V c‖+s*‖V c‖+T := by
      have hW := mul_le_mul_of_nonneg_left (show V c ≤ ‖V c‖ by rw [Real.norm_eq_abs]; exact le_abs_self _) hs
      have hE : V c - (fillFraction m*A c+s*(Real.log δ-1)) =
          fillFraction m*(V c-A c)+s*V c+T := by unfold s T; ring
      calc
        _ ≤ V c-(fillFraction m*A c+s*(Real.log δ-1)) := sub_le_sub_left hl _
        _ = _ := hE
        _ ≤ _ := add_le_add (add_le_add hw hW) le_rfl
    let R := ‖clippedPotential blochLaw τ c-V c‖+C+‖A c-V c‖+s*‖V c‖+T
    have hU : 0 ≤ ‖clippedPotential blochLaw τ c-V c‖+C :=
      add_nonneg (norm_nonneg _) hC
    have hR : ‖P c-V c‖ ≤ R := by
      rw [Real.norm_eq_abs]
      dsimp only [R]
      refine abs_le.mpr ⟨?_,?_⟩
      · linarith only [hLower,hU]
      · linarith only [hUpper,norm_nonneg (A c-V c),mul_nonneg hs (norm_nonneg (V c)),hT]
    have h := ENNReal.ofReal_le_ofReal hR
    dsimp only [R] at h
    rw [ENNReal.ofReal_add (add_nonneg (add_nonneg hU (norm_nonneg _))
        (mul_nonneg hs (norm_nonneg _))) hT,
      ENNReal.ofReal_add (add_nonneg hU (norm_nonneg _)) (mul_nonneg hs (norm_nonneg _)),
      ENNReal.ofReal_add hU (norm_nonneg _),
      ENNReal.ofReal_add (norm_nonneg _) hC,ENNReal.ofReal_mul hs] at h
    exact h.trans (add_le_add (add_le_add (add_le_add (add_le_add hc le_rfl) le_rfl) le_rfl) le_rfl)
  have hI : (∫⁻ c, D c ∂β) ≤ ENNReal.ofReal (2*Real.pi*τ^2) :=
    (lintegral_mono' Measure.restrict_le_self le_rfl).trans (lintegral_logLoss_over_measure blochLaw τ hτ)
  have hW : Measurable W := ENNReal.measurable_ofReal.comp (measurable_logPotential _).norm
  have hSW : Measurable (fun c => ENNReal.ofReal s * W c) := measurable_const.mul hW
  have hDC : Measurable (fun c => D c+ENNReal.ofReal C) :=
    (measurable_integratedLogLoss blochLaw τ).add measurable_const
  calc
    _ ≤ ∫⁻ c, D c+ENNReal.ofReal C+F c+ENNReal.ofReal s*W c+ENNReal.ofReal T ∂β :=
      lintegral_mono_ae hBound
    _ = (∫⁻ c, D c ∂β)+β univ*ENNReal.ofReal C+(∫⁻ c, F c ∂β)+
        ENNReal.ofReal s*(∫⁻ c, W c ∂β)+β univ*ENNReal.ofReal T := by
      rw [lintegral_add_right _ measurable_const,lintegral_add_right _ hSW,
        lintegral_add_left hDC,
        lintegral_add_right _ measurable_const,lintegral_const_mul _ hW,lintegral_const,lintegral_const]
      ac_rfl
    _ ≤ _ := add_le_add (add_le_add (add_le_add (add_le_add hI le_rfl) le_rfl) le_rfl) le_rfl

theorem pressure_bloch_local_L1 (S : ℝ) :
    Tendsto (fun δ => potentialDist S (fixedDisorderPressure δ) (logPotential blochLaw))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let β := energyBallLaw S
  let I := ∫⁻ c, ENNReal.ofReal ‖logPotential blochLaw c‖ ∂β
  have hI : I ≠ ∞ := logPotential_L1_finite blochLaw 3 S blochLaw_ae_norm_le_three
  have hf : β univ ≠ ∞ := (measure_lt_top β univ).ne
  apply tendsto_order.mpr
  refine ⟨fun a ha => (not_lt_of_ge (show (0:ℝ≥0∞) ≤ a from zero_le) ha).elim, fun e he => ?_⟩
  obtain ⟨τ,hτ,hSmall'⟩ := clip_const_small he
  let M := ENNReal.ofReal (2*Real.pi*τ^2)
  have hSmall : M < e := lt_of_le_of_lt le_self_add hSmall'
  have hl : Tendsto (fun δ : ℝ => Real.log (1+δ/τ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h0 : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0:ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have h1 : Tendsto (fun δ : ℝ => 1+δ/τ) (𝓝[>] (0:ℝ)) (𝓝 1) := by
      simpa only [zero_div,add_zero] using
        (tendsto_const_nhds (x := (1:ℝ))).add (h0.div_const τ)
    simpa only [Function.comp_def,Real.log_one] using (Real.continuousAt_log one_ne_zero).tendsto.comp h1
  have hB := ENNReal.Tendsto.const_mul (ofReal_tendsto_zero hl) (a := β univ) (Or.inr hf)
  have hM := mean_to_bloch_limit S
  have hS := ENNReal.Tendsto.mul_const (ofReal_tendsto_zero fill_shortfall_tendsto) (b := I) (Or.inr hI)
  have hT := ENNReal.Tendsto.const_mul (ofReal_tendsto_zero fill_shortfall_log_tendsto)
    (a := β univ) (Or.inr hf)
  have hSum : Tendsto (fun δ : ℝ => M+β univ*ENNReal.ofReal (Real.log (1+δ/τ))+
      potentialDist S (fun E => axisMeanPotential (compareSide δ) E δ) (logPotential blochLaw)+
      ENNReal.ofReal (1-fillFraction (compareSide δ))*I+
      β univ*ENNReal.ofReal ((1-fillFraction (compareSide δ))*(1-Real.log δ)))
      (𝓝[>] (0:ℝ)) (𝓝 M) := by
    simpa only [mul_zero,zero_mul,add_zero] using
      ((((tendsto_const_nhds (x:=M)).add hB).add hM).add hS).add hT
  filter_upwards [(tendsto_order.mp hSum).2 e hSmall,noise_pos_small_ae] with δ hh hδ
  exact (pressure_dist_bound δ τ S hδ.1 hδ.2.1.le hτ).trans_lt hh


end
end PC2675Zero
end PC2675Part52

/- Verified construction module PC2675NarrowAmoeba. -/
section PC2675Part53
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
end PC2675Part53

/- Verified construction module PC2675FrozenBlochSupport. -/
section PC2675Part54
open MeasureTheory

namespace PC002675
/-- Exact support relation with the original, unnormalized two winding integrals. -/
theorem frozen_amoeba_eq_blochLaw_support :
    amoebaSpectrum = (PC2675Zero.blochLaw : Measure ℂ).support := by
  change PC2675Narrow.amoebaSpectrum = _
  rw [PC2675Narrow.amoeba_eq_blochRectangle, PC2675Zero.blochLaw_support]
  rfl

end PC002675
end PC2675Part54

/- Verified construction module PC2675Final. -/
section PC2675Part55
open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace PC002675

open PC2675Zero PC2675Fluctuation

noncomputable def frozenDisorderLaw (δ : ℝ) : ProbabilityMeasure ℂ :=
  if hδ : 0 < δ then Classical.choose (frozen_exists_fixed_spectral_limit δ hδ) else blochLaw

theorem frozenDisorderLaw_spec (δ : ℝ) (hδ : 0 < δ) :
      (∀ᵐ z ∂(frozenDisorderLaw δ : Measure ℂ), ‖z‖ ≤ 5+δ) ∧
      fixedDisorderPressure δ =ᵐ[volume] logPotential (frozenDisorderLaw δ) ∧
      ∀ a b : ℕ, 0 < a → 0 < b →
        ∀ᵐ ω ∂disorderLaw,
          Tendsto (fun L : ℕ => spectralMeasure (finiteHamiltonian a b L δ ω)) atTop
            (𝓝 (frozenDisorderLaw δ)) := by
  unfold frozenDisorderLaw
  rw [dite_eq_left hδ]
  exact Classical.choose_spec (frozen_exists_fixed_spectral_limit δ hδ)

theorem frozenDisorderLaw_tendsto_bloch :
    Tendsto frozenDisorderLaw (𝓝[>] (0:ℝ)) (𝓝 blochLaw) := by
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro x hx
  let m : ℕ → ProbabilityMeasure ℂ := fun n =>
    if 0 < x n ∧ x n ≤ 1 then frozenDisorderLaw (x n) else blochLaw
  have hS (n : ℕ) : ∀ᵐ z ∂(m n : Measure ℂ), ‖z‖ ≤ 6 := by
    by_cases hh : 0 < x n ∧ x n ≤ 1
    · simp only [m,ite_eq_left hh]
      exact ((frozenDisorderLaw_spec _ hh.1).1).mono (fun z hz => hz.trans (by linarith only [hh.2]))
    · simp only [m,ite_eq_right hh]
      exact blochLaw_ae_norm_le_three.mono (fun _ hz => hz.trans (by norm_num))
  have hB : ∀ᵐ z ∂(blochLaw : Measure ℂ), ‖z‖ ≤ 6 :=
    blochLaw_ae_norm_le_three.mono (fun _ hz => hz.trans (by norm_num))
  have hp : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ ≤ 1 :=
    noise_pos_small_ae.mono (fun _ hh => ⟨hh.1,hh.2.1.le⟩)
  have hE : ∀ᶠ n in atTop, 0 < x n ∧ x n ≤ 1 := hx.eventually hp
  have hL (S : ℕ) : Tendsto
      (fun n => potentialDist S (logPotential (m n)) (logPotential blochLaw)) atTop (𝓝 0) := by
    refine ((pressure_bloch_local_L1 S).comp hx).congr' ?_
    filter_upwards [hE] with n hn
    simp only [Function.comp_def,m,ite_eq_left hn]
    exact potentialDist_congr (frozenDisorderLaw_spec _ hn.1).2.1 Filter.EventuallyEq.rfl
  refine (weak_tendsto_of_logPotential_L1 m blochLaw 6 hS hB hL).congr' ?_
  filter_upwards [hE] with n hn
  simp only [m,ite_eq_left hn,Function.comp_def]

end PC002675

open PC002675 in
theorem rhombus_disorder_amoeba (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ∃ (limit : ℝ → ProbabilityMeasure ℂ) (zeroLimit : ProbabilityMeasure ℂ),
      (∀ δ > 0, ∀ᵐ ω ∂disorderLaw,
        Tendsto (fun L : ℕ => spectralMeasure (finiteHamiltonian a b L δ ω))
          atTop (𝓝 (limit δ))) ∧
      Tendsto limit (𝓝[>] (0 : ℝ)) (𝓝 zeroLimit) ∧
      (zeroLimit : Measure ℂ).support = amoebaSpectrum := by
  exact ⟨frozenDisorderLaw,PC2675Zero.blochLaw,fun δ hδ =>
    (frozenDisorderLaw_spec δ hδ).2.2 a b ha hb,
    frozenDisorderLaw_tendsto_bloch,frozen_amoeba_eq_blochLaw_support.symm⟩
end PC2675Part55
