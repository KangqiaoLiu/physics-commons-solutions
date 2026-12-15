import PC2675SineUnitary
import PC2675BlochLaw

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

#print axioms gridClean_mul_gridUnitary
#print axioms axisPencil_reindex_grid
#print axioms gridNoise_opNorm_le

end
end PC2675Zero

