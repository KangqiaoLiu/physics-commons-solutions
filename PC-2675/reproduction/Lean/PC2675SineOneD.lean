import PC2675CutMean
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum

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

#print axioms sine_path_eigenvector
#print axioms sineEigenvalue_injective

end
end PC2675Zero

