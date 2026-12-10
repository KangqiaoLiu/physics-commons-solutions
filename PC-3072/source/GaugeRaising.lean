import IntegerMPS

/- Replace coefficient counting by telescoping the two-dimensional
virtual commutator. No expansion into site subsets is needed. -/
namespace PC3072IntegerMPS
open PC3072WordReduction PC3072WordReduction.Letter
open scoped BigOperators

def virtualCharge : Mat := !![1, 0; 0, 0]

def letterCharge : Letter → ℤ
  | plus => 1
  | zero => 0
  | minus => -1

def gaugeSign (p : Bool) : ℤ := if p then 1 else -1

def raisedTensor (p : Bool) (a : Letter) : Mat :=
  if a = plus then (2*gaugeSign p) • coherent p minus else 0

def raisedProduct : Bool → Word → Mat
  | _, [] => 0
  | p, a::w => raisedTensor p a * wordProduct (!p) w +
                coherent p a * raisedProduct (!p) w

def wordChargeZ : Word → ℤ
  | [] => 0
  | a::w => letterCharge a + wordChargeZ w

theorem raisedTensor_gauge (p : Bool) (a : Letter) :
    raisedTensor p a =
      virtualCharge * coherent p a - coherent p a * virtualCharge - letterCharge a • coherent p a := by
  cases p <;> cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;> decide

theorem raisedProduct_gauge (p : Bool) (w : Word) :
    raisedProduct p w =
      virtualCharge * wordProduct p w - wordProduct p w * virtualCharge -
        wordChargeZ w • wordProduct p w := by
  induction w generalizing p with
  | nil => simp [raisedProduct, wordProduct, wordChargeZ]
  | cons a w ih =>
    simp only [raisedProduct, wordProduct, wordChargeZ, raisedTensor_gauge, ih,
      add_zsmul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
    noncomm_ring

theorem raisedProduct_trace (p : Bool) (w : Word) :
    Matrix.trace (raisedProduct p w) = -wordChargeZ w * Matrix.trace (wordProduct p w) := by
  rw [raisedProduct_gauge, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm virtualCharge,
    sub_self, zero_sub, Matrix.trace_smul]
  simp [zsmul_eq_mul]

def flipToMinus {n : ℕ} (f : Fin n → Letter) (i : Fin n) : Fin n → Letter :=
  fun j => if j = i then minus else f j

theorem gaugeSign_toggle (p : Bool) : gaugeSign (!p) = -gaugeSign p := by
  cases p <;> decide

theorem gaugeSign_phase (p : Bool) (i : ℕ) :
    gaugeSign (phaseAfter p i) = gaugeSign p * (-1)^i := by
  induction i generalizing p with
  | zero => simp [phaseAfter]
  | succ i ih =>
    rw [phaseAfter, ih, gaugeSign_toggle, pow_succ]
    ring

theorem raisedProduct_eq_sum {n : ℕ} (p : Bool) (f : Fin n → Letter) :
    raisedProduct p (List.ofFn f) = ∑ i : Fin n,
      if f i = plus then
        (2 * (gaugeSign p * (-1)^i.val)) • wordProduct p (List.ofFn (flipToMinus f i))
      else 0 := by
  induction n generalizing p with
  | zero => simp [raisedProduct]
  | succ n ih =>
    rw [List.ofFn_succ, raisedProduct, Fin.sum_univ_succ, ih (!p) (fun i => f i.succ),
      Finset.mul_sum]
    congr 1
    · by_cases h : f 0 = plus
      · have hh : (fun i : Fin n => flipToMinus f 0 i.succ) = (fun i : Fin n => f i.succ) := by
          funext i
          simp [flipToMinus]
        rw [if_pos h, List.ofFn_succ, hh]
        simp [raisedTensor, h, flipToMinus, wordProduct, smul_mul_assoc, mul_assoc]
      · simp [raisedTensor, h]
    · apply Finset.sum_congr rfl
      intro i _
      have ht : (fun j : Fin n => flipToMinus f i.succ j.succ) =
          flipToMinus (fun j : Fin n => f j.succ) i := by
        funext j
        simp [flipToMinus]
      rw [gaugeSign_toggle]
      by_cases h : f i.succ = plus
      · have h0 : flipToMinus f i.succ 0 = f 0 := by
          unfold flipToMinus
          exact if_neg (by intro he; have hval := congrArg Fin.val he; simp at hval)
        simp only [h, ite_true]
        rw [List.ofFn_succ, ht, wordProduct, h0, mul_smul_comm, Fin.val_succ, pow_succ]
        congr 1 <;> ring
      · simp [h]

theorem wordChargeZ_ofFn {n : ℕ} (f : Fin n → Letter) :
    wordChargeZ (List.ofFn f) = ∑ i : Fin n, letterCharge (f i) := by
  induction n with
  | zero => simp [wordChargeZ]
  | succ n ih => rw [List.ofFn_succ, wordChargeZ, Fin.sum_univ_succ, ih]

theorem trace_raising_sum {n : ℕ} (p : Bool) (f : Fin n → Letter) :
    (∑ i : Fin n, if f i = plus then
       (2 * (gaugeSign p * (-1)^i.val)) * Matrix.trace (wordProduct p (List.ofFn (flipToMinus f i)))
        else 0) =
      -(∑ i : Fin n, letterCharge (f i)) * Matrix.trace (wordProduct p (List.ofFn f)) := by
  rw [← wordChargeZ_ofFn, ← raisedProduct_trace, raisedProduct_eq_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with h
  · rw [Matrix.trace_smul]
    rfl
  · simp

#print axioms trace_raising_sum
end PC3072IntegerMPS
