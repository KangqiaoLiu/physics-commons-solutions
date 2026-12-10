import BlockTensor

open PC003072 Matrix
open scoped Matrix Kronecker

namespace PC3072OfficialBridge
open PC3072BlockTensor

/-- The registered embedding acts on a computational column without changing
a single exterior coordinate. The identity is valid for wrapping blocks. -/
theorem embed_single_action {n k : ℕ} (j : Fin n) (hk : k ≤ n) (s t : Config k)
    (o : Outside (k := k) j → Spin) (z : Config n) :
    embedBlock j (Matrix.single s t (1 : ℂ)) * Matrix.single ((coord j hk).symm (t,o)) z 1 =
      Matrix.single ((coord j hk).symm (s,o)) z 1 := by
  classical
  let e := coord j hk
  ext a b
  by_cases h : b = z
  · subst b
    rw [Matrix.mul_single_apply_same, mul_one]
    have eM := congrFun (congrFun (reindex_embedBlock j hk (Matrix.single s t (1 : ℂ))) (e a)) (t,o)
    change embedBlock j (Matrix.single s t (1 : ℂ)) (e.symm (e a)) (e.symm (t,o)) =
      ((Matrix.single s t (1 : ℂ)) (e a).1 t) *
        (1 : Matrix (Outside (k := k) j → Spin) (Outside (k := k) j → Spin) ℂ) (e a).2 o at eM
    rw [Equiv.symm_apply_apply] at eM
    change embedBlock j (Matrix.single s t (1 : ℂ)) a (e.symm (t,o)) =
      Matrix.single (e.symm (s,o)) z 1 a z
    rw [eM, Matrix.single_apply, Matrix.single_apply, Matrix.one_apply]
    simp only [and_true]
    by_cases h' : e a = (s,o)
    · have haa : e.symm (s,o) = a := e.symm_apply_eq.mpr h'.symm
      simp [h', haa]
    · have haa : e.symm (s,o) ≠ a := fun ha => h' ((e.symm_apply_eq.mp ha).symm)
      rw [if_neg haa]
      by_cases hs : s = (e a).1
      · have ho : (e a).2 ≠ o := fun ho => h' (Prod.ext hs.symm ho)
        simp [ho]
      · simp [hs]
  · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ h]
    simp [Ne.symm h]

theorem single_action_embed {n k : ℕ} (j : Fin n) (hk : k ≤ n) (s t : Config k)
    (o : Outside (k := k) j → Spin) (z : Config n) :
    Matrix.single z ((coord j hk).symm (t,o)) (1 : ℂ) * embedBlock j (Matrix.single t s 1) =
      Matrix.single z ((coord j hk).symm (s,o)) 1 := by
  have h := congrArg Matrix.conjTranspose (embed_single_action j hk s t o z)
  simpa only [Matrix.conjTranspose_mul, embedBlock_conjTranspose, Matrix.conjTranspose_single, star_one] using h

theorem euclidean_single_pair_eq_matrix_single {k : ℕ} (s t : Config k) :
    Matrix.vecMulVec (EuclideanSpace.single s (1 : ℂ)).ofLp
      (star (EuclideanSpace.single t (1 : ℂ)).ofLp) =
      Matrix.single s t 1 := by
  classical
  ext i j
  by_cases hs : s = i <;> by_cases ht : t = j <;>
    simp [Matrix.vecMulVec_apply, Matrix.single_apply, PiLp.ofLp_single, Pi.single_apply,
      hs, ht, eq_comm]

#print axioms embed_single_action
#print axioms single_action_embed
#print axioms euclidean_single_pair_eq_matrix_single
end PC3072OfficialBridge
