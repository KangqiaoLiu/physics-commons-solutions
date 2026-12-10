import OfficialGroundFibers

open PC003072 Matrix
open scoped Matrix Kronecker
namespace PC3072OfficialBridge
open PC3072BlockTensor
noncomputable section

/-- An arbitrary vector on the ordered block, with exactly one fixed exterior. -/
def fixedExterior {n k : ℕ} (j : Fin n) (hk : k ≤ n)
    (x : Config k → ℂ) (o : Outside (k := k) j → Spin) : Config n → ℂ := by
  classical
  exact fun a => if (coord j hk a).2 = o then x (coord j hk a).1 else 0

theorem embed_vecMulVec_on_reference {n k : ℕ} (j : Fin n) (hk : k ≤ n)
    (x : Config k → ℂ) (t : Config k) (o : Outside (k := k) j → Spin) :
    embedBlock j (Matrix.vecMulVec x (star (Pi.single t (1 : ℂ)))) *ᵥ
      Pi.single ((coord j hk).symm (t,o)) 1 = fixedExterior j hk x o := by
  classical
  let e := coord j hk
  rw [Matrix.mulVec_single_one]
  funext a
  have h := congrFun (congrFun (reindex_embedBlock j hk
    (Matrix.vecMulVec x (star (Pi.single t (1 : ℂ))))) (e a)) (t,o)
  change embedBlock j (Matrix.vecMulVec x (star (Pi.single t (1 : ℂ))))
    (e.symm (e a)) (e.symm (t,o)) =
    (Matrix.vecMulVec x (star (Pi.single t (1 : ℂ)))) (e a).1 t *
      (1 : Matrix (Outside (k := k) j → Spin) (Outside (k := k) j → Spin) ℂ) (e a).2 o at h
  rw [Equiv.symm_apply_apply] at h
  change embedBlock j (Matrix.vecMulVec x (star (Pi.single t (1 : ℂ))))
    a (e.symm (t,o)) = _
  rw [h]
  simp [Matrix.vecMulVec_apply, Matrix.one_apply, fixedExterior, e, mul_ite]

theorem embed_rankOne_fixedExterior {n k : ℕ} (j : Fin n) (hk : k ≤ n)
    (x : Config k → ℂ) (t : Config k) (o : Outside (k := k) j → Spin) (z : Config n) :
    embedBlock j (Matrix.vecMulVec x (star (Pi.single t (1 : ℂ)))) *
      Matrix.vecMulVec (Pi.single ((coord j hk).symm (t,o)) 1) (star (Pi.single z 1)) =
      Matrix.vecMulVec (fixedExterior j hk x o) (star (Pi.single z 1)) := by
  rw [Matrix.mul_vecMulVec, embed_vecMulVec_on_reference]

theorem fixedExterior_rankOne_embed {n k : ℕ} (j : Fin n) (hk : k ≤ n)
    (x : Config k → ℂ) (t : Config k) (o : Outside (k := k) j → Spin) (z : Config n) :
    Matrix.vecMulVec (Pi.single z 1) (star (Pi.single ((coord j hk).symm (t,o)) 1)) *
      embedBlock j (Matrix.vecMulVec (Pi.single t 1) (star x)) =
      Matrix.vecMulVec (Pi.single z 1) (star (fixedExterior j hk x o)) := by
  have h := congrArg Matrix.conjTranspose (embed_rankOne_fixedExterior j hk x t o z)
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_vecMulVec, embedBlock_conjTranspose,
    star_star] using h

theorem sum_fixedExterior_fibers {n k : ℕ} (j : Fin n) (hk : k ≤ n)
    (v : Config n → ℂ) :
    ∑ o : Outside (k := k) j → Spin, fixedExterior j hk (fiber j hk v o) o = v := by
  classical
  funext a
  rw [Finset.sum_apply]
  simp [fixedExterior, fiber]

#print axioms embed_rankOne_fixedExterior
#print axioms fixedExterior_rankOne_embed
#print axioms sum_fixedExterior_fibers
end
end PC3072OfficialBridge
