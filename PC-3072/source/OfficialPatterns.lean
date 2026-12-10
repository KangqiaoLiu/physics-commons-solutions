import OfficialGlobalFibers

open PC003072 Matrix
open scoped Matrix

namespace PC3072OfficialBridge
open PC3072LocalCertificate PC3072BlockTensor

/-- Explicit amplitudes and integer coefficients in each tested local relation. -/
def testPattern (i : Fin 25) : List (Config 3 × ℤ) :=
  ![
    [(![.minus, .minus, .minus], 1)],
    [(![.minus, .minus, .zero], 1)],
    [(![.minus, .minus, .plus], 1)],
    [(![.minus, .minus, .minus], 1)],
    [(![.zero, .minus, .minus], 1)],
    [(![.plus, .minus, .minus], 1)],
    [(![.minus, .zero, .minus], 1), (![.zero, .minus, .minus], 1)],
    [(![.minus, .zero, .zero], 1), (![.zero, .minus, .zero], 1)],
    [(![.minus, .zero, .plus], 1), (![.zero, .minus, .plus], 1)],
    [(![.minus, .minus, .zero], 1), (![.minus, .zero, .minus], 1)],
    [(![.zero, .minus, .zero], 1), (![.zero, .zero, .minus], 1)],
    [(![.plus, .minus, .zero], 1), (![.plus, .zero, .minus], 1)],
    [(![.minus, .plus, .minus], 1), (![.zero, .zero, .minus], 2), (![.plus, .minus, .minus], 1)],
    [(![.minus, .plus, .zero], 1), (![.zero, .zero, .zero], 2), (![.plus, .minus, .zero], 1)],
    [(![.minus, .plus, .plus], 1), (![.zero, .zero, .plus], 2), (![.plus, .minus, .plus], 1)],
    [(![.minus, .minus, .plus], 1), (![.minus, .zero, .zero], 2), (![.minus, .plus, .minus], 1)],
    [(![.zero, .minus, .plus], 1), (![.zero, .zero, .zero], 2), (![.zero, .plus, .minus], 1)],
    [(![.plus, .minus, .plus], 1), (![.plus, .zero, .zero], 2), (![.plus, .plus, .minus], 1)],
    [(![.zero, .zero, .plus], 1), (![.plus, .zero, .zero], -1)],
    [(![.minus, .plus, .plus], -1), (![.plus, .plus, .minus], 1)],
    [(![.zero, .plus, .plus], 1), (![.plus, .plus, .zero], 1)],
    [(![.minus, .plus, .zero], -1), (![.zero, .minus, .plus], 1)],
    [(![.zero, .plus, .minus], 1), (![.plus, .minus, .zero], -1)],
    [(![.minus, .plus, .minus], 1), (![.zero, .minus, .zero], -2)],
    [(![.zero, .plus, .zero], 2), (![.plus, .minus, .plus], -1), (![.plus, .plus, .minus], 1)]
  ] i

def patternCoeff (i : Fin 25) (k : Fin 27) : ℤ :=
  ((testPattern i).map fun (u,c) => if k = certIndex u then c else 0).sum

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem testPattern_match (i : Fin 25) (k : Fin 27) :
    tests i k = patternCoeff i k := by
  fin_cases i <;> fin_cases k <;> decide

private theorem sparse_eval {α β : Type*} [Fintype β] [DecidableEq β]
    (e : α → β) (p : List (α × ℤ)) (v : β → ℂ) :
    (∑ k : β, (((p.map fun (u,c) => if k = e u then c else 0).sum : ℤ) : ℂ) * v k) =
      (p.map fun (u,c) => (c : ℂ) * v (e u)).sum := by
  induction p with
  | nil => simp
  | cons p ps ih =>
    rcases p with ⟨u,c⟩
    simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul, Finset.sum_add_distrib, ih]
    simp [Int.cast_ite, ite_mul]

/-- Each explicit amplitude relation holds on a fixed exterior of an official block. -/
theorem official_bulk_pattern {n : ℕ} (j : Fin n) (hlen : 3 ≤ n)
    (v : Config n → ℂ) (hv : embedBlock j bulkProjector *ᵥ v = 0)
    (o : Outside (k := 3) j → Spin) (i : Fin 25) :
    ((testPattern i).map fun (s,c) => (c : ℂ) * fiber j hlen v o s).sum = 0 := by
  have hh := congrFun (official_bulk_fiber_tests j hlen v hv o) i
  change (∑ k : Fin 27, (tests i k : ℂ) * fiber j hlen v o (certIndex.symm k)) = 0 at hh
  simp_rw [testPattern_match] at hh
  simp only [patternCoeff] at hh
  rw [sparse_eval] at hh
  simpa only [Equiv.symm_apply_apply] using hh

#print axioms testPattern_match
#print axioms official_bulk_pattern
end PC3072OfficialBridge
