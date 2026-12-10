import OfficialCoordinates
import LocalRowCertificate

namespace PC3072OfficialBridge
open PC003072

/-- Integer expression proved equal to the exact official complex operator. -/
def raisingZ (s t : Config 3) : ℤ :=
  ∑ j : Fin 3, (-1 : ℤ) ^ j.val *
    (if s j = .plus ∧ t j = .minus ∧ (∀ i : Fin 3, i ≠ j → s i = t i)
      then 2 else 0)

theorem raisingZ_cast (s t : Config 3) : (raisingZ s t : ℂ) = tripleRaising s t := by
  rw [entry_of_tripleRaising, raisingZ, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Int.cast_mul, Int.cast_pow]
  norm_num only [Int.cast_neg, Int.cast_one]
  split_ifs <;> norm_num

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem raisingZ_matches (i j : Fin 27) :
    raisingZ (certIndex.symm i) (certIndex.symm j) =
      -PC3072LocalCertificate.raising i j := by
  fin_cases i <;> fin_cases j <;> decide

/-- Exact official operator in collaborator coordinates: the only difference
is the overall staggered sign. -/
theorem officialRaising_matches (i j : Fin 27) :
    tripleRaising (certIndex.symm i) (certIndex.symm j) =
      -(PC3072LocalCertificate.raising i j : ℂ) := by
  rw [← raisingZ_cast, raisingZ_matches, Int.cast_neg]

#print axioms officialRaising_matches
end PC3072OfficialBridge
