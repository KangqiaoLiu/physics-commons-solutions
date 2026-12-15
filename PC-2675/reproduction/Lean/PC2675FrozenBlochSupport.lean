import PC2675BlochLaw
import PC2675NarrowAmoeba

open MeasureTheory

namespace PC002675
/-- Exact support relation with the original, unnormalized two winding integrals. -/
theorem frozen_amoeba_eq_blochLaw_support :
    amoebaSpectrum = (PC2675Zero.blochLaw : Measure ℂ).support := by
  change PC2675Narrow.amoebaSpectrum = _
  rw [PC2675Narrow.amoeba_eq_blochRectangle, PC2675Zero.blochLaw_support]
  rfl

#print axioms frozen_amoeba_eq_blochLaw_support
end PC002675
