import Mathlib.Data.ENNReal.Operations
import SMSFormula.StandardAxiomsGuard

/-!
# Cancelling a finite positive `ENNReal` factor

`ENNRealFinitePositiveCancellationCertificate left right` holds a mass that is neither `0` nor
`⊤` together with `left * mass = right * mass`; its `eq` gives `left = right`.  The rational and
the explicit-form real congruence stacks both use it, so it lives in this light module and the
explicit-form stack does not import the rational `SpecialOrthogonalRealCongruenceHaarScalarCancellation`
for it.  That module re-exports this one.
-/

noncomputable section

open scoped ENNReal

namespace PositiveDefiniteIntegralLattice

/-- The fixed-type data needed to cancel one finite positive `ENNReal` mass. -/
structure ENNRealFinitePositiveCancellationCertificate
    (left right : ℝ≥0∞) where
  mass : ℝ≥0∞
  mass_ne_zero : mass ≠ 0
  mass_ne_top : mass ≠ ⊤
  mul_mass_eq : left * mass = right * mass

/-- A finite positive common factor cancels in `ENNReal`. -/
theorem ENNRealFinitePositiveCancellationCertificate.eq
    {left right : ℝ≥0∞}
    (c : ENNRealFinitePositiveCancellationCertificate left right) :
    left = right :=
  (ENNReal.mul_left_inj c.mass_ne_zero c.mass_ne_top).mp c.mul_mass_eq

#assert_standard_axioms ENNRealFinitePositiveCancellationCertificate.eq

end PositiveDefiniteIntegralLattice

end
