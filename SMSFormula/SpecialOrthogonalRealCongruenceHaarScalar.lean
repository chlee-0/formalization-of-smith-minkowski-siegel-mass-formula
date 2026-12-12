import SMSFormula.MeasureMapTransport
import SMSFormula.SpecialOrthogonalRealCongruenceAmbientSourceDensity
import SMSFormula.SpecialOrthogonalRealCongruenceOverlapGroupTransport

/-!
# The real congruence Haar scalar

This module keeps the import path of the real congruence Haar scalar route.
The Haar scalar formula is derived from the explicit form congruence formula in
`SMSFormula.SpecialOrthogonalRealCongruenceHaarScalarFromForm`.

The subset-valued recovery theorem
`PositiveDefiniteIntegralLattice.measure_preimage_eq_measure_of_map_eq_native_restrict`
does not mention a quadratic form.  It is declared in the light module
`SMSFormula.MeasureMapTransport`, which this module imports, so importers of this module see
the same name.
-/
