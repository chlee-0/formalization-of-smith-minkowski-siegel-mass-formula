import SMSFormula.SpecialOrthogonalAdelicMeasurableWeilMeasureInterface
import SMSFormula.SpecialOrthogonalRationalAdelicDifferentialMeasurableWeilCarrierTransport

/-!
# Lattice realization of measurable Weil measure data

The internally constructed differential ambient and quotient measures define
such a datum on the rational quadratic-space presentation associated with an
integral lattice. This construction retains the differential quotient measure.
-/

noncomputable section

variable {n : ℕ}

open MeasureTheory
open PositiveDefiniteIntegralLattice
open scoped ENNReal

namespace PositiveDefiniteIntegralLattice

/-- The internally constructed differential ambient and quotient measures,
packaged as sound measurable Weil data on the associated rational
quadratic-space presentation. -/
def rationalQuadraticSpaceMatrixFullAdelicDifferentialMeasurableWeilMeasureData
    (L : PositiveDefiniteIntegralLattice n) [Nonempty (Fin n)]
    (inst : Fintype L.ConcreteProperRationalDoubleCosetSet)
    {P : ℝ} (hP : 0 < P) :
    RationalQuadraticSpaceMatrix.SpecialOrthogonalAdelicMeasurableWeilMeasureData
      L.rationalQuadraticSpaceMatrix where
  adelicMeasure :=
    L.rationalQuadraticSpaceMatrixFullAdelicDifferentialMeasure P
  quotientMeasure :=
    L.rationalQuadraticSpaceMatrixFullAdelicLeftQuotientMeasure
      (L.concreteFullAdelicSpecialOrthogonalDifferentialQuotientMeasure P)
  isMeasurableWeilQuotientMeasure :=
    L.rationalQuadraticSpaceMatrixFullAdelicDifferentialQuotientMeasure_isLeftMeasurableWeilQuotientMeasure
      inst hP

end PositiveDefiniteIntegralLattice

end
