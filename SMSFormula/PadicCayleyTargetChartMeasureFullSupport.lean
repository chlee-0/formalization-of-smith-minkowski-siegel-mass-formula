import SMSFormula.PadicCayleyDomainOpenness
import SMSFormula.SkewAdjointPadicMeasure
import Mathlib.MeasureTheory.Measure.Support

/-!
# Coordinate measure on the p-adic Cayley source

Pulling back the additive Haar coordinate measure to the open Cayley source
gives a measure positive on every nonempty open set. Pushing it through the
inclusion recovers the ambient measure restricted to the source.
-/

noncomputable section

open MeasureTheory
open scoped Matrix Matrix.Norms.Operator NNReal ENNReal

namespace Matrix

variable (p : ℕ) [Fact (Nat.Prime p)] (n : ℕ)

local instance padicCayleyChartFullSupportSourceMeasurableSpace
    (F : Matrix (Fin n) (Fin n) ℚ) :
    MeasurableSpace
      (skewAdjointMatricesLieSubalgebra
        (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule :=
  borel _

local instance padicCayleyChartFullSupportSourceBorelSpace
    (F : Matrix (Fin n) (Fin n) ℚ) :
    BorelSpace
      (skewAdjointMatricesLieSubalgebra
        (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule :=
  ⟨rfl⟩

local instance padicCayleyChartFullSupportGroupMeasurableSpace
    (F : Matrix (Fin n) (Fin n) ℚ) :
    MeasurableSpace
      (specialOrthogonalMatrixSet (F.map (algebraMap ℚ ℚ_[p]))) :=
  borel _

local instance padicCayleyChartFullSupportGroupBorelSpace
    (F : Matrix (Fin n) (Fin n) ℚ) :
    BorelSpace
      (specialOrthogonalMatrixSet (F.map (algebraMap ℚ ℚ_[p]))) :=
  ⟨rfl⟩

/-- The normalized additive coordinate measure, transported to the exact
Cayley source subtype along its canonical inclusion. -/
def skewAdjointPadicCayleySourceCoordinateSubtypeMeasure
    (F : Matrix (Fin n) (Fin n) ℚ) :
    Measure (skewAdjointPadicCayleySource F p) :=
  Measure.comap Subtype.val (skewAdjointPadicCoordinateMeasure F p)

/-- Pushing the source-subtype coordinate measure through its inclusion gives
the ambient coordinate measure restricted to the Cayley source. -/
theorem map_skewAdjointPadicCayleySourceCoordinateSubtypeMeasure
    (F : Matrix (Fin n) (Fin n) ℚ) :
    Measure.map Subtype.val
        (skewAdjointPadicCayleySourceCoordinateSubtypeMeasure p n F) =
      (skewAdjointPadicCoordinateMeasure F p).restrict
        (skewAdjointPadicCayleySource F p) := by
  rw [skewAdjointPadicCayleySourceCoordinateSubtypeMeasure]
  exact map_comap_subtype_coe
    (isOpen_skewAdjointPadicCayleySource F p).measurableSet _

/-- The exact source-subtype coordinate measure is positive on every nonempty
open set. -/
theorem
    skewAdjointPadicCayleySourceCoordinateSubtypeMeasure_isOpenPosMeasure
    (F : Matrix (Fin n) (Fin n) ℚ) :
    Measure.IsOpenPosMeasure
      (skewAdjointPadicCayleySourceCoordinateSubtypeMeasure p n F) := by
  let μ := skewAdjointPadicCoordinateMeasure F p
  letI : Measure.IsAddHaarMeasure μ :=
    skewAdjointPadicCoordinateMeasure_isAddHaarMeasure F p
  rw [skewAdjointPadicCayleySourceCoordinateSubtypeMeasure]
  exact Measure.IsOpenPosMeasure.comap μ
    (isOpen_skewAdjointPadicCayleySource F p).isOpenEmbedding_subtypeVal

end Matrix
