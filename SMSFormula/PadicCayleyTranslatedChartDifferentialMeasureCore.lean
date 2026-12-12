import SMSFormula.PadicCayleyCoordinateJacobianDensityENNReal
import SMSFormula.PadicCayleyTargetChartMeasureFullSupport
import SMSFormula.PadicCayleyTranslatedChartTopology
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Corrected measures on full translated p-adic Cayley charts

The reciprocal Cayley Jacobian density weights the source coordinate measure.
The translated Cayley homeomorphism pushes this measure to the target chart.
-/

noncomputable section

open MeasureTheory
open scoped Matrix Matrix.Norms.Operator Topology NNReal ENNReal

namespace Matrix

variable (p : ℕ) [Fact (Nat.Prime p)] (n : ℕ)

local instance padicCayleySourceDifferentialMeasurableSpace
    (F : Matrix (Fin n) (Fin n) ℚ) :
    MeasurableSpace
      (skewAdjointMatricesLieSubalgebra
        (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule :=
  borel _

local instance padicCayleySourceDifferentialBorelSpace
    (F : Matrix (Fin n) (Fin n) ℚ) :
    BorelSpace
      (skewAdjointMatricesLieSubalgebra
        (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule :=
  ⟨rfl⟩

/-- The reciprocal of the Cayley Jacobian scalar on the full exact source
subtype.  This is the correctly oriented differential-form density. -/
def skewAdjointPadicCayleySourceDifferentialDensityENNReal
    (F : Matrix (Fin n) (Fin n) ℚ)
    (X : skewAdjointPadicCayleySource F p) :
    ENNReal :=
  (skewAdjointPadicCayleyCoordinateJacobianDensityENNReal
    p n F X.1)⁻¹

/-- The full-source differential density is measurable. -/
theorem measurable_skewAdjointPadicCayleySourceDifferentialDensityENNReal
    (F : Matrix (Fin n) (Fin n) ℚ) :
    Measurable
      (skewAdjointPadicCayleySourceDifferentialDensityENNReal p n F) :=
  ((measurable_skewAdjointPadicCayleyCoordinateJacobianDensityENNReal
    p n F).comp continuous_subtype_val.measurable).inv

/-- The correctly oriented differential measure on the full exact Cayley
source subtype. -/
def skewAdjointPadicCayleySourceDifferentialSubtypeMeasure
    (F : Matrix (Fin n) (Fin n) ℚ) :
    Measure (skewAdjointPadicCayleySource F p) :=
  (skewAdjointPadicCayleySourceCoordinateSubtypeMeasure p n F).withDensity
    (skewAdjointPadicCayleySourceDifferentialDensityENNReal p n F)

end Matrix

namespace PositiveDefiniteIntegralLattice

open Matrix

variable (p : ℕ) [Fact (Nat.Prime p)] (n : ℕ)

local instance padicCayleyTranslatedDifferentialSourceMeasurableSpace
    (F : Matrix (Fin n) (Fin n) ℚ) :
    MeasurableSpace
      (skewAdjointMatricesLieSubalgebra
        (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule :=
  borel _

local instance padicCayleyTranslatedDifferentialSourceBorelSpace
    (F : Matrix (Fin n) (Fin n) ℚ) :
    BorelSpace
      (skewAdjointMatricesLieSubalgebra
        (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule :=
  ⟨rfl⟩

local instance padicCayleyTranslatedDifferentialSubgroupMeasurableSpace
    (F : Matrix (Fin n) (Fin n) ℚ) :
    MeasurableSpace
      (specialFormPreservingMatrixSubgroup
        (F.map (algebraMap ℚ ℚ_[p]))) :=
  borel _

local instance padicCayleyTranslatedDifferentialSubgroupBorelSpace
    (F : Matrix (Fin n) (Fin n) ℚ) :
    BorelSpace
      (specialFormPreservingMatrixSubgroup
        (F.map (algebraMap ℚ ℚ_[p]))) :=
  ⟨rfl⟩

/-- The corrected differential measure on the translated target chart
centered at `c`. -/
def padicCayleySpecialOrthogonalTranslatedTargetDifferentialMeasure
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.det ≠ 0)
    (c : specialFormPreservingMatrixSubgroup
      (F.map (algebraMap ℚ ℚ_[p]))) :
    Measure (padicCayleySpecialOrthogonalTranslatedTarget F p c) :=
  Measure.map
    (skewAdjointPadicCayleyTranslatedHomeomorph F p hF c)
    (Matrix.skewAdjointPadicCayleySourceDifferentialSubtypeMeasure
      p n F)

/-- Inverse chart transport recovers the corrected full-source differential
measure. -/
theorem
    map_padicCayleySpecialOrthogonalTranslatedTargetDifferentialMeasure_chart_symm
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.det ≠ 0)
    (c : specialFormPreservingMatrixSubgroup
      (F.map (algebraMap ℚ ℚ_[p]))) :
    Measure.map
        (skewAdjointPadicCayleyTranslatedHomeomorph F p hF c).symm
        (padicCayleySpecialOrthogonalTranslatedTargetDifferentialMeasure
          p n F hF c) =
      Matrix.skewAdjointPadicCayleySourceDifferentialSubtypeMeasure
        p n F := by
  rw [padicCayleySpecialOrthogonalTranslatedTargetDifferentialMeasure]
  exact MeasurableEquiv.map_map_symm
    (skewAdjointPadicCayleyTranslatedHomeomorph
      F p hF c).symm.toMeasurableEquiv

end PositiveDefiniteIntegralLattice
