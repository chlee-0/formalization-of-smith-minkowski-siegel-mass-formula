import SMSFormula.PadicCayleyTranslatedChartDifferentialMeasure

/-!
# Right-chart transport of corrected p-adic differentials

This small opaque layer transports the corrected source-overlap differential
measure through the reordered right translated Cayley chart.
-/

noncomputable section

open MeasureTheory
open scoped Matrix Matrix.Norms.Operator Topology NNReal ENNReal

namespace PositiveDefiniteIntegralLattice

open Matrix

variable (p : ℕ) [Fact (Nat.Prime p)] (n : ℕ)

local instance padicCayleyTranslatedDifferentialRightSourceMeasurableSpace
    (F : Matrix (Fin n) (Fin n) ℚ) :
    MeasurableSpace
      (skewAdjointMatricesLieSubalgebra
        (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule :=
  borel _

local instance padicCayleyTranslatedDifferentialRightSourceBorelSpace
    (F : Matrix (Fin n) (Fin n) ℚ) :
    BorelSpace
      (skewAdjointMatricesLieSubalgebra
        (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule :=
  ⟨rfl⟩

local instance padicCayleyTranslatedDifferentialRightSubgroupMeasurableSpace
    (F : Matrix (Fin n) (Fin n) ℚ) :
    MeasurableSpace
      (specialFormPreservingMatrixSubgroup
        (F.map (algebraMap ℚ ℚ_[p]))) :=
  borel _

local instance padicCayleyTranslatedDifferentialRightSubgroupBorelSpace
    (F : Matrix (Fin n) (Fin n) ℚ) :
    BorelSpace
      (specialFormPreservingMatrixSubgroup
        (F.map (algebraMap ℚ ℚ_[p]))) :=
  ⟨rfl⟩

/-- The corrected source-overlap differential measure transports through the
`d` chart to its reordered common-target restriction. -/
theorem
    map_skewAdjointPadicCayleyTranslatedSourceOverlapDifferentialMeasure_right
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.det ≠ 0)
    (c d : specialFormPreservingMatrixSubgroup
      (F.map (algebraMap ℚ ℚ_[p]))) :
    Measure.map
        (skewAdjointPadicCayleyTranslatedSourceTargetOverlapHomeomorphFromRight
          p n F hF c d)
        (skewAdjointPadicCayleyTranslatedSourceOverlapDifferentialMeasure
          p n F hF d c) =
      padicCayleySpecialOrthogonalTranslatedTargetOverlapDifferentialMeasureFromRight
        p n F hF c d := by
  rw [skewAdjointPadicCayleyTranslatedSourceOverlapDifferentialMeasure_eq_comap,
    padicCayleySpecialOrthogonalTranslatedTargetOverlapDifferentialMeasureFromRight,
    padicCayleySpecialOrthogonalTranslatedTargetDifferentialMeasure]
  exact map_comap_eq_comap_map_of_measurableEquiv
    (skewAdjointPadicCayleyTranslatedSourceTargetOverlapHomeomorphFromRight
      p n F hF c d).toMeasurableEquiv
    (skewAdjointPadicCayleyTranslatedHomeomorph F p hF d).toMeasurableEquiv
    (MeasurableEmbedding.subtype_coe
      (isOpen_skewAdjointPadicCayleyTranslatedSourceOverlapSet
        F p hF d c).measurableSet)
    (measurableEmbedding_padicCayleySpecialOrthogonalTranslatedTargetOverlapToRight
      p n F c d)
    (fun _ => rfl) _

end PositiveDefiniteIntegralLattice
