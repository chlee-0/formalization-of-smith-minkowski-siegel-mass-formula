import SMSFormula.PadicCayleyTranslatedChartDifferentialMeasure

/-!
# Left-chart transport of corrected p-adic differentials

This small opaque layer transports the corrected source-overlap differential
measure through the left translated Cayley chart.
-/

noncomputable section

open MeasureTheory
open scoped Matrix Matrix.Norms.Operator Topology NNReal ENNReal

namespace PositiveDefiniteIntegralLattice

open Matrix

variable (p : ℕ) [Fact (Nat.Prime p)] (n : ℕ)

local instance padicCayleyTranslatedDifferentialLeftSourceMeasurableSpace
    (F : Matrix (Fin n) (Fin n) ℚ) :
    MeasurableSpace
      (skewAdjointMatricesLieSubalgebra
        (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule :=
  borel _

local instance padicCayleyTranslatedDifferentialLeftSourceBorelSpace
    (F : Matrix (Fin n) (Fin n) ℚ) :
    BorelSpace
      (skewAdjointMatricesLieSubalgebra
        (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule :=
  ⟨rfl⟩

local instance padicCayleyTranslatedDifferentialLeftSubgroupMeasurableSpace
    (F : Matrix (Fin n) (Fin n) ℚ) :
    MeasurableSpace
      (specialFormPreservingMatrixSubgroup
        (F.map (algebraMap ℚ ℚ_[p]))) :=
  borel _

local instance padicCayleyTranslatedDifferentialLeftSubgroupBorelSpace
    (F : Matrix (Fin n) (Fin n) ℚ) :
    BorelSpace
      (specialFormPreservingMatrixSubgroup
        (F.map (algebraMap ℚ ℚ_[p]))) :=
  ⟨rfl⟩

/-- The corrected source-overlap differential measure transports through the
`c` chart to its common-target restriction. -/
theorem
    map_skewAdjointPadicCayleyTranslatedSourceOverlapDifferentialMeasure_left
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.det ≠ 0)
    (c d : specialFormPreservingMatrixSubgroup
      (F.map (algebraMap ℚ ℚ_[p]))) :
    Measure.map
        (skewAdjointPadicCayleyTranslatedSourceTargetOverlapHomeomorph
          F p hF c d)
        (skewAdjointPadicCayleyTranslatedSourceOverlapDifferentialMeasure
          p n F hF c d) =
      padicCayleySpecialOrthogonalTranslatedTargetOverlapDifferentialMeasureFromLeft
        p n F hF c d := by
  rw [skewAdjointPadicCayleyTranslatedSourceOverlapDifferentialMeasure_eq_comap,
    padicCayleySpecialOrthogonalTranslatedTargetOverlapDifferentialMeasureFromLeft,
    padicCayleySpecialOrthogonalTranslatedTargetDifferentialMeasure]
  exact map_comap_eq_comap_map_of_measurableEquiv
    (skewAdjointPadicCayleyTranslatedSourceTargetOverlapHomeomorph F p hF c d).toMeasurableEquiv
    (skewAdjointPadicCayleyTranslatedHomeomorph F p hF c).toMeasurableEquiv
    (MeasurableEmbedding.subtype_coe
      (isOpen_skewAdjointPadicCayleyTranslatedSourceOverlapSet
        F p hF c d).measurableSet)
    (measurableEmbedding_padicCayleySpecialOrthogonalTranslatedTargetOverlapToLeft
      p n F c d)
    (fun _ => rfl) _

end PositiveDefiniteIntegralLattice
