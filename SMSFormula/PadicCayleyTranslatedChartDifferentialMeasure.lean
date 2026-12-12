import SMSFormula.PadicCayleyTranslatedChartDifferentialMeasureCore
import SMSFormula.PadicCayleyTranslatedChartOverlapForwardWeightedSubtype

/-!
# Overlap restrictions of corrected p-adic chart differentials

The source and target overlap measures are pullbacks of the corrected
full-chart measures. Mapping the target overlap measure into either chart
recovers the restriction to that overlap.
-/

noncomputable section

open MeasureTheory
open scoped Matrix Matrix.Norms.Operator Topology NNReal ENNReal

namespace PositiveDefiniteIntegralLattice

open Matrix

variable (p : ℕ) [Fact (Nat.Prime p)] (n : ℕ)

attribute [local instance] padicCayleyTranslatedDifferentialSourceMeasurableSpace
attribute [local instance] padicCayleyTranslatedDifferentialSourceBorelSpace
attribute [local instance] padicCayleyTranslatedDifferentialSubgroupMeasurableSpace
attribute [local instance] padicCayleyTranslatedDifferentialSubgroupBorelSpace

/-- Restricting the corrected full-source measure to an exact translated
source overlap gives the already constructed overlap differential measure. -/
theorem
    skewAdjointPadicCayleyTranslatedSourceOverlapDifferentialMeasure_eq_comap
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.det ≠ 0)
    (c d : specialFormPreservingMatrixSubgroup
      (F.map (algebraMap ℚ ℚ_[p]))) :
    skewAdjointPadicCayleyTranslatedSourceOverlapDifferentialMeasure
        p n F hF c d =
      Measure.comap Subtype.val
        (Matrix.skewAdjointPadicCayleySourceDifferentialSubtypeMeasure
          p n F) := by
  rw [
    Matrix.skewAdjointPadicCayleySourceDifferentialSubtypeMeasure,
    comap_subtype_withDensity
      (isOpen_skewAdjointPadicCayleyTranslatedSourceOverlapSet
        F p hF c d).measurableSet]
  rfl

/-- The restriction of the corrected `c`-chart differential measure to the
common target overlap. -/
def
    padicCayleySpecialOrthogonalTranslatedTargetOverlapDifferentialMeasureFromLeft
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.det ≠ 0)
    (c d : specialFormPreservingMatrixSubgroup
      (F.map (algebraMap ℚ ℚ_[p]))) :
    Measure (padicCayleySpecialOrthogonalTranslatedTargetOverlap F p c d) :=
  Measure.comap
    (padicCayleySpecialOrthogonalTranslatedTargetOverlapToLeft
      p n F c d)
    (padicCayleySpecialOrthogonalTranslatedTargetDifferentialMeasure
      p n F hF c)

/-- The restriction of the corrected `d`-chart differential measure to the
common target overlap. -/
def
    padicCayleySpecialOrthogonalTranslatedTargetOverlapDifferentialMeasureFromRight
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.det ≠ 0)
    (c d : specialFormPreservingMatrixSubgroup
      (F.map (algebraMap ℚ ℚ_[p]))) :
    Measure (padicCayleySpecialOrthogonalTranslatedTargetOverlap F p c d) :=
  Measure.comap
    (padicCayleySpecialOrthogonalTranslatedTargetOverlapToRight
      p n F c d)
    (padicCayleySpecialOrthogonalTranslatedTargetDifferentialMeasure
      p n F hF d)

/-- Including the common target overlap into the `c` chart identifies its
corrected differential restriction setwise. -/
theorem
    map_padicCayleySpecialOrthogonalTranslatedTargetOverlapDifferentialMeasureFromLeft
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.det ≠ 0)
    (c d : specialFormPreservingMatrixSubgroup
      (F.map (algebraMap ℚ ℚ_[p]))) :
    Measure.map
        (padicCayleySpecialOrthogonalTranslatedTargetOverlapToLeft
          p n F c d)
        (padicCayleySpecialOrthogonalTranslatedTargetOverlapDifferentialMeasureFromLeft
          p n F hF c d) =
      (padicCayleySpecialOrthogonalTranslatedTargetDifferentialMeasure
        p n F hF c).restrict
        (padicCayleySpecialOrthogonalTranslatedTargetOverlapWithinLeft
          p n F c d) := by
  rw [
    padicCayleySpecialOrthogonalTranslatedTargetOverlapDifferentialMeasureFromLeft,
    (measurableEmbedding_padicCayleySpecialOrthogonalTranslatedTargetOverlapToLeft
      p n F c d).map_comap,
    range_padicCayleySpecialOrthogonalTranslatedTargetOverlapToLeft]

/-- Including the common target overlap into the `d` chart identifies its
corrected differential restriction setwise. -/
theorem
    map_padicCayleySpecialOrthogonalTranslatedTargetOverlapDifferentialMeasureFromRight
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.det ≠ 0)
    (c d : specialFormPreservingMatrixSubgroup
      (F.map (algebraMap ℚ ℚ_[p]))) :
    Measure.map
        (padicCayleySpecialOrthogonalTranslatedTargetOverlapToRight
          p n F c d)
        (padicCayleySpecialOrthogonalTranslatedTargetOverlapDifferentialMeasureFromRight
          p n F hF c d) =
      (padicCayleySpecialOrthogonalTranslatedTargetDifferentialMeasure
        p n F hF d).restrict
        (padicCayleySpecialOrthogonalTranslatedTargetOverlapWithinRight
          p n F c d) := by
  rw [
    padicCayleySpecialOrthogonalTranslatedTargetOverlapDifferentialMeasureFromRight,
    (measurableEmbedding_padicCayleySpecialOrthogonalTranslatedTargetOverlapToRight
      p n F c d).map_comap,
    range_padicCayleySpecialOrthogonalTranslatedTargetOverlapToRight]

end PositiveDefiniteIntegralLattice
