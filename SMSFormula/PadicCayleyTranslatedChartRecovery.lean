import SMSFormula.PadicCayleyTranslatedChartAmbientDifferential

/-!
# Recovery of arbitrary corrected p-adic translated-chart differentials

The corrected p-adic atlas sum recovers not only the countably selected chart
measures, but the ambient differential measure induced by every translated
Cayley chart.  The proof uses only the established ambient overlap
compatibility, containment of each atlas piece in its assigned chart, and
countable restriction algebra.

The literal translated-target subtype pullback is then recovered from this
ambient restriction equality.  No sigma-finiteness, group invariance, or
stabilizer volume is introduced here.
-/

noncomputable section

open MeasureTheory
open scoped Matrix Matrix.Norms.Operator Topology NNReal ENNReal

namespace PositiveDefiniteIntegralLattice

open Matrix

variable (p : ℕ) [Fact (Nat.Prime p)] (n : ℕ)

local instance padicCayleyTranslatedRecoveryGroupMeasurableSpace
    (F : Matrix (Fin n) (Fin n) ℚ) :
    MeasurableSpace
      (specialFormPreservingMatrixSubgroup
        (F.map (algebraMap ℚ ℚ_[p]))) :=
  borel _

local instance padicCayleyTranslatedRecoveryGroupBorelSpace
    (F : Matrix (Fin n) (Fin n) ℚ) :
    BorelSpace
      (specialFormPreservingMatrixSubgroup
        (F.map (algebraMap ℚ ℚ_[p]))) :=
  ⟨rfl⟩

/-- Inside any translated Cayley target, every disjoint atlas contribution is
the ambient corrected measure of that chart restricted to the contribution's
atlas piece. -/
theorem
    restrict_padicCayleySpecialOrthogonalChartCoverPieceDifferentialMeasure_translatedTarget
    (F : Matrix (Fin n) (Fin n) ℚ) (hFsymm : F.IsSymm)
    (hF : F.det ≠ 0) (k : ℕ)
    (c : specialFormPreservingMatrixSubgroup
      (F.map (algebraMap ℚ ℚ_[p]))) :
    (padicCayleySpecialOrthogonalChartCoverPieceDifferentialMeasure
      p n F hF k).restrict
        (padicCayleySpecialOrthogonalTranslatedTarget F p c) =
      (padicCayleySpecialOrthogonalTranslatedAmbientDifferentialMeasure
        p n F hF c).restrict
        (padicCayleySpecialOrthogonalChartCoverPiece F p k) := by
  let g := padicCayleySpecialOrthogonalChartCoverCenter F p k
  have hU := (isOpen_padicCayleySpecialOrthogonalTranslatedTarget F p c).measurableSet
  rw [padicCayleySpecialOrthogonalChartCoverPieceDifferentialMeasure_eq_restrict_ambient,
    Measure.restrict_comm hU,
    restrict_padicCayleySpecialOrthogonalTranslatedAmbientDifferentialMeasure_overlap
      p n F hFsymm hF g c,
    Measure.restrict_restrict_of_subset
      (padicCayleySpecialOrthogonalChartCoverPiece_subset_target F p k)]

/-- The corrected p-adic atlas sum restricts to every translated Cayley
target as the corrected ambient differential measure induced by that chart. -/
theorem
    restrict_padicCayleySpecialOrthogonalDifferentialMeasure_translatedTarget
    (F : Matrix (Fin n) (Fin n) ℚ) (hFsymm : F.IsSymm)
    (hF : F.det ≠ 0)
    (c : specialFormPreservingMatrixSubgroup
      (F.map (algebraMap ℚ ℚ_[p]))) :
    (padicCayleySpecialOrthogonalDifferentialMeasure
      p n F hF).restrict
        (padicCayleySpecialOrthogonalTranslatedTarget F p c) =
      padicCayleySpecialOrthogonalTranslatedAmbientDifferentialMeasure
        p n F hF c := by
  rw [padicCayleySpecialOrthogonalDifferentialMeasure, Measure.restrict_sum_of_countable]
  rw [funext fun k =>
    restrict_padicCayleySpecialOrthogonalChartCoverPieceDifferentialMeasure_translatedTarget
      p n F hFsymm hF k c]
  exact (measure_eq_sum_restrict_of_disjoint_iUnion_eq_univ
    (padicCayleySpecialOrthogonalTranslatedAmbientDifferentialMeasure p n F hF c)
    (padicCayleySpecialOrthogonalChartCoverPiece F p)
    (measurableSet_padicCayleySpecialOrthogonalChartCoverPiece F p)
    (pairwiseDisjoint_padicCayleySpecialOrthogonalChartCoverPiece F p)
    (iUnion_padicCayleySpecialOrthogonalChartCoverPiece F p)).symm

/-- Pulling the corrected p-adic atlas sum back through the literal inclusion
of any translated Cayley target recovers that target's corrected
differential measure. -/
theorem
    comap_padicCayleySpecialOrthogonalDifferentialMeasure_translatedTarget
    (F : Matrix (Fin n) (Fin n) ℚ) (hFsymm : F.IsSymm)
    (hF : F.det ≠ 0)
    (c : specialFormPreservingMatrixSubgroup
      (F.map (algebraMap ℚ ℚ_[p]))) :
    Measure.comap Subtype.val
        (padicCayleySpecialOrthogonalDifferentialMeasure p n F hF) =
      padicCayleySpecialOrthogonalTranslatedTargetDifferentialMeasure
        p n F hF c := by
  have hU := (isOpen_padicCayleySpecialOrthogonalTranslatedTarget F p c).measurableSet
  apply (MeasurableEmbedding.subtype_coe hU).map_injective
  rw [map_comap_subtype_coe hU,
    restrict_padicCayleySpecialOrthogonalDifferentialMeasure_translatedTarget p n F hFsymm hF c]
  rfl

end PositiveDefiniteIntegralLattice
