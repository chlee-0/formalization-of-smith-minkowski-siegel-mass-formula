import SMSFormula.SpecialOrthogonalRealCongruenceHaarScalar

/-!
# A finite positive common mass for real congruence charts
-/

noncomputable section

open MeasureTheory
open scoped Matrix Matrix.Norms.Operator NNReal ENNReal

namespace PositiveDefiniteIntegralLattice

variable {n : ℕ}

local instance realCongruenceHaarScalarFiniteMassGroupMeasurableSpace
    (F : Matrix (Fin n) (Fin n) ℚ) :
    MeasurableSpace
      (specialFormPreservingMatrixSubgroup
        (F.map (algebraMap ℚ ℝ))) :=
  borel _

local instance realCongruenceHaarScalarFiniteMassGroupBorelSpace
    (F : Matrix (Fin n) (Fin n) ℚ) :
    BorelSpace
      (specialFormPreservingMatrixSubgroup
        (F.map (algebraMap ℚ ℝ))) :=
  ⟨rfl⟩

/-- A target-group neighborhood of identity with finite differential mass. -/
def specialFormPreservingRealCongruenceFiniteNeighborhood
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (W : GL (Fin n) ℚ) :
    Set (specialFormPreservingMatrixSubgroup
      ((Matrix.skewAdjointCongruenceForm F W).map
        (algebraMap ℚ ℝ))) :=
  let F' := Matrix.skewAdjointCongruenceForm F W
  let hF' := skewAdjointCongruenceForm_isSymm F hF W
  let hdet' := skewAdjointCongruenceForm_det_ne_zero F hdet W
  let ν := specialFormPreservingSmoothRealDifferentialMeasure F' hF' hdet'
  letI : IsLocallyFiniteMeasure ν :=
    specialFormPreservingSmoothRealDifferentialMeasure_isLocallyFinite
      F' hF' hdet'
  Classical.choose (ν.exists_isOpen_measure_lt_top (1 : _))

/-- The selected finite common-open subset. -/
def specialFormPreservingRealCongruenceFiniteCommonSet
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (W : GL (Fin n) ℚ) :
    Set (specialFormPreservingMatrixSubgroup
      ((Matrix.skewAdjointCongruenceForm F W).map
        (algebraMap ℚ ℝ))) :=
  specialFormPreservingRealCongruenceFiniteNeighborhood F hF hdet W ∩
    specialFormPreservingSmoothRealCongruenceChartGroupOverlapSet
      F hF hdet W

end PositiveDefiniteIntegralLattice
