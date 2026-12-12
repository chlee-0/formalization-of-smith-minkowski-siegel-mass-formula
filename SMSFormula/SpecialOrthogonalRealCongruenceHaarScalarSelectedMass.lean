import SMSFormula.SpecialOrthogonalRealCongruenceHaarScalarFiniteMass

/-!
# Selected masses for the real congruence comparison
-/

noncomputable section

open MeasureTheory
open scoped Matrix Matrix.Norms.Operator NNReal ENNReal

namespace PositiveDefiniteIntegralLattice

variable {n : ℕ}

local instance realCongruenceHaarScalarSelectedMassGroupMeasurableSpace
    (F : Matrix (Fin n) (Fin n) ℚ) :
    MeasurableSpace
      (specialFormPreservingMatrixSubgroup
        (F.map (algebraMap ℚ ℝ))) :=
  borel _

/-- The selected subset of the exact common group-overlap subtype. -/
def specialFormPreservingRealCongruenceFiniteCommonOverlapSet
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (W : GL (Fin n) ℚ) :
    Set (specialFormPreservingSmoothRealCongruenceChartGroupOverlap
      F hF hdet W) :=
  Subtype.val ⁻¹'
    specialFormPreservingRealCongruenceFiniteCommonSet F hF hdet W

/-- The standard induced overlap mass of the selected common set. -/
def specialFormPreservingRealCongruenceFiniteStandardOverlapMass
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (W : GL (Fin n) ℚ) : ℝ≥0∞ :=
  specialFormPreservingSmoothRealCongruenceStandardGroupOverlapMeasure
      F hF hdet W
    (specialFormPreservingRealCongruenceFiniteCommonOverlapSet F hF hdet W)

/-- The transported induced overlap mass of the selected common set. -/
def specialFormPreservingRealCongruenceFiniteTransportedOverlapMass
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (W : GL (Fin n) ℚ) : ℝ≥0∞ :=
  specialFormPreservingSmoothRealCongruenceTransportedGroupOverlapMeasure
      F hF hdet W
    (specialFormPreservingRealCongruenceFiniteCommonOverlapSet F hF hdet W)

/-- The selected overlap masses retain the reciprocal tangent-basis scalar. -/
theorem specialFormPreservingRealCongruenceFiniteTransportedOverlapMass_eq_smul
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (W : GL (Fin n) ℚ) :
    specialFormPreservingRealCongruenceFiniteTransportedOverlapMass
        F hF hdet W =
      (↑((Real.toNNReal
        |Matrix.skewAdjointRealCongruenceDetScalar F W|)⁻¹) : ℝ≥0∞) *
        specialFormPreservingRealCongruenceFiniteStandardOverlapMass
          F hF hdet W := by
  have h := congrArg (fun m :
      Measure (specialFormPreservingSmoothRealCongruenceChartGroupOverlap
        F hF hdet W) =>
        m (specialFormPreservingRealCongruenceFiniteCommonOverlapSet
          F hF hdet W))
    (specialFormPreservingSmoothRealCongruenceTransportedGroupOverlapMeasure_eq
      F hF hdet W)
  change
    specialFormPreservingRealCongruenceFiniteTransportedOverlapMass F hF hdet W =
      ((Real.toNNReal
        |Matrix.skewAdjointRealCongruenceDetScalar F W|)⁻¹ •
          specialFormPreservingSmoothRealCongruenceStandardGroupOverlapMeasure
            F hF hdet W)
        (specialFormPreservingRealCongruenceFiniteCommonOverlapSet
          F hF hdet W)
    at h
  simpa only [Measure.smul_apply, ENNReal.smul_def,
    specialFormPreservingRealCongruenceFiniteStandardOverlapMass] using h

end PositiveDefiniteIntegralLattice
