import SMSFormula.SpecialOrthogonalRealCongruenceChart

/-!
# Overlap of transported and standard real congruence charts

For `F' = Wᵀ F W`, this module compares the transported cross-form chart on
`SO(F')(ℝ)` with the independently selected identity chart for `F'`. It
defines their exact same-point group overlap, both coordinate images, and the
transition homeomorphism between those images.

All commutation statements are pointwise. No equality of functions between
nested dependent subtypes is packaged.
-/

noncomputable section

open MeasureTheory
open scoped Matrix Matrix.Norms.Operator ContDiff

namespace PositiveDefiniteIntegralLattice

variable {n : ℕ}

local instance realCongruenceOverlapGroupMeasurableSpace
    (F : Matrix (Fin n) (Fin n) ℚ) :
    MeasurableSpace
      (specialFormPreservingMatrixSubgroup
        (F.map (algebraMap ℚ ℝ))) :=
  borel _

local instance realCongruenceOverlapGroupBorelSpace
    (F : Matrix (Fin n) (Fin n) ℚ) :
    BorelSpace
      (specialFormPreservingMatrixSubgroup
        (F.map (algebraMap ℚ ℝ))) :=
  ⟨rfl⟩

local instance realCongruenceOverlapTangentMeasurableSpace
    (F : Matrix (Fin n) (Fin n) ℚ) :
    MeasurableSpace
      (skewAdjointMatricesLieSubalgebra
        (F.map (algebraMap ℚ ℝ))).toSubmodule :=
  borel _

local instance realCongruenceOverlapTangentBorelSpace
    (F : Matrix (Fin n) (Fin n) ℚ) :
    BorelSpace
      (skewAdjointMatricesLieSubalgebra
        (F.map (algebraMap ℚ ℝ))).toSubmodule :=
  ⟨rfl⟩

/-- The exact same-point intersection of the transported chart source and
the independently selected target-form identity chart source. -/
def specialFormPreservingSmoothRealCongruenceChartGroupOverlapSet
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (W : GL (Fin n) ℚ) :
    Set (specialFormPreservingMatrixSubgroup
      ((Matrix.skewAdjointCongruenceForm F W).map
        (algebraMap ℚ ℝ))) :=
  specialFormPreservingSmoothRealCongruenceChartSourceSet F hF hdet W ∩
    (specialFormPreservingSmoothRealIdentityChart
      (Matrix.skewAdjointCongruenceForm F W)
      (skewAdjointCongruenceForm_isSymm F hF W)
      (skewAdjointCongruenceForm_det_ne_zero F hdet W)).source

/-- The common group-overlap subtype. -/
abbrev specialFormPreservingSmoothRealCongruenceChartGroupOverlap
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (W : GL (Fin n) ℚ) :=
  specialFormPreservingSmoothRealCongruenceChartGroupOverlapSet F hF hdet W

/-- Transported coordinates whose represented target-group point also lies in
the independently selected target-form identity chart. -/
def specialFormPreservingSmoothRealCongruenceChartTransportedCoordinateOverlapSet
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (W : GL (Fin n) ℚ) :
    Set (specialFormPreservingSmoothRealCongruenceChartTarget
      F hF hdet W) :=
  (fun y =>
    ((specialFormPreservingSmoothRealCongruenceChartHomeomorph
      F hF hdet W).symm y).1) ⁻¹'
    (specialFormPreservingSmoothRealIdentityChart
      (Matrix.skewAdjointCongruenceForm F W)
      (skewAdjointCongruenceForm_isSymm F hF W)
      (skewAdjointCongruenceForm_det_ne_zero F hdet W)).source

/-- The ambient target-form identity coordinate of a transported coordinate.
On the exact overlap this lies in the target of the target chart. -/
def specialFormPreservingSmoothRealCongruenceChartAmbientTransition
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (W : GL (Fin n) ℚ)
    (y : specialFormPreservingSmoothRealCongruenceChartTarget F hF hdet W) :
    (skewAdjointMatricesLieSubalgebra
      ((Matrix.skewAdjointCongruenceForm F W).map
        (algebraMap ℚ ℝ))).toSubmodule :=
  specialFormPreservingSmoothRealIdentityChart
    (Matrix.skewAdjointCongruenceForm F W)
    (skewAdjointCongruenceForm_isSymm F hF W)
    (skewAdjointCongruenceForm_det_ne_zero F hdet W)
    ((specialFormPreservingSmoothRealCongruenceChartHomeomorph
      F hF hdet W).symm y).1

/-- On the exact overlap, the ambient transition belongs to the target
of the target identity chart. -/
theorem specialFormPreservingSmoothRealCongruenceChartAmbientTransition_mem_target
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (W : GL (Fin n) ℚ)
    (y : specialFormPreservingSmoothRealCongruenceChartTarget F hF hdet W)
    (hy :
      y ∈ specialFormPreservingSmoothRealCongruenceChartTransportedCoordinateOverlapSet
        F hF hdet W) :
    specialFormPreservingSmoothRealCongruenceChartAmbientTransition
        F hF hdet W y ∈
      (specialFormPreservingSmoothRealIdentityChart
        (Matrix.skewAdjointCongruenceForm F W)
        (skewAdjointCongruenceForm_isSymm F hF W)
        (skewAdjointCongruenceForm_det_ne_zero F hdet W)).target :=
  (specialFormPreservingSmoothRealIdentityChart
    (Matrix.skewAdjointCongruenceForm F W)
    (skewAdjointCongruenceForm_isSymm F hF W)
    (skewAdjointCongruenceForm_det_ne_zero F hdet W)).map_source hy

/-- The ambient transition and transported coordinate represent the same
target-group point, pointwise on the exact overlap. -/
theorem specialFormPreservingSmoothRealCongruenceChartAmbientTransition_samePoint
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (W : GL (Fin n) ℚ)
    (y : specialFormPreservingSmoothRealCongruenceChartTarget F hF hdet W)
    (hy :
      y ∈ specialFormPreservingSmoothRealCongruenceChartTransportedCoordinateOverlapSet
        F hF hdet W) :
    (specialFormPreservingSmoothRealIdentityChart
      (Matrix.skewAdjointCongruenceForm F W)
      (skewAdjointCongruenceForm_isSymm F hF W)
      (skewAdjointCongruenceForm_det_ne_zero F hdet W)).symm
        (specialFormPreservingSmoothRealCongruenceChartAmbientTransition
          F hF hdet W y) =
      ((specialFormPreservingSmoothRealCongruenceChartHomeomorph
        F hF hdet W).symm y).1 := by
  exact
    (specialFormPreservingSmoothRealIdentityChart
      (Matrix.skewAdjointCongruenceForm F W)
      (skewAdjointCongruenceForm_isSymm F hF W)
      (skewAdjointCongruenceForm_det_ne_zero F hdet W)).left_inv hy

end PositiveDefiniteIntegralLattice
