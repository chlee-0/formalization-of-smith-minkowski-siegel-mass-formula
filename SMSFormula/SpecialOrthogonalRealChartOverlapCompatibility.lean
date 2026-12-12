import SMSFormula.SpecialOrthogonalRealChartMeasure
import SMSFormula.MeasureMapTransport

/-!
# Compatibility of differential measures on real chart overlaps

This module proves the real nonlinear change-of-variables compatibility for the
chart measures of `SpecialOrthogonalRealChartMeasure`. It keeps every
comparison on the exact overlap subtypes and uses the ambient transition
`MeasurePreserving` theorem.

The result is local. This file does not construct a measure on the full
real special orthogonal group or compare it with a reference Haar measure.
-/

noncomputable section

open MeasureTheory
open scoped Matrix.Norms.Operator ContDiff ENNReal

namespace PositiveDefiniteIntegralLattice

variable {n : ℕ}

local instance realOverlapGroupMeasurableSpace
    (F : Matrix (Fin n) (Fin n) ℚ) :
    MeasurableSpace
      (specialFormPreservingMatrixSubgroup (F.map (algebraMap ℚ ℝ))) :=
  borel _

local instance realOverlapGroupBorelSpace
    (F : Matrix (Fin n) (Fin n) ℚ) :
    BorelSpace
      (specialFormPreservingMatrixSubgroup (F.map (algebraMap ℚ ℝ))) :=
  ⟨rfl⟩

local instance realOverlapModelMeasurableSpace
    (F : Matrix (Fin n) (Fin n) ℚ) :
    MeasurableSpace
      (skewAdjointMatricesLieSubalgebra
        (F.map (algebraMap ℚ ℝ))).toSubmodule :=
  borel _

local instance realOverlapModelBorelSpace
    (F : Matrix (Fin n) (Fin n) ℚ) :
    BorelSpace
      (skewAdjointMatricesLieSubalgebra
        (F.map (algebraMap ℚ ℝ))).toSubmodule :=
  ⟨rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- The exact real overlap transition pushes the left coordinate measure
weighted by its absolute Jacobian to the right coordinate measure. -/
theorem map_specialFormPreservingSmoothRealChartSourceOverlapCoordinateImageMeasureFromLeft_withJacobian
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (g h : specialFormPreservingMatrixSubgroup (F.map (algebraMap ℚ ℝ))) :
    Measure.map
        (specialFormPreservingSmoothRealChartSourceOverlapCoordinateHomeomorph
          F hF hdet g h)
        ((specialFormPreservingSmoothRealChartSourceOverlapCoordinateImageMeasureFromLeft
          F hF hdet g h).withDensity
          (specialFormPreservingSmoothRealChartSourceOverlapCoordinateTransitionJacobian
            F hF hdet g h)) =
      specialFormPreservingSmoothRealChartSourceOverlapCoordinateImageMeasureFromRight
        F hF hdet g h := by
  let T :=
    specialFormPreservingSmoothRealChartSourceOverlapCoordinateHomeomorph
      F hF hdet g h
  let eL :=
    specialFormPreservingSmoothRealChartSourceOverlapCoordinateImageFromLeftHomeomorphSource
      F hF hdet g h
  let eR :=
    specialFormPreservingSmoothRealChartSourceOverlapCoordinateImageFromRightHomeomorphTarget
      F hF hdet g h
  let t :=
    (specialFormPreservingSmoothRealChart F hF hdet g).symm.trans
      (specialFormPreservingSmoothRealChart F hF hdet h)
  let μL :=
    specialFormPreservingSmoothRealChartSourceOverlapCoordinateImageMeasureFromLeft
      F hF hdet g h
  let μR :=
    specialFormPreservingSmoothRealChartSourceOverlapCoordinateImageMeasureFromRight
      F hF hdet g h
  let J :=
    specialFormPreservingSmoothRealChartSourceOverlapCoordinateTransitionJacobian
      F hF hdet g h
  calc
    Measure.map T (μL.withDensity J) =
        Measure.map
          (eR.symm ∘ t.toHomeomorphSourceTarget ∘ eL)
          (μL.withDensity J) := by
      apply Measure.map_congr
      filter_upwards [] with y
      apply eR.injective
      change eR (T y) =
        eR (eR.symm (t.toHomeomorphSourceTarget (eL y)))
      rw [eR.apply_symm_apply]
      exact
        specialFormPreservingSmoothRealChartSourceOverlapCoordinateImageHomeomorph_commute
          F hF hdet g h y
    _ = Measure.map eR.symm
          (Measure.map t.toHomeomorphSourceTarget
            (Measure.map eL (μL.withDensity J))) := by
      symm
      rw [Measure.map_map
        t.toHomeomorphSourceTarget.continuous.measurable
        eL.continuous.measurable,
        Measure.map_map
          eR.symm.continuous.measurable
          (t.toHomeomorphSourceTarget.continuous.measurable.comp
            eL.continuous.measurable)]
    _ = Measure.map eR.symm
          (Measure.map t.toHomeomorphSourceTarget
            ((Measure.comap Subtype.val
              (Matrix.skewAdjointRealCoordinateDetMeasure F 0)).withDensity
              (specialFormPreservingSmoothRealChartSourceOverlapCoordinateTransitionSourceJacobian
                F hF hdet g h))) := by
      exact congrArg (Measure.map eR.symm)
        (congrArg (Measure.map t.toHomeomorphSourceTarget)
          (map_specialFormPreservingSmoothRealChartSourceOverlapCoordinateImageMeasureFromLeft_withDensity_source
            F hF hdet g h))
    _ = Measure.map eR.symm
          (Measure.comap Subtype.val
            (Matrix.skewAdjointRealCoordinateDetMeasure F 0)) := by
      exact congrArg (Measure.map eR.symm) (by
        simpa [t] using
          map_withDensity_abs_det_fderiv_specialFormPreservingSmoothRealSkewAdjointTransition_sourceTarget
            F hF hdet g h)
    _ = Measure.map eR.symm (Measure.map eR μR) := by
      rw [
        map_specialFormPreservingSmoothRealChartSourceOverlapCoordinateImageMeasureFromRight_target]
    _ = μR := by
      rw [Measure.map_map eR.symm.continuous.measurable
        eR.continuous.measurable]
      simp

/-- The invariant differential density makes the exact real coordinate
transition measure preserving. -/
theorem map_specialFormPreservingSmoothRealChartSourceOverlapCoordinateDensityMeasure
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (g h : specialFormPreservingMatrixSubgroup (F.map (algebraMap ℚ ℝ))) :
    Measure.map
        (specialFormPreservingSmoothRealChartSourceOverlapCoordinateHomeomorph
          F hF hdet g h)
        ((specialFormPreservingSmoothRealChartSourceOverlapCoordinateImageMeasureFromLeft
          F hF hdet g h).withDensity
          (specialFormPreservingSmoothRealChartSourceOverlapCoordinateDensityFromLeft
            F hF hdet g h)) =
      (specialFormPreservingSmoothRealChartSourceOverlapCoordinateImageMeasureFromRight
        F hF hdet g h).withDensity
        (specialFormPreservingSmoothRealChartSourceOverlapCoordinateDensityFromRight
          F hF hdet g h) := by
  let T := specialFormPreservingSmoothRealChartSourceOverlapCoordinateHomeomorph
    F hF hdet g h
  refine map_withDensity_of_ae_density_cocycle T
    (specialFormPreservingSmoothRealChartSourceOverlapCoordinateImageMeasureFromLeft
      F hF hdet g h)
    (specialFormPreservingSmoothRealChartSourceOverlapCoordinateImageMeasureFromRight
      F hF hdet g h)
    (specialFormPreservingSmoothRealChartSourceOverlapCoordinateTransitionJacobian
      F hF hdet g h)
    (specialFormPreservingSmoothRealChartSourceOverlapCoordinateDensityFromLeft
      F hF hdet g h)
    (specialFormPreservingSmoothRealChartSourceOverlapCoordinateDensityFromRight
      F hF hdet g h) T.continuous.measurable ?_ ?_ ?_ ?_
  · exact
      (measurable_specialFormPreservingSmoothRealChartSourceOverlapCoordinateTransitionJacobian
        F hF hdet g h).aemeasurable
  · exact
      measurable_specialFormPreservingSmoothRealChartSourceOverlapCoordinateDensityFromRight
        F hF hdet g h
  · exact
      map_specialFormPreservingSmoothRealChartSourceOverlapCoordinateImageMeasureFromLeft_withJacobian
        F hF hdet g h
  · filter_upwards [] with y
    exact
      specialFormPreservingSmoothRealChartSourceOverlapCoordinateDensity_center_change
        F hF hdet g h y

/-- The invariant density measure induced on a common group overlap by the
chart centered at `g`. -/
def specialFormPreservingSmoothRealChartSourceOverlapDensityMeasureFromLeft
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (g h : specialFormPreservingMatrixSubgroup (F.map (algebraMap ℚ ℝ))) :
    Measure (specialFormPreservingSmoothRealChartSourceOverlap F hF hdet g h) :=
  Measure.map
    (isEmbedding_specialFormPreservingSmoothRealChartSourceOverlapCoordinateFromLeft
      F hF hdet g h).toHomeomorph.symm
    ((specialFormPreservingSmoothRealChartSourceOverlapCoordinateImageMeasureFromLeft
      F hF hdet g h).withDensity
        (specialFormPreservingSmoothRealChartSourceOverlapCoordinateDensityFromLeft
          F hF hdet g h))

/-- The invariant density measure induced on a common group overlap by the
chart centered at `h`. -/
def specialFormPreservingSmoothRealChartSourceOverlapDensityMeasureFromRight
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (g h : specialFormPreservingMatrixSubgroup (F.map (algebraMap ℚ ℝ))) :
    Measure (specialFormPreservingSmoothRealChartSourceOverlap F hF hdet g h) :=
  Measure.map
    (isEmbedding_specialFormPreservingSmoothRealChartSourceOverlapCoordinateFromRight
      F hF hdet g h).toHomeomorph.symm
    ((specialFormPreservingSmoothRealChartSourceOverlapCoordinateImageMeasureFromRight
      F hF hdet g h).withDensity
        (specialFormPreservingSmoothRealChartSourceOverlapCoordinateDensityFromRight
          F hF hdet g h))

/-- The two centered real charts induce the same invariant differential
measure on their exact same-point group overlap. -/
theorem specialFormPreservingSmoothRealChartSourceOverlapDensityMeasure_eq
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (g h : specialFormPreservingMatrixSubgroup (F.map (algebraMap ℚ ℝ))) :
    specialFormPreservingSmoothRealChartSourceOverlapDensityMeasureFromLeft
        F hF hdet g h =
      specialFormPreservingSmoothRealChartSourceOverlapDensityMeasureFromRight
        F hF hdet g h := by
  let eL :=
    (isEmbedding_specialFormPreservingSmoothRealChartSourceOverlapCoordinateFromLeft
      F hF hdet g h).toHomeomorph
  let eR :=
    (isEmbedding_specialFormPreservingSmoothRealChartSourceOverlapCoordinateFromRight
      F hF hdet g h).toHomeomorph
  let T :=
    specialFormPreservingSmoothRealChartSourceOverlapCoordinateHomeomorph
      F hF hdet g h
  let μL :=
    (specialFormPreservingSmoothRealChartSourceOverlapCoordinateImageMeasureFromLeft
      F hF hdet g h).withDensity
        (specialFormPreservingSmoothRealChartSourceOverlapCoordinateDensityFromLeft
          F hF hdet g h)
  let μR :=
    (specialFormPreservingSmoothRealChartSourceOverlapCoordinateImageMeasureFromRight
      F hF hdet g h).withDensity
        (specialFormPreservingSmoothRealChartSourceOverlapCoordinateDensityFromRight
          F hF hdet g h)
  change Measure.map eL.symm μL = Measure.map eR.symm μR
  calc
    Measure.map eL.symm μL =
        Measure.map (eR.symm ∘ T) μL := by
      apply Measure.map_congr
      filter_upwards [] with y
      change eL.symm y = eR.symm (T y)
      apply eR.injective
      rw [eR.apply_symm_apply]
      have ht :=
        specialFormPreservingSmoothRealChartSourceOverlapCoordinateHomeomorph_apply
          F hF hdet g h (eL.symm y)
      change T (eL (eL.symm y)) = eR (eL.symm y) at ht
      rw [eL.apply_symm_apply] at ht
      exact ht.symm
    _ = Measure.map eR.symm (Measure.map T μL) := by
      rw [Measure.map_map eR.symm.continuous.measurable T.continuous.measurable]
    _ = Measure.map eR.symm μR := by
      exact congrArg (Measure.map eR.symm)
        (map_specialFormPreservingSmoothRealChartSourceOverlapCoordinateDensityMeasure
          F hF hdet g h)

end PositiveDefiniteIntegralLattice
