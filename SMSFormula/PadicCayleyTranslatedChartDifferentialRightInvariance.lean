import SMSFormula.PadicCayleyTranslatedChartDifferentialRightTranslation

/-!
# Right invariance of the corrected p-adic differential

The exact right-translation covariance of each corrected Cayley chart is
promoted to the globally glued measure.  The proof first identifies the image
and inverse image of every translated target, then uses arbitrary-chart
recovery.  The measurable disjoint Cayley atlas reconstructs the global
measure from these local restrictions.

No Haar uniqueness or inversion theorem is used here.
-/

noncomputable section

open MeasureTheory
open scoped Matrix Matrix.Norms.Operator Topology NNReal ENNReal

namespace PositiveDefiniteIntegralLattice

open Matrix

variable (p : ℕ) [Fact (Nat.Prime p)] (n : ℕ)

local instance padicCayleyDifferentialRightInvarianceGroupMeasurableSpace
    (F : Matrix (Fin n) (Fin n) ℚ) :
    MeasurableSpace
      (specialFormPreservingMatrixSubgroup
        (F.map (algebraMap ℚ ℚ_[p]))) :=
  borel _

local instance padicCayleyDifferentialRightInvarianceGroupBorelSpace
    (F : Matrix (Fin n) (Fin n) ℚ) :
    BorelSpace
      (specialFormPreservingMatrixSubgroup
        (F.map (algebraMap ℚ ℚ_[p]))) :=
  ⟨rfl⟩

/-- Literal right multiplication maps a translated Cayley target onto the
target whose center is right multiplied by the same group element. -/
theorem image_mul_right_padicCayleySpecialOrthogonalTranslatedTarget
    (F : Matrix (Fin n) (Fin n) ℚ) (hFsymm : F.IsSymm)
    (hF : F.det ≠ 0)
    (c a : specialFormPreservingMatrixSubgroup
      (F.map (algebraMap ℚ ℚ_[p]))) :
    Homeomorph.mulRight a ''
        padicCayleySpecialOrthogonalTranslatedTarget F p c =
      padicCayleySpecialOrthogonalTranslatedTarget F p (c * a) := by
  let R :=
    padicCayleySpecialOrthogonalTranslatedTargetRightTranslationHomeomorph
      p n F hFsymm hF c a
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (R ⟨x, hx⟩).2
  · intro hy
    let x := R.symm ⟨y, hy⟩
    exact ⟨x.1, x.2, congrArg Subtype.val (R.apply_symm_apply ⟨y, hy⟩)⟩

/-- The inverse image of the target centered at `h` under right multiplication
by `a` is the target centered at `h * a⁻¹`. -/
theorem preimage_mul_right_padicCayleySpecialOrthogonalTranslatedTarget
    (F : Matrix (Fin n) (Fin n) ℚ) (hFsymm : F.IsSymm)
    (hF : F.det ≠ 0)
    (a h : specialFormPreservingMatrixSubgroup
      (F.map (algebraMap ℚ ℚ_[p]))) :
    (Homeomorph.mulRight a) ⁻¹'
        padicCayleySpecialOrthogonalTranslatedTarget F p h =
      padicCayleySpecialOrthogonalTranslatedTarget F p (h * a⁻¹) := by
  have himage :
      Homeomorph.mulRight a ''
          padicCayleySpecialOrthogonalTranslatedTarget F p (h * a⁻¹) =
        padicCayleySpecialOrthogonalTranslatedTarget F p h := by
    simpa using
      image_mul_right_padicCayleySpecialOrthogonalTranslatedTarget
        p n F hFsymm hF (h * a⁻¹) a
  rw [← himage, Set.preimage_image_eq _ (Homeomorph.mulRight a).injective]

/-- Every translated-target restriction of the right-translated glued measure
is the corrected ambient differential induced by that target's chart. -/
theorem
    restrict_map_padicCayleySpecialOrthogonalDifferentialMeasure_mul_right
    (F : Matrix (Fin n) (Fin n) ℚ) (hFsymm : F.IsSymm)
    (hF : F.det ≠ 0)
    (a h : specialFormPreservingMatrixSubgroup
      (F.map (algebraMap ℚ ℚ_[p]))) :
    (Measure.map (Homeomorph.mulRight a)
      (padicCayleySpecialOrthogonalDifferentialMeasure
        p n F hF)).restrict
        (padicCayleySpecialOrthogonalTranslatedTarget F p h) =
      padicCayleySpecialOrthogonalTranslatedAmbientDifferentialMeasure
        p n F hF h := by
  rw [Measure.restrict_map (Homeomorph.mulRight a).continuous.measurable
      (isOpen_padicCayleySpecialOrthogonalTranslatedTarget F p h).measurableSet,
    preimage_mul_right_padicCayleySpecialOrthogonalTranslatedTarget p n F hFsymm hF a h,
    restrict_padicCayleySpecialOrthogonalDifferentialMeasure_translatedTarget p n F hFsymm hF,
    map_padicCayleySpecialOrthogonalTranslatedAmbientDifferentialMeasure_right p n F hFsymm hF,
    inv_mul_cancel_right]

/-- On every disjoint atlas piece, the right-translated glued measure has the
same restriction as the original glued measure. -/
theorem
    restrict_map_padicCayleySpecialOrthogonalDifferentialMeasure_mul_right_chartCoverPiece
    (F : Matrix (Fin n) (Fin n) ℚ) (hFsymm : F.IsSymm)
    (hF : F.det ≠ 0)
    (a : specialFormPreservingMatrixSubgroup
      (F.map (algebraMap ℚ ℚ_[p]))) (k : ℕ) :
    (Measure.map (Homeomorph.mulRight a)
      (padicCayleySpecialOrthogonalDifferentialMeasure
        p n F hF)).restrict
        (padicCayleySpecialOrthogonalChartCoverPiece F p k) =
      (padicCayleySpecialOrthogonalDifferentialMeasure
        p n F hF).restrict
          (padicCayleySpecialOrthogonalChartCoverPiece F p k) := by
  let h := padicCayleySpecialOrthogonalChartCoverCenter F p k
  have hsub := padicCayleySpecialOrthogonalChartCoverPiece_subset_target F p k
  rw [← Measure.restrict_restrict_of_subset hsub,
    restrict_map_padicCayleySpecialOrthogonalDifferentialMeasure_mul_right p n F hFsymm hF a h,
    ← restrict_padicCayleySpecialOrthogonalDifferentialMeasure_translatedTarget p n F hFsymm hF h,
    Measure.restrict_restrict_of_subset hsub]

/-- The corrected p-adic differential measure glued from translated Cayley
charts is invariant under every right translation. -/
theorem map_padicCayleySpecialOrthogonalDifferentialMeasure_mul_right
    (F : Matrix (Fin n) (Fin n) ℚ) (hFsymm : F.IsSymm)
    (hF : F.det ≠ 0)
    (a : specialFormPreservingMatrixSubgroup
      (F.map (algebraMap ℚ ℚ_[p]))) :
    Measure.map (Homeomorph.mulRight a)
        (padicCayleySpecialOrthogonalDifferentialMeasure p n F hF) =
      padicCayleySpecialOrthogonalDifferentialMeasure p n F hF := by
  exact Measure.ext_of_iUnion_eq_univ (iUnion_padicCayleySpecialOrthogonalChartCoverPiece F p)
    (restrict_map_padicCayleySpecialOrthogonalDifferentialMeasure_mul_right_chartCoverPiece
      p n F hFsymm hF a)

/-- The corrected p-adic differential is right invariant at its fixed
invariant-differential scale. -/
instance padicCayleySpecialOrthogonalDifferentialMeasure_isMulRightInvariant
    (F : Matrix (Fin n) (Fin n) ℚ) (hFsymm : F.IsSymm)
    (hF : F.det ≠ 0) :
    Measure.IsMulRightInvariant
      (padicCayleySpecialOrthogonalDifferentialMeasure p n F hF) where
  map_mul_right_eq_self a := by
    simpa only [Homeomorph.coe_mulRight] using
      map_padicCayleySpecialOrthogonalDifferentialMeasure_mul_right
        p n F hFsymm hF a

end PositiveDefiniteIntegralLattice
