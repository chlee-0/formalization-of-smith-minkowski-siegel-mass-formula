import SMSFormula.MeasureMapTransport
import SMSFormula.SpecialOrthogonalRealChartMeasure
import SMSFormula.StandardAxiomsGuard

/-!
# The ambient source density of the real congruence overlap stack

The source identity-chart density, extended by zero to the ambient source tangent carrier,
does not depend on the congruence `W`.  This module holds that density, its measurability, its
value on the chart target and the ambient form of the source identity-chart density measure.
`SpecialOrthogonalRealIdentityNorthPoleProductSourceProductMeasure` needs only these four
declarations, so it imports this module and not the rational overlap stack.

The declarations keep their names and statements.  Each group is elaborated with the
module-local `MeasurableSpace`/`BorelSpace` instances of its former owner
(`SpecialOrthogonalRealCongruenceOverlapAmbientDensity` and the since removed
`SpecialOrthogonalRealCongruenceOverlapChartRestriction`); the instance definitions move here
with the same names and bodies, and `SpecialOrthogonalRealCongruenceOverlapAmbientDensity`
activates its own moved instances with `attribute [local instance]`.
-/

noncomputable section

open MeasureTheory
open scoped Matrix Matrix.Norms.Operator NNReal ENNReal

namespace PositiveDefiniteIntegralLattice

variable {n : ℕ}

section AmbientDensity

local instance realCongruenceOverlapAmbientDensityMeasurableSpace
    (F : Matrix (Fin n) (Fin n) ℚ) :
    MeasurableSpace
      (skewAdjointMatricesLieSubalgebra
        (F.map (algebraMap ℚ ℝ))).toSubmodule :=
  borel _

local instance realCongruenceOverlapAmbientDensityBorelSpace
    (F : Matrix (Fin n) (Fin n) ℚ) :
    BorelSpace
      (skewAdjointMatricesLieSubalgebra
        (F.map (algebraMap ℚ ℝ))).toSubmodule :=
  ⟨rfl⟩

/-- The source identity-chart density, extended by zero from its open target
to the ambient source tangent carrier. -/
def specialFormPreservingSmoothRealCongruenceAmbientSourceDensity
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (x : (skewAdjointMatricesLieSubalgebra
      (F.map (algebraMap ℚ ℝ))).toSubmodule) : ENNReal :=
  Function.extend
    (Subtype.val :
      (specialFormPreservingSmoothRealIdentityChart F hF hdet).target →
        (skewAdjointMatricesLieSubalgebra
          (F.map (algebraMap ℚ ℝ))).toSubmodule)
    (specialFormPreservingSmoothRealChartCoordinateDensityENNReal
      F hF hdet 1)
    (fun _ => 0) x

/-- The ambient source density is measurable. -/
theorem measurable_specialFormPreservingSmoothRealCongruenceAmbientSourceDensity
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0) :
    Measurable
      (specialFormPreservingSmoothRealCongruenceAmbientSourceDensity
        F hF hdet) := by
  exact
    (MeasurableEmbedding.subtype_coe
      (specialFormPreservingSmoothRealIdentityChart
        F hF hdet).open_target.measurableSet).measurable_extend
      (measurable_specialFormPreservingSmoothRealChartCoordinateDensityENNReal
        F hF hdet 1)
      measurable_const

/-- On the identity-chart target, the ambient source density is the
subtype density. -/
theorem specialFormPreservingSmoothRealCongruenceAmbientSourceDensity_eq
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (x : (skewAdjointMatricesLieSubalgebra
      (F.map (algebraMap ℚ ℝ))).toSubmodule)
    (hx : x ∈
      (specialFormPreservingSmoothRealIdentityChart F hF hdet).target) :
    specialFormPreservingSmoothRealCongruenceAmbientSourceDensity
        F hF hdet x =
      specialFormPreservingSmoothRealChartCoordinateDensityENNReal
        F hF hdet 1 ⟨x, hx⟩ := by
  exact Function.Injective.extend_apply Subtype.val_injective _ _ ⟨x, hx⟩

end AmbientDensity

section ChartRestriction

local instance realCongruenceOverlapChartRestrictionSourceMeasurableSpace
    (F : Matrix (Fin n) (Fin n) ℚ) :
    MeasurableSpace
      (skewAdjointMatricesLieSubalgebra
        (F.map (algebraMap ℚ ℝ))).toSubmodule :=
  borel _

local instance realCongruenceOverlapChartRestrictionSourceBorelSpace
    (F : Matrix (Fin n) (Fin n) ℚ) :
    BorelSpace
      (skewAdjointMatricesLieSubalgebra
        (F.map (algebraMap ℚ ℝ))).toSubmodule :=
  ⟨rfl⟩

/-- The source identity-chart target-density measure, returned to its ambient
tangent carrier, is restriction weighted by the ambient source density. -/
theorem map_specialFormPreservingSmoothRealCongruenceSourceIdentityDensityMeasure_ambient
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0) :
    Measure.map Subtype.val
        (specialFormPreservingSmoothRealChartTargetDensityMeasure
          F hF hdet 1) =
      ((Matrix.skewAdjointRealCoordinateDetMeasure F 0).restrict
        (specialFormPreservingSmoothRealIdentityChart F hF hdet).target).withDensity
          (specialFormPreservingSmoothRealCongruenceAmbientSourceDensity
            F hF hdet) := by
  let I := specialFormPreservingSmoothRealIdentityChart F hF hdet
  let i : I.target →
      (skewAdjointMatricesLieSubalgebra
        (F.map (algebraMap ℚ ℝ))).toSubmodule := Subtype.val
  let μ := Measure.comap i
    (Matrix.skewAdjointRealCoordinateDetMeasure F 0)
  let f :=
    specialFormPreservingSmoothRealChartCoordinateDensityENNReal F hF hdet 1
  let g :=
    specialFormPreservingSmoothRealCongruenceAmbientSourceDensity F hF hdet
  have hfg : f = g ∘ i := by
    funext z
    change
      specialFormPreservingSmoothRealChartCoordinateDensityENNReal
          F hF hdet 1 z =
        Function.extend Subtype.val
          (specialFormPreservingSmoothRealChartCoordinateDensityENNReal
            F hF hdet 1) (fun _ => 0) z.1
    exact
      (Function.Injective.extend_apply Subtype.val_injective _ _ z).symm
  rw [specialFormPreservingSmoothRealChartTargetDensityMeasure]
  change Measure.map i (μ.withDensity f) =
    ((Matrix.skewAdjointRealCoordinateDetMeasure F 0).restrict
      I.target).withDensity g
  rw [hfg, map_withDensity_comp_of_measurable i μ g
    continuous_subtype_val.measurable
    (measurable_specialFormPreservingSmoothRealCongruenceAmbientSourceDensity
      F hF hdet)]
  rw [map_comap_subtype_coe I.open_target.measurableSet]

end ChartRestriction

#assert_standard_axioms measurable_specialFormPreservingSmoothRealCongruenceAmbientSourceDensity
#assert_standard_axioms specialFormPreservingSmoothRealCongruenceAmbientSourceDensity_eq
#assert_standard_axioms map_specialFormPreservingSmoothRealCongruenceSourceIdentityDensityMeasure_ambient

end PositiveDefiniteIntegralLattice

end
