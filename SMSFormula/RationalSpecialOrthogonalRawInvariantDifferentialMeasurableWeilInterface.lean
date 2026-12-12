import SMSFormula.RationalSpecialOrthogonalRawFullAdelicDifferentialInterface
import SMSFormula.SpecialOrthogonalAdelicMeasurableWeilMeasureInterface

/-!
# Raw invariant-differential measurable-Weil data

This module combines the sound measurable-Weil datum with the
corrected raw full-adelic differential normalization.  The quotient measure
and measurable Weil identity remain exactly those stored in the
datum; the structure adds only the connected ambient normalization.

-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace RationalQuadraticSpaceMatrix

variable {n : ℕ}

/-- Sound measurable-Weil data whose ambient measure has the corrected raw
invariant-differential normalization with the explicit finite scale `a`. -/
structure IsRawInvariantDifferentialMeasurableWeilMeasureDataWithScale
    (V : RationalQuadraticSpaceMatrix n)
    (a : ℝ≥0∞)
    (D : SpecialOrthogonalAdelicMeasurableWeilMeasureData V) : Prop where
  adelicMeasure_normalized :
    V.IsRawInvariantDifferentialFullAdelicGroupMeasureWithScale
      a D.adelicMeasure

/-- Sound measurable-Weil data whose ambient measure has the corrected raw
invariant-differential normalization at its certified finite scale. -/
structure IsRawInvariantDifferentialMeasurableWeilMeasureData
    (V : RationalQuadraticSpaceMatrix n)
    (D : SpecialOrthogonalAdelicMeasurableWeilMeasureData V) : Prop where
  adelicMeasure_normalized :
    V.IsRawInvariantDifferentialFullAdelicGroupMeasure D.adelicMeasure

namespace IsRawInvariantDifferentialMeasurableWeilMeasureDataWithScale

/-- Forgetting the explicit finite scale gives the corrected raw
measurable-Weil normalization. -/
def toIsRawInvariantDifferentialMeasurableWeilMeasureData
    {V : RationalQuadraticSpaceMatrix n}
    {a : ℝ≥0∞}
    {D : SpecialOrthogonalAdelicMeasurableWeilMeasureData V}
    (C : IsRawInvariantDifferentialMeasurableWeilMeasureDataWithScale V a D) :
    IsRawInvariantDifferentialMeasurableWeilMeasureData V D :=
  ⟨a, C.adelicMeasure_normalized⟩

end IsRawInvariantDifferentialMeasurableWeilMeasureDataWithScale

end RationalQuadraticSpaceMatrix

end
