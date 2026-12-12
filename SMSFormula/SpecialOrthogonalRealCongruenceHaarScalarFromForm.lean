import SMSFormula.SkewAdjointRealCongruenceCompatibility
import SMSFormula.StandardAxiomsGuard
import SMSFormula.SpecialOrthogonalRealFormCongruenceHaarScalarCancellation

/-!
# The rational real congruence Haar scalar from explicit real form congruence

A rational congruence `W` is explicit real congruence data through
`rationalSpecialOrthogonalRealFormCongruenceData F W`.  This module shows that the data has the
rational tangent equivalence, the rational determinant scalar and the rational Haar scalar.
The rational Haar scalar formula `specialFormPreservingRealCongruenceHaarScalar_eq` then
follows from the explicit-form formula `specialFormPreservingRealFormCongruenceHaarScalar_eq`.

The statement of `specialFormPreservingRealCongruenceHaarScalar_eq` is unchanged.  It is
declared here, so its users need only the explicit-form stack and not the rational overlap and
Haar-scalar modules.  The rational module `SpecialOrthogonalRealCongruenceHaarScalarCancellation`
imports this module, so its importers see the same name.
-/

noncomputable section

open MeasureTheory
open scoped Matrix Matrix.Norms.Operator NNReal ENNReal

namespace PositiveDefiniteIntegralLattice

variable {n : ℕ}

/-- The explicit tangent equivalence of a rational congruence is the rational tangent
congruence. -/
theorem rationalSpecialOrthogonalRealFormCongruenceData_tangentEquiv_eq
    (F : Matrix (Fin n) (Fin n) ℚ) (W : GL (Fin n) ℚ) :
    (rationalSpecialOrthogonalRealFormCongruenceData F W).tangentEquiv =
      Matrix.skewAdjointRealCongruenceContinuousLinearEquiv F W := by
  apply ContinuousLinearEquiv.ext
  funext x
  apply Subtype.ext
  have hinv : rationalMatrixUnitReal W⁻¹ = (rationalMatrixUnitReal W)⁻¹ :=
    map_inv (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ)) W
  rw [coe_skewAdjointRealCongruenceContinuousLinearEquiv_apply, hinv, Matrix.coe_units_inv]
  exact Matrix.coe_skewAdjointRealFormCongruenceContinuousLinearEquiv_apply _ _ _ _ x

/-- The explicit determinant scalar of a rational congruence is the rational tangent
determinant scalar. -/
theorem rationalSpecialOrthogonalRealFormCongruenceData_detScalar
    (F : Matrix (Fin n) (Fin n) ℚ) (W : GL (Fin n) ℚ) :
    (rationalSpecialOrthogonalRealFormCongruenceData F W).detScalar =
      Matrix.skewAdjointRealCongruenceDetScalar F W := by
  rw [SpecialOrthogonalRealFormCongruenceData.detScalar,
    rationalSpecialOrthogonalRealFormCongruenceData_tangentEquiv_eq]
  rfl

/-- The rational real congruence Haar scalar is the explicit real form congruence Haar scalar
of the rational congruence data. -/
theorem specialFormPreservingRealCongruenceHaarScalar_eq_formCongruence
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (W : GL (Fin n) ℚ) :
    specialFormPreservingRealCongruenceHaarScalar F hF hdet W =
      specialFormPreservingRealFormCongruenceHaarScalar
        F (Matrix.skewAdjointCongruenceForm F W) hF hdet
        (skewAdjointCongruenceForm_isSymm F hF W)
        (skewAdjointCongruenceForm_det_ne_zero F hdet W)
        (rationalSpecialOrthogonalRealFormCongruenceData F W) := by
  unfold specialFormPreservingRealCongruenceHaarScalar
    specialFormPreservingRealFormCongruenceHaarScalar
  simp only [rationalSpecialOrthogonalRealFormCongruenceData_groupEquiv_eq]

/-- The global real congruence Haar scalar is exactly the reciprocal absolute
tangent basis-comparison determinant. -/
theorem specialFormPreservingRealCongruenceHaarScalar_eq
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (W : GL (Fin n) ℚ) :
    specialFormPreservingRealCongruenceHaarScalar F hF hdet W =
      (↑((Real.toNNReal
        |Matrix.skewAdjointRealCongruenceDetScalar F W|)⁻¹) : ℝ≥0∞) := by
  rw [specialFormPreservingRealCongruenceHaarScalar_eq_formCongruence,
    specialFormPreservingRealFormCongruenceHaarScalar_eq,
    rationalSpecialOrthogonalRealFormCongruenceData_detScalar]

#assert_standard_axioms rationalSpecialOrthogonalRealFormCongruenceData_tangentEquiv_eq
#assert_standard_axioms rationalSpecialOrthogonalRealFormCongruenceData_detScalar
#assert_standard_axioms specialFormPreservingRealCongruenceHaarScalar_eq_formCongruence
#assert_standard_axioms specialFormPreservingRealCongruenceHaarScalar_eq

end PositiveDefiniteIntegralLattice

end
