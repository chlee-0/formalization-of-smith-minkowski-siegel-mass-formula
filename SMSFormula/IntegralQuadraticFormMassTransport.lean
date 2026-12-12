import SMSFormula.IntegralQuadraticFormMassTransportSymbolic
import SMSFormula.RationalSpecialOrthogonalMassFormula

noncomputable section

open scoped ENNReal

namespace PositiveDefiniteIntegralQuadraticForm

variable {n : ℕ} (H : PositiveDefiniteIntegralQuadraticForm n)

/-- The current ENNReal mass formula transported through
`latticeOfPolarForm`.  Its product is explicitly the integral model product and
therefore this theorem makes no claim about the direct dyadic density of the integral quadratic
form. -/
theorem transportedOrdinaryGenusMass_eq_polarFormLatticeMassFormulaProductSide_ENNReal
    (hn : 3 ≤ n) {P : ℝ} (hP : 0 < P)
    (hconv : H.polarFormLatticeMassLocalInverseProductTendsTo P) :
    ENNReal.ofReal ((H.transportedOrdinaryGenusMass : ℚ) : ℝ) =
      ENNReal.ofReal (H.polarFormLatticeMassFormulaProductSide P) := by
  exact H.latticeOfPolarForm
    |>.ordinaryGenusMass_eq_massFormulaProductSide_ENNReal
      hn hP hconv

/-- The real mass formula transported through `latticeOfPolarForm`. -/
theorem transportedOrdinaryGenusMass_eq_polarFormLatticeMassFormulaProductSide
    (hn : 3 ≤ n) {P : ℝ} (hP : 0 < P)
    (hconv : H.polarFormLatticeMassLocalInverseProductTendsTo P) :
    ((H.transportedOrdinaryGenusMass : ℚ) : ℝ) =
      H.polarFormLatticeMassFormulaProductSide P := by
  exact H.latticeOfPolarForm
    |>.ordinaryGenusMass_eq_massFormulaProductSide
      hn hP hconv

end PositiveDefiniteIntegralQuadraticForm

end
