import SMSFormula.IntegralQuadraticFormMassTransportBasics
import SMSFormula.RationalSpecialOrthogonalNormalizedOrdinaryMass

noncomputable section

open scoped ENNReal

namespace PositiveDefiniteIntegralQuadraticForm

variable {n : ℕ} (H : PositiveDefiniteIntegralQuadraticForm n)

/-- The assembled pre-Tamagawa ordinary-mass identity transported through the
scaled integral model.  The normalized Tamagawa accessor remains symbolic and no
`tau(SO)=2` theorem is used. -/
theorem transportedOrdinaryGenusMassENNReal_eq_inv_realDifferentialMass_mul_inv_two_mul_normalizedTamagawaNumber
    [Nonempty (Fin n)]
    (inst : Fintype H.latticeOfPolarForm.ConcreteProperRationalDoubleCosetSet)
    {P : ℝ} (hP : 0 < P) :
    ENNReal.ofReal ((H.transportedOrdinaryGenusMass : ℚ) : ℝ) =
      (H.latticeOfPolarForm
          |>.concreteRealSpecialOrthogonalDifferentialMeasure Set.univ)⁻¹ *
        ((2 : ℝ≥0∞)⁻¹ *
          (H.latticeOfPolarForm
            |>.rationalQuadraticSpaceMatrixNormalizedDifferentialMeasurableWeilMeasureData
              inst hP).tamagawaNumberENNReal) := by
  exact H.latticeOfPolarForm
    |>.ordinaryGenusMassENNReal_eq_inv_realDifferentialMass_mul_inv_two_mul_normalizedTamagawaNumber
      inst hP

end PositiveDefiniteIntegralQuadraticForm

end
