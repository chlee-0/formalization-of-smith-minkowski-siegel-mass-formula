import SMSFormula.RationalSpecialOrthogonalNormalizedOrdinaryMass
import SMSFormula.RationalSpecialOrthogonalNormalizedTamagawaNumber
import SMSFormula.SpecialOrthogonalRealLatticeDifferentialMass

/-!
# Evaluate normalized ordinary mass

The symbolic ordinary-mass theorem expresses the mass through the
reciprocal-volume-rescaled Tamagawa accessor divided by two.  This module
applies the raw value-two theorem.  Cancelling only the scalar two identifies
ordinary genus mass with the inverse real differential mass times the finite
stabilizer inverse volume.

The existing positive rational diagonalization then exposes the rational
congruence, positive-diagonal, fixed elementary, and Gamma factors, with one
inverse around their entire product.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace PositiveDefiniteIntegralLattice

variable {n : ℕ}

/-- After the raw Tamagawa value is specialized, ordinary genus mass is the
inverse real differential mass times the finite stabilizer inverse volume. -/
theorem ordinaryGenusMassENNReal_eq_inv_realDifferentialMass_mul_finiteInverseVolume
    (L : PositiveDefiniteIntegralLattice n) [Nonempty (Fin n)]
    (hn : 3 ≤ n)
    (inst : Fintype L.ConcreteProperRationalDoubleCosetSet)
    {P : ℝ} (hP : 0 < P)
    (hconv : massLocalInverseProductTendsTo L P) :
    ENNReal.ofReal (((L.ordinaryGenusMass : ℚ) : ℝ)) =
      (L.concreteRealSpecialOrthogonalDifferentialMeasure Set.univ)⁻¹ *
        L.localPadicSpecialOrthogonalDifferentialFiniteStabilizerInverseVolume P := by
  rw [L.ordinaryGenusMassENNReal_eq_inv_realDifferentialMass_mul_inv_two_mul_normalizedTamagawaNumber
    inst hP]
  rw [L.rationalQuadraticSpaceMatrixNormalizedDifferentialMeasurableWeilMeasureData_tamagawaNumberENNReal_eq_finiteInverseVolume_mul_two
    hn inst hP hconv]
  have htwo : (2 : ℝ≥0∞)⁻¹ * 2 = 1 := by
    apply ENNReal.inv_mul_cancel <;> norm_num
  calc
    (L.concreteRealSpecialOrthogonalDifferentialMeasure Set.univ)⁻¹ *
          ((2 : ℝ≥0∞)⁻¹ *
            (L.localPadicSpecialOrthogonalDifferentialFiniteStabilizerInverseVolume P * 2)) =
        (L.concreteRealSpecialOrthogonalDifferentialMeasure Set.univ)⁻¹ *
          (L.localPadicSpecialOrthogonalDifferentialFiniteStabilizerInverseVolume P *
            ((2 : ℝ≥0∞)⁻¹ * 2)) := by ac_rfl
    _ = (L.concreteRealSpecialOrthogonalDifferentialMeasure Set.univ)⁻¹ *
          L.localPadicSpecialOrthogonalDifferentialFiniteStabilizerInverseVolume P := by
      rw [htwo, mul_one]

end PositiveDefiniteIntegralLattice
