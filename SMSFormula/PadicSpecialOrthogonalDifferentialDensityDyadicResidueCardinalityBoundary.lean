import SMSFormula.PadicSpecialOrthogonalDifferentialDensityDyadicFormCoordinateMass
import SMSFormula.PadicSpecialOrthogonalDifferentialDensityDyadicGaugeBoundary
import SMSFormula.ENNRealDenominatorClearing

/-!
# The dyadic gauge identity as a natural residue-cardinality identity

The prescribed dyadic form-coordinate mass is transported to the
fixed-coordinate measure by the rational basis-comparison norm.  That same
finite nonzero norm is cancelled from the dyadic gauge identity.  The
remaining positive powers of two are then cancelled without passing through
`ENNReal.toReal`, leaving one natural-number cardinality identity.

This module proves only equivalences with that identity.  It does not prove
the identity or construct the required dyadic finite correspondence.
-/

noncomputable section

open Matrix
open scoped ENNReal Matrix NNReal

namespace PositiveDefiniteIntegralLattice

variable {n : ℕ}

/-- On the dyadic density source, the fixed-coordinate measure is
the comparison norm times the explicit attained-residue mass. -/
theorem
    skewAdjointPadicCoordinateMeasure_dyadicDensityCongruenceSourceAmbientSet_eq_comparisonNorm_mul_residueImage_ncard_mul_inv_pow
    (L : PositiveDefiniteIntegralLattice n) :
    skewAdjointPadicCoordinateMeasure L.rationalFormMatrix 2
        (L.localPadicSpecialOrthogonalDifferentialDensityCongruenceSourceAmbientSet
          2) =
      L.localPadicSpecialOrthogonalDifferentialComparisonNormAtPrime
          localPadicSpecialOrthogonalDifferentialDyadicPrime *
        ((L.localPadicSpecialOrthogonalDifferentialDensityCongruenceFormCoordinateResidueImage
            2).ncard *
          ((2 : ℝ≥0∞) ^
            ((L.localPadicSpecialOrthogonalDifferentialDensityCongruenceDepth 2 +
                padicValInt 2 L.pairingDeterminant) *
              Module.finrank ℚ
                (skewAdjointMatricesLieSubalgebra
                  L.rationalFormMatrix)))⁻¹) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [
    L.skewAdjointPadicCoordinateMeasure_densityCongruenceSourceAmbientSet_eq_comparisonNorm_mul_formCoordinateMeasure
      localPadicSpecialOrthogonalDifferentialDyadicPrime,
    L.skewAdjointFormElementaryPadicCoordinateMeasure_dyadicDensityCongruenceSourceAmbientSet_eq_residueImage_ncard_mul_explicit]

/-- After inserting the dyadic residue mass, the dyadic gauge identity is
equivalent to the same ENNReal equality with the finite comparison norm
cancelled. -/
theorem
    localPadicSpecialOrthogonalDifferentialGaugeDefect_eq_explicitTwoGramGaugeFactor_iff_dyadicResidueCoordinateMass
    (L : PositiveDefiniteIntegralLattice n) :
    L.localPadicSpecialOrthogonalDifferentialLocalCorrectionAtPrime
          localPadicSpecialOrthogonalDifferentialDyadicPrime *
        (L.localPadicSpecialOrthogonalDifferentialComparisonNormAtPrime
          localPadicSpecialOrthogonalDifferentialDyadicPrime)⁻¹ =
      L.localPadicSpecialOrthogonalDifferentialExplicitTwoGramGaugeFactorAtPrime
        localPadicSpecialOrthogonalDifferentialDyadicPrime ↔
      (((((2 : ℝ≥0)⁻¹) ^
              Module.finrank ℚ
                (skewAdjointMatricesLieSubalgebra L.rationalFormMatrix) :
            ℝ≥0) : ℝ≥0∞) *
          ((L.localPadicSpecialOrthogonalDifferentialDensityCongruenceFormCoordinateResidueImage
              2).ncard *
            ((2 : ℝ≥0∞) ^
              ((L.localPadicSpecialOrthogonalDifferentialDensityCongruenceDepth 2 +
                  padicValInt 2 L.pairingDeterminant) *
                Module.finrank ℚ
                  (skewAdjointMatricesLieSubalgebra
                    L.rationalFormMatrix)))⁻¹)) *
          (Nat.card
              (L.localPadicSpecialOrthogonalDifferentialDensityOrdinaryReductionRange
                2) : ℝ≥0∞) =
        ((2 : ℝ≥0∞) ^
            (L.localPadicSpecialOrthogonalDifferentialDensityCongruenceDepth 2 *
              Module.finrank ℚ
                (skewAdjointMatricesLieSubalgebra L.rationalFormMatrix)))⁻¹ *
          (associatedBilinearDualQuotientCount L 2
              (L.localPadicSpecialOrthogonalDifferentialDensityCongruenceDepth
                2) : ℝ≥0∞) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [
    L.localPadicSpecialOrthogonalDifferentialGaugeDefect_eq_explicitTwoGramGaugeFactor_iff_dyadicCoordinateMass,
    L.skewAdjointPadicCoordinateMeasure_dyadicDensityCongruenceSourceAmbientSet_eq_comparisonNorm_mul_residueImage_ncard_mul_inv_pow]
  exact ENNReal.eq_iff_of_eq_mul_of_eq_mul
    (L.localPadicSpecialOrthogonalDifferentialComparisonNormAtPrime_ne_zero
      localPadicSpecialOrthogonalDifferentialDyadicPrime)
    (L.localPadicSpecialOrthogonalDifferentialComparisonNormAtPrime_ne_top
      localPadicSpecialOrthogonalDifferentialDyadicPrime)
    (by ac_rfl) (by ac_rfl)

/-- The residual dyadic ENNReal coordinate-mass equality is equivalent to the
natural cardinality identity with the additional one-power Cayley loss made
literal in the exponent. -/
theorem
    dyadicResidueCoordinateMass_eq_iff_ncard_mul_natCard_eq_two_pow_succ_pairingDeterminantVal_mul_quotientCount
    (L : PositiveDefiniteIntegralLattice n) :
    (((((2 : ℝ≥0)⁻¹) ^
              Module.finrank ℚ
                (skewAdjointMatricesLieSubalgebra L.rationalFormMatrix) :
            ℝ≥0) : ℝ≥0∞) *
          ((L.localPadicSpecialOrthogonalDifferentialDensityCongruenceFormCoordinateResidueImage
              2).ncard *
            ((2 : ℝ≥0∞) ^
              ((L.localPadicSpecialOrthogonalDifferentialDensityCongruenceDepth 2 +
                  padicValInt 2 L.pairingDeterminant) *
                Module.finrank ℚ
                  (skewAdjointMatricesLieSubalgebra
                    L.rationalFormMatrix)))⁻¹)) *
          (Nat.card
              (L.localPadicSpecialOrthogonalDifferentialDensityOrdinaryReductionRange
                2) : ℝ≥0∞) =
        ((2 : ℝ≥0∞) ^
            (L.localPadicSpecialOrthogonalDifferentialDensityCongruenceDepth 2 *
              Module.finrank ℚ
                (skewAdjointMatricesLieSubalgebra L.rationalFormMatrix)))⁻¹ *
          (associatedBilinearDualQuotientCount L 2
              (L.localPadicSpecialOrthogonalDifferentialDensityCongruenceDepth
                2) : ℝ≥0∞) ↔
      (L.localPadicSpecialOrthogonalDifferentialDensityCongruenceFormCoordinateResidueImage
          2).ncard *
          Nat.card
            (L.localPadicSpecialOrthogonalDifferentialDensityOrdinaryReductionRange
              2) =
        2 ^
            ((padicValInt 2 L.pairingDeterminant + 1) *
              Module.finrank ℚ
                (skewAdjointMatricesLieSubalgebra L.rationalFormMatrix)) *
          associatedBilinearDualQuotientCount L 2
            (L.localPadicSpecialOrthogonalDifferentialDensityCongruenceDepth
              2) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa only [zero_mul, pow_zero, one_mul, add_zero] using
    ENNReal.dyadic_residue_cardinality_iff
      (L.localPadicSpecialOrthogonalDifferentialDensityCongruenceDepth 2)
      (padicValInt 2 L.pairingDeterminant)
      (Module.finrank ℚ (skewAdjointMatricesLieSubalgebra L.rationalFormMatrix)) 0
      (L.localPadicSpecialOrthogonalDifferentialDensityCongruenceFormCoordinateResidueImage 2).ncard
      (Nat.card (L.localPadicSpecialOrthogonalDifferentialDensityOrdinaryReductionRange 2))
      (associatedBilinearDualQuotientCount L 2
        (L.localPadicSpecialOrthogonalDifferentialDensityCongruenceDepth 2))

/-- The dyadic pointwise gauge target itself is equivalent exactly to the
remaining natural residue-cardinality identity. -/
theorem
    localPadicSpecialOrthogonalDifferentialGaugeDefect_eq_explicitTwoGramGaugeFactor_iff_dyadicResidueCardinalityPrimePower
    (L : PositiveDefiniteIntegralLattice n) :
    L.localPadicSpecialOrthogonalDifferentialLocalCorrectionAtPrime
          localPadicSpecialOrthogonalDifferentialDyadicPrime *
        (L.localPadicSpecialOrthogonalDifferentialComparisonNormAtPrime
          localPadicSpecialOrthogonalDifferentialDyadicPrime)⁻¹ =
      L.localPadicSpecialOrthogonalDifferentialExplicitTwoGramGaugeFactorAtPrime
        localPadicSpecialOrthogonalDifferentialDyadicPrime ↔
      (L.localPadicSpecialOrthogonalDifferentialDensityCongruenceFormCoordinateResidueImage
          2).ncard *
          Nat.card
            (L.localPadicSpecialOrthogonalDifferentialDensityOrdinaryReductionRange
              2) =
        2 ^
            ((padicValInt 2 L.pairingDeterminant + 1) *
              Module.finrank ℚ
                (skewAdjointMatricesLieSubalgebra L.rationalFormMatrix)) *
          associatedBilinearDualQuotientCount L 2
            (L.localPadicSpecialOrthogonalDifferentialDensityCongruenceDepth
              2) := by
  rw [
    L.localPadicSpecialOrthogonalDifferentialGaugeDefect_eq_explicitTwoGramGaugeFactor_iff_dyadicResidueCoordinateMass,
    L.dyadicResidueCoordinateMass_eq_iff_ncard_mul_natCard_eq_two_pow_succ_pairingDeterminantVal_mul_quotientCount]

end PositiveDefiniteIntegralLattice
