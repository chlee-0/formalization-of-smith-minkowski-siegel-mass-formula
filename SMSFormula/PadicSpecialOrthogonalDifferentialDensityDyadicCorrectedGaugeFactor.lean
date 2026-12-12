import SMSFormula.RationalSpecialOrthogonalBinaryResidualCancellation
import SMSFormula.PadicSpecialOrthogonalDifferentialDensityDyadicResidueCardinalityBoundary
import SMSFormula.PadicSpecialOrthogonalDifferentialDensityDyadicDenominatorCongruenceQuotientCardinality
import SMSFormula.ENNRealDenominatorClearing

/-!
# The corrected dyadic pointwise gauge factor

The dyadic finite correspondence forces one more tangent-rank binary layer
than the original pointwise factor, before correction.  The global binary
computation identifies that layer as the inverse dyadic Cayley tangent
modulus and proves that it cancels the reciprocal real/Gram residual.

This module defines the corrected factor as a separate quantity; the original
explicit factor and the measures are unchanged.  The corrected pointwise
equality is reduced to the finite cardinality identity and proved from that
identity.
-/

noncomputable section

open Matrix
open scoped ENNReal Matrix NNReal

namespace PositiveDefiniteIntegralLattice

variable {n : ℕ}

local instance fact_prime_two_dyadic_corrected_gauge_factor :
    Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

/-- The corrected dyadic factor is the original explicit two/Gram factor
multiplied by the inverse intrinsic Cayley tangent modulus. -/
noncomputable def
    localPadicSpecialOrthogonalDifferentialCorrectedDyadicGaugeFactor
    (L : PositiveDefiniteIntegralLattice n) : ℝ≥0∞ :=
  (↑(‖LinearMap.det
      (skewAdjointPadicCayleyTangentFactor
        L.rationalFormMatrix 2).toLinearMap‖₊ : ℝ≥0∞))⁻¹ *
    L.localPadicSpecialOrthogonalDifferentialExplicitTwoGramGaugeFactorAtPrime
      localPadicSpecialOrthogonalDifferentialDyadicPrime

/-- The corrected factor exposes exactly one positive tangent-rank power of
two in front of the original explicit factor. -/
theorem
    localPadicSpecialOrthogonalDifferentialCorrectedDyadicGaugeFactor_eq_two_pow_tangentRank_mul_explicit
    (L : PositiveDefiniteIntegralLattice n) :
    L.localPadicSpecialOrthogonalDifferentialCorrectedDyadicGaugeFactor =
      (2 : ℝ≥0∞) ^
          Module.finrank ℚ
            (skewAdjointMatricesLieSubalgebra L.rationalFormMatrix) *
        L.localPadicSpecialOrthogonalDifferentialExplicitTwoGramGaugeFactorAtPrime
          localPadicSpecialOrthogonalDifferentialDyadicPrime := by
  unfold localPadicSpecialOrthogonalDifferentialCorrectedDyadicGaugeFactor
  rw [L.ENNReal_inv_dyadicCayleyTangentModulus_eq_two_pow_tangentRank]

/-- The local-correction equality may be tested against an arbitrary finite
factor before specializing to the corrected dyadic one. -/
private theorem
    localPadicSpecialOrthogonalDifferentialGaugeDefect_eq_factor_iff_intrinsicCoordinate_mul_ordinaryReductionRangeCard
    (L : PositiveDefiniteIntegralLattice n) (X : ℝ≥0∞) :
    L.localPadicSpecialOrthogonalDifferentialLocalCorrectionAtPrime
          localPadicSpecialOrthogonalDifferentialDyadicPrime *
        (L.localPadicSpecialOrthogonalDifferentialComparisonNormAtPrime
          localPadicSpecialOrthogonalDifferentialDyadicPrime)⁻¹ = X ↔
      L.localPadicSpecialOrthogonalDifferentialIntrinsicCoordinateNormalization
            2 *
          (Nat.card
              (L.localPadicSpecialOrthogonalDifferentialDensityOrdinaryReductionRange
                2) : ℝ≥0∞) =
        X *
            (L.selectedCoordinateNormalizationENNReal 2 *
              L.localPadicSpecialOrthogonalDifferentialComparisonNormAtPrime
                localPadicSpecialOrthogonalDifferentialDyadicPrime) *
          (associatedBilinearDualQuotientCount L 2
              (L.localPadicSpecialOrthogonalDifferentialDensityCongruenceDepth
                2) : ℝ≥0∞) := by
  let D :=
    L.localPadicSpecialOrthogonalDifferentialIntrinsicCoordinateNormalization
      2
  let N := L.selectedCoordinateNormalizationENNReal 2
  let r :=
    L.localPadicSpecialOrthogonalDifferentialDensityFiberCorrection 2
  let c :=
    L.localPadicSpecialOrthogonalDifferentialComparisonNormAtPrime
      localPadicSpecialOrthogonalDifferentialDyadicPrime
  let Q :=
    associatedBilinearDualQuotientCount L 2
      (L.localPadicSpecialOrthogonalDifferentialDensityCongruenceDepth 2)
  let O :=
    Nat.card
      (L.localPadicSpecialOrthogonalDifferentialDensityOrdinaryReductionRange
        2)
  let E :=
    L.localPadicSpecialOrthogonalDifferentialDensityFiberExcess 2
  have hN0 : N ≠ 0 :=
    L.selectedCoordinateNormalizationENNReal_ne_zero 2
  have hNtop : N ≠ ⊤ :=
    L.selectedCoordinateNormalizationENNReal_ne_top 2
  have hc0 : c ≠ 0 :=
    L.localPadicSpecialOrthogonalDifferentialComparisonNormAtPrime_ne_zero
      localPadicSpecialOrthogonalDifferentialDyadicPrime
  have hctop : c ≠ ⊤ :=
    L.localPadicSpecialOrthogonalDifferentialComparisonNormAtPrime_ne_top
      localPadicSpecialOrthogonalDifferentialDyadicPrime
  have hQ0 : (Q : ℝ≥0∞) ≠ 0 :=
    L.ENNReal_coe_associatedBilinearDualQuotientCount_ne_zero_at_densityCongruenceDepth
      2
  have hQtop : (Q : ℝ≥0∞) ≠ ⊤ :=
    L.ENNReal_coe_associatedBilinearDualQuotientCount_ne_top_at_densityCongruenceDepth
      2
  have hOnat : O = Q + E := by
    simpa only [O, Q, E] using
      L.natCard_localPadicSpecialOrthogonalDifferentialDensityOrdinaryReductionRange_eq_associatedBilinearDualQuotientCount_add_fiberExcess
        2
  have hsum : ((Q + E : ℕ) : ℝ≥0∞) = r * (Q : ℝ≥0∞) := by
    simpa only [Q, E, r] using
      L.ENNReal_coe_associatedBilinearDualQuotientCount_add_densityFiberExcess_eq_densityFiberCorrection_mul_quotientCount
        2
  have hO : (O : ℝ≥0∞) = r * (Q : ℝ≥0∞) := by
    rw [hOnat]
    exact hsum
  change ((D * N⁻¹) * r) * c⁻¹ = X ↔
    D * (O : ℝ≥0∞) = X * (N * c) * (Q : ℝ≥0∞)
  rw [ENNReal.mul_inv_mul_inv_eq_iff
    hN0 hNtop hc0 hctop]
  rw [hO, ← mul_assoc D r]
  exact (ENNReal.mul_left_inj hQ0 hQtop).symm

/-- After the fixed/form comparison norm is cancelled, the corrected dyadic
pointwise equality is exactly the displayed residue-coordinate mass equality
with the positive tangent-rank power retained on the right. -/
theorem
    localPadicSpecialOrthogonalDifferentialGaugeDefect_eq_correctedDyadicGaugeFactor_iff_dyadicResidueCoordinateMass
    (L : PositiveDefiniteIntegralLattice n) :
    L.localPadicSpecialOrthogonalDifferentialLocalCorrectionAtPrime
          localPadicSpecialOrthogonalDifferentialDyadicPrime *
        (L.localPadicSpecialOrthogonalDifferentialComparisonNormAtPrime
          localPadicSpecialOrthogonalDifferentialDyadicPrime)⁻¹ =
      L.localPadicSpecialOrthogonalDifferentialCorrectedDyadicGaugeFactor ↔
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
        (2 : ℝ≥0∞) ^
              Module.finrank ℚ
                (skewAdjointMatricesLieSubalgebra L.rationalFormMatrix) *
          ((2 : ℝ≥0∞) ^
            (L.localPadicSpecialOrthogonalDifferentialDensityCongruenceDepth 2 *
              Module.finrank ℚ
                (skewAdjointMatricesLieSubalgebra L.rationalFormMatrix)))⁻¹ *
          (associatedBilinearDualQuotientCount L 2
              (L.localPadicSpecialOrthogonalDifferentialDensityCongruenceDepth
                2) : ℝ≥0∞) := by
  rw [
    localPadicSpecialOrthogonalDifferentialGaugeDefect_eq_factor_iff_intrinsicCoordinate_mul_ordinaryReductionRangeCard,
    L.localPadicSpecialOrthogonalDifferentialIntrinsicCoordinateNormalization_two,
    L.skewAdjointPadicCoordinateMeasure_dyadicDensityCongruenceSourceAmbientSet_eq_comparisonNorm_mul_residueImage_ncard_mul_inv_pow,
    L.localPadicSpecialOrthogonalDifferentialCorrectedDyadicGaugeFactor_eq_two_pow_tangentRank_mul_explicit]
  exact ENNReal.eq_iff_of_eq_mul_of_eq_mul
    (L.localPadicSpecialOrthogonalDifferentialComparisonNormAtPrime_ne_zero
      localPadicSpecialOrthogonalDifferentialDyadicPrime)
    (L.localPadicSpecialOrthogonalDifferentialComparisonNormAtPrime_ne_top
      localPadicSpecialOrthogonalDifferentialDyadicPrime)
    (by ac_rfl)
    (by
      rw [← L.localPadicSpecialOrthogonalDifferentialExplicitTwoGramGaugeFactorAtPrime_mul_selectedCoordinateNormalization_two]
      ac_rfl)

/-- The corrected dyadic residue-coordinate mass equality is equivalent to
the natural cardinality identity with exponent `(v₂(pairingDeterminant)+2)*d`. -/
theorem
    correctedDyadicResidueCoordinateMass_eq_iff_ncard_mul_natCard_eq_two_pow_add_two_pairingDeterminantVal_mul_quotientCount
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
        (2 : ℝ≥0∞) ^
              Module.finrank ℚ
                (skewAdjointMatricesLieSubalgebra L.rationalFormMatrix) *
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
            ((padicValInt 2 L.pairingDeterminant + 2) *
              Module.finrank ℚ
                (skewAdjointMatricesLieSubalgebra L.rationalFormMatrix)) *
          associatedBilinearDualQuotientCount L 2
            (L.localPadicSpecialOrthogonalDifferentialDensityCongruenceDepth
              2) := by
  simpa only [one_mul] using
    ENNReal.dyadic_residue_cardinality_iff
      (L.localPadicSpecialOrthogonalDifferentialDensityCongruenceDepth 2)
      (padicValInt 2 L.pairingDeterminant)
      (Module.finrank ℚ (skewAdjointMatricesLieSubalgebra L.rationalFormMatrix)) 1
      (L.localPadicSpecialOrthogonalDifferentialDensityCongruenceFormCoordinateResidueImage 2).ncard
      (Nat.card (L.localPadicSpecialOrthogonalDifferentialDensityOrdinaryReductionRange 2))
      (associatedBilinearDualQuotientCount L 2
        (L.localPadicSpecialOrthogonalDifferentialDensityCongruenceDepth 2))

/-- The corrected dyadic pointwise equality is equivalent exactly to the
certified natural residue-cardinality identity. -/
theorem
    localPadicSpecialOrthogonalDifferentialGaugeDefect_eq_correctedDyadicGaugeFactor_iff_dyadicResidueCardinalityPrimePower
    (L : PositiveDefiniteIntegralLattice n) :
    L.localPadicSpecialOrthogonalDifferentialLocalCorrectionAtPrime
          localPadicSpecialOrthogonalDifferentialDyadicPrime *
        (L.localPadicSpecialOrthogonalDifferentialComparisonNormAtPrime
          localPadicSpecialOrthogonalDifferentialDyadicPrime)⁻¹ =
      L.localPadicSpecialOrthogonalDifferentialCorrectedDyadicGaugeFactor ↔
      (L.localPadicSpecialOrthogonalDifferentialDensityCongruenceFormCoordinateResidueImage
          2).ncard *
          Nat.card
            (L.localPadicSpecialOrthogonalDifferentialDensityOrdinaryReductionRange
              2) =
        2 ^
            ((padicValInt 2 L.pairingDeterminant + 2) *
              Module.finrank ℚ
                (skewAdjointMatricesLieSubalgebra L.rationalFormMatrix)) *
          associatedBilinearDualQuotientCount L 2
            (L.localPadicSpecialOrthogonalDifferentialDensityCongruenceDepth
              2) := by
  rw [
    L.localPadicSpecialOrthogonalDifferentialGaugeDefect_eq_correctedDyadicGaugeFactor_iff_dyadicResidueCoordinateMass,
    L.correctedDyadicResidueCoordinateMass_eq_iff_ncard_mul_natCard_eq_two_pow_add_two_pairingDeterminantVal_mul_quotientCount]

/-- The completed shifted dyadic finite correspondence proves the corrected
dyadic pointwise equality. -/
theorem
    localPadicSpecialOrthogonalDifferentialGaugeDefect_eq_correctedDyadicGaugeFactor
    (L : PositiveDefiniteIntegralLattice n) :
    L.localPadicSpecialOrthogonalDifferentialLocalCorrectionAtPrime
          localPadicSpecialOrthogonalDifferentialDyadicPrime *
        (L.localPadicSpecialOrthogonalDifferentialComparisonNormAtPrime
          localPadicSpecialOrthogonalDifferentialDyadicPrime)⁻¹ =
      L.localPadicSpecialOrthogonalDifferentialCorrectedDyadicGaugeFactor := by
  rw [
    L.localPadicSpecialOrthogonalDifferentialGaugeDefect_eq_correctedDyadicGaugeFactor_iff_dyadicResidueCardinalityPrimePower]
  exact
    L.dyadicResidueImage_ncard_mul_ordinaryReductionRangeCard_eq_two_pow_add_two_pairingDeterminantVal_mul_quotientCount

end PositiveDefiniteIntegralLattice
