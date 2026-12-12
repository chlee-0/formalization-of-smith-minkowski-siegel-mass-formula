import SMSFormula.RationalSpecialOrthogonalFullAdelicDifferentialMeasure
import SMSFormula.RationalSpecialOrthogonalAdelicTangentTopology
import SMSFormula.LocalOrthogonalHaar

/-! # Raw full-adelic invariant-differential normalization

The finite restricted-product Haar measure constructed for an arbitrary
rational quadratic space gives every integral local factor probability mass
one. A raw rational invariant differential therefore also needs the global
finite scale supplied by the convergent product of the literal local
differential volumes.

This module records that scale on the rational carrier. It relates a
full-adelic measure simultaneously to the rational tangent-coordinate
normalization, the raw real differential factor, the raw local p-adic volume
product, and the probability-normalized finite restricted-product factor.
-/

noncomputable section

open PositiveDefiniteIntegralLattice
open MeasureTheory
open scoped BigOperators ENNReal

namespace RationalQuadraticSpaceMatrix

variable {n : ℕ}

/-- The literal invariant-differential volume of the integral local factor,
indexed directly by the subtype of rational primes. -/
def padicInvariantDifferentialIntegralVolumeAtPrime
    (V : RationalQuadraticSpaceMatrix n)
    (q : {p : ℕ // Nat.Prime p}) : ℝ≥0∞ :=
  letI : Fact (Nat.Prime q.1) := ⟨q.2⟩
  V.padicInvariantDifferentialGroupMeasure q.1
    ((localPadicIntegralMatrixUnitsSubgroup q.1 n).comap
        ((formPreservingMatrixSubgroup
            (V.pairingMatrix.map (algebraMap ℚ ℚ_[q.1]))).subtype.comp
          (specialFormPreservingMatrixSubgroup
            (V.pairingMatrix.map (algebraMap ℚ ℚ_[q.1]))).subtype) :
      Set (specialFormPreservingMatrixSubgroup
        (V.pairingMatrix.map (algebraMap ℚ ℚ_[q.1]))))

/-- The inverse product of the literal integral local differential volumes
over the rational primes bounded by `N`. -/
def padicInvariantDifferentialIntegralInverseVolumePartialProduct
    (V : RationalQuadraticSpaceMatrix n) (N : ℕ) : ℝ≥0∞ :=
  (∏ q ∈ rationalPrimesUpTo N,
    V.padicInvariantDifferentialIntegralVolumeAtPrime q)⁻¹

/-- Convergence of the carrier-independent raw local inverse-volume products. -/
def PadicInvariantDifferentialIntegralInverseVolumeProductTendsTo
    (V : RationalQuadraticSpaceMatrix n) (a : ℝ≥0∞) : Prop :=
  Filter.Tendsto
    (fun N : ℕ ↦
      V.padicInvariantDifferentialIntegralInverseVolumePartialProduct N)
    Filter.atTop (nhds a)

local instance rawNormalizationRealMeasurableSpace
    (V : RationalQuadraticSpaceMatrix n) :
    MeasurableSpace V.RealSpecialOrthogonalGroup :=
  V.fullAdelicDifferentialProductRealCarrierMeasurableSpace

local instance rawNormalizationRealUnderlyingMeasurableSpace
    (V : RationalQuadraticSpaceMatrix n) :
    MeasurableSpace
      (specialFormPreservingMatrixSubgroup
        (V.pairingMatrix.map (algebraMap ℚ ℝ))) :=
  V.fullAdelicDifferentialProductRealMeasurableSpace

local instance rawNormalizationFiniteMeasurableSpace
    (V : RationalQuadraticSpaceMatrix n) :
    MeasurableSpace V.FiniteAdelicSpecialOrthogonalGroup :=
  V.fullAdelicDifferentialProductFiniteMeasurableSpace

/-- Carrier-independent evidence that a full-adelic Haar measure has the
raw scale of the single rational invariant top differential.

The finite restricted-product factor is the already constructed
probability-normalized Haar.  The field `finiteScale` restores the raw scale;
its inverse is required to be the limit of the finite products of the
p-adic integral volumes.  Thus the placewise raw measures and the
finite factor are connected rather than recorded independently. -/
structure IsRawInvariantDifferentialFullAdelicGroupMeasureWithScale
    (V : RationalQuadraticSpaceMatrix n)
    (finiteScale : ℝ≥0∞)
    (mu : Measure V.FullAdelicSpecialOrthogonalGroup) : Prop where
  finiteScale_ne_zero : finiteScale ≠ 0
  finiteScale_ne_top : finiteScale ≠ ⊤
  inverseVolumeProduct_tendsto :
    V.PadicInvariantDifferentialIntegralInverseVolumeProductTendsTo
      finiteScale⁻¹
  tangentCoordinateMeasure_eq :
    V.fullAdelicSkewAdjointTangentCoordinateMeasure =
      Measure.map
        V.fullAdelicSkewAdjointTangentCoordinateContinuousLinearEquiv
        V.invariantDifferentialAdeleCoordinateNormalization.measure
  tangentStandardParallelotope_eq_one :
    V.fullAdelicSkewAdjointTangentCoordinateMeasure
        V.fullAdelicSkewAdjointTangentStandardParallelotope =
      1
  map_realFinite_eq :
    Measure.map
        V.fullAdelicSpecialOrthogonalGroupRealFiniteContinuousEquiv.toHomeomorph
        mu =
      V.realInvariantDifferentialGroupMeasure.prod
        (finiteScale • V.finiteAdelicInvariantDifferentialGroupMeasure)
  ne_zero : mu ≠ 0
  sigmaFinite : SigmaFinite mu
  isHaarMeasure : Measure.IsHaarMeasure mu
  isMulLeftInvariant : Measure.IsMulLeftInvariant mu
  regular : Measure.Regular mu

/-- A full-adelic measure has the raw rational invariant-differential
normalization when it has some positive finite scale certified by the raw
local inverse-volume product. -/
def IsRawInvariantDifferentialFullAdelicGroupMeasure
    (V : RationalQuadraticSpaceMatrix n)
    (mu : Measure V.FullAdelicSpecialOrthogonalGroup) : Prop :=
  ∃ finiteScale : ℝ≥0∞,
    V.IsRawInvariantDifferentialFullAdelicGroupMeasureWithScale finiteScale mu

end RationalQuadraticSpaceMatrix
