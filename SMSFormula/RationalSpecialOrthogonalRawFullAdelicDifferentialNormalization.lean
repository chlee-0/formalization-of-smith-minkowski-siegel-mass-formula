import SMSFormula.RationalSpecialOrthogonalRawFullAdelicDifferentialInterface
import SMSFormula.RationalSpecialOrthogonalLatticeGeneralDifferentialMeasureComparison
import SMSFormula.SpecialOrthogonalAdelicAmbientDifferentialNormalization

/-! # Raw invariant-differential normalization of the lattice realization -/

noncomputable section

open PositiveDefiniteIntegralLattice
open MeasureTheory
open scoped BigOperators ENNReal

namespace RationalQuadraticSpaceMatrix

variable {n : ℕ}

/-- For a lattice form, the carrier-independent integral local volume is
the corrected differential stabilizer volume of the lattice. -/
theorem padicInvariantDifferentialIntegralVolumeAtPrime_eq_lattice
    (L : PositiveDefiniteIntegralLattice n) (q : {p : ℕ // Nat.Prime p}) :
    (L.rationalQuadraticSpaceMatrix
        |>.padicInvariantDifferentialIntegralVolumeAtPrime q) =
      L.localPadicSpecialOrthogonalDifferentialStabilizerVolumeAtPrime q := by
  letI : Fact (Nat.Prime q.1) := ⟨q.2⟩
  unfold padicInvariantDifferentialIntegralVolumeAtPrime
  unfold PositiveDefiniteIntegralLattice.localPadicSpecialOrthogonalDifferentialStabilizerVolumeAtPrime
  unfold PositiveDefiniteIntegralLattice.localPadicSpecialOrthogonalDifferentialStabilizerVolume
  unfold padicInvariantDifferentialGroupMeasure
  unfold PositiveDefiniteIntegralLattice.localPadicSpecialOrthogonalDifferentialStabilizerSubgroup
  simp only [PositiveDefiniteIntegralLattice.rationalQuadraticSpaceMatrix_pairingMatrix] <;> rfl

/-- On a lattice form, every carrier-independent inverse-volume cutoff is
the lattice cutoff product. -/
theorem padicInvariantDifferentialIntegralInverseVolumePartialProduct_eq_lattice
    (L : PositiveDefiniteIntegralLattice n) (N : ℕ) :
    (L.rationalQuadraticSpaceMatrix
        |>.padicInvariantDifferentialIntegralInverseVolumePartialProduct N) =
      L.localPadicSpecialOrthogonalDifferentialStabilizerInverseVolumePartialProduct
        N := by
  unfold padicInvariantDifferentialIntegralInverseVolumePartialProduct
  unfold
    PositiveDefiniteIntegralLattice.localPadicSpecialOrthogonalDifferentialStabilizerInverseVolumePartialProduct
  congr 1

/-- On a lattice form, carrier-independent raw convergence is exactly the
lattice differential convergence predicate. -/
theorem padicInvariantDifferentialIntegralInverseVolumeProductTendsTo_iff_lattice
    (L : PositiveDefiniteIntegralLattice n) (a : ℝ≥0∞) :
    (L.rationalQuadraticSpaceMatrix
        |>.PadicInvariantDifferentialIntegralInverseVolumeProductTendsTo a) ↔
      L.localPadicSpecialOrthogonalDifferentialStabilizerInverseVolumeProductTendsTo
        a := by
  unfold PadicInvariantDifferentialIntegralInverseVolumeProductTendsTo
  unfold
    PositiveDefiniteIntegralLattice.localPadicSpecialOrthogonalDifferentialStabilizerInverseVolumeProductTendsTo
  simp only [
    padicInvariantDifferentialIntegralInverseVolumePartialProduct_eq_lattice]

attribute [local instance] rawNormalizationRealMeasurableSpace
  rawNormalizationRealUnderlyingMeasurableSpace rawNormalizationFiniteMeasurableSpace

namespace IsRawInvariantDifferentialFullAdelicGroupMeasureWithScale

/-- The lattice ambient normalization certificate supplies the corrected raw
carrier-independent interface with the literal finite stabilizer-volume
scale. -/
def of_latticeAmbientCertificate
    (L : PositiveDefiniteIntegralLattice n) [NeZero n]
    {P : ℝ} (hP : 0 < P)
    {mu :
      Measure
        L.rationalQuadraticSpaceMatrix.FullAdelicSpecialOrthogonalGroup}
    (C :
      PositiveDefiniteIntegralLattice.RationalQuadraticSpaceMatrixFullAdelicAmbientDifferentialNormalizationCertificate
        L P mu) :
    (L.rationalQuadraticSpaceMatrix
        |>.IsRawInvariantDifferentialFullAdelicGroupMeasureWithScale
          (L.localPadicSpecialOrthogonalDifferentialFiniteStabilizerVolume P)
          mu) := by
  let V := L.rationalQuadraticSpaceMatrix
  let a :=
    L.localPadicSpecialOrthogonalDifferentialFiniteStabilizerVolume P
  refine
    { finiteScale_ne_zero :=
        L.localPadicSpecialOrthogonalDifferentialFiniteStabilizerVolume_ne_zero P
      finiteScale_ne_top :=
        L.localPadicSpecialOrthogonalDifferentialFiniteStabilizerVolume_ne_top hP
      inverseVolumeProduct_tendsto := ?_
      tangentCoordinateMeasure_eq := C.tangentCoordinateMeasure_eq
      tangentStandardParallelotope_eq_one :=
        C.tangentStandardParallelotope_eq_one
      map_realFinite_eq := ?_
      ne_zero := ?_
      sigmaFinite := ?_
      isHaarMeasure := ?_
      isMulLeftInvariant := ?_
      regular := ?_ }
  · apply
      (padicInvariantDifferentialIntegralInverseVolumeProductTendsTo_iff_lattice
        L a⁻¹).2
    rw [←
      L.localPadicSpecialOrthogonalDifferentialFiniteStabilizerInverseVolume_eq_inv_volume]
    exact C.finiteInverseVolumeProduct_tendsto
  · rw [C.measure_eq]
    rw [
      L.rationalQuadraticSpaceMatrixFullAdelicDifferentialMeasure_eq_stabilizerVolume_smul_general
        hP,
      Measure.map_smul,
      V.map_fullAdelicInvariantDifferentialGroupMeasure_realFinite,
      Measure.prod_smul_right]
    rfl
  · rw [C.measure_eq]
    exact
      L.rationalQuadraticSpaceMatrixFullAdelicDifferentialMeasure_ne_zero hP
  · rw [C.measure_eq]
    exact
      L.rationalQuadraticSpaceMatrixFullAdelicDifferentialMeasure_sigmaFinite hP
  · rw [C.measure_eq]
    exact
      L.rationalQuadraticSpaceMatrixFullAdelicDifferentialMeasure_isHaarMeasure hP
  · rw [C.measure_eq]
    exact
      L.rationalQuadraticSpaceMatrixFullAdelicDifferentialMeasure_isMulLeftInvariant hP
  · rw [C.measure_eq]
    exact
      L.rationalQuadraticSpaceMatrixFullAdelicDifferentialMeasure_regular hP

end IsRawInvariantDifferentialFullAdelicGroupMeasureWithScale

namespace IsRawInvariantDifferentialFullAdelicGroupMeasure

/-- The lattice ambient certificate supplies the existential corrected raw
normalization predicate, with the finite stabilizer volume as its explicit
witness. -/
def of_latticeAmbientCertificate
    (L : PositiveDefiniteIntegralLattice n) [NeZero n]
    {P : ℝ} (hP : 0 < P)
    {mu :
      Measure
        L.rationalQuadraticSpaceMatrix.FullAdelicSpecialOrthogonalGroup}
    (C :
      PositiveDefiniteIntegralLattice.RationalQuadraticSpaceMatrixFullAdelicAmbientDifferentialNormalizationCertificate
        L P mu) :
    (L.rationalQuadraticSpaceMatrix
        |>.IsRawInvariantDifferentialFullAdelicGroupMeasure mu) :=
  ⟨L.localPadicSpecialOrthogonalDifferentialFiniteStabilizerVolume P,
    IsRawInvariantDifferentialFullAdelicGroupMeasureWithScale.of_latticeAmbientCertificate
      L hP C⟩

end IsRawInvariantDifferentialFullAdelicGroupMeasure

end RationalQuadraticSpaceMatrix
