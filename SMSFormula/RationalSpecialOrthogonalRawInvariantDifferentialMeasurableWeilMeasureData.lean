import SMSFormula.RationalSpecialOrthogonalRawFullAdelicDifferentialNormalization
import SMSFormula.RationalSpecialOrthogonalRawInvariantDifferentialMeasurableWeilInterface
import SMSFormula.SpecialOrthogonalAdelicMeasurableWeilMeasureData

/-! # Differential normalization of the lattice measurable Weil measure data -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace PositiveDefiniteIntegralLattice

open RationalQuadraticSpaceMatrix

variable {n : ℕ}

namespace RationalQuadraticSpaceMatrixFullAdelicDifferentialNormalizationCertificate

/-- A datum-level differential certificate gives the corresponding ambient
certificate without changing either measure or the stored Weil identity. -/
def toAmbientCertificate
    {L : PositiveDefiniteIntegralLattice n} [Nonempty (Fin n)] [NeZero n]
    {inst : Fintype L.ConcreteProperRationalDoubleCosetSet}
    {P : ℝ} {hP : 0 < P}
    {D :
      RationalQuadraticSpaceMatrix.SpecialOrthogonalAdelicMeasurableWeilMeasureData
        L.rationalQuadraticSpaceMatrix}
    (C :
      RationalQuadraticSpaceMatrixFullAdelicDifferentialNormalizationCertificate
        L inst hP D) :
    RationalQuadraticSpaceMatrixFullAdelicAmbientDifferentialNormalizationCertificate
      L P D.adelicMeasure := by
  refine
    { measure_eq := ?_
      tangentCoordinateMeasure_eq := C.tangentCoordinateMeasure_eq
      tangentStandardParallelotope_eq_one :=
        C.tangentStandardParallelotope_eq_one
      finiteInverseVolumeProduct_tendsto :=
        C.finiteInverseVolumeProduct_tendsto }
  have hdata := congrArg
    RationalQuadraticSpaceMatrix.SpecialOrthogonalAdelicMeasurableWeilMeasureData.adelicMeasure
    C.data_eq
  simpa only [
    rationalQuadraticSpaceMatrixFullAdelicDifferentialMeasurableWeilMeasureData]
    using hdata

/-- A certified lattice datum has the corrected raw measurable-Weil
normalization at the finite stabilizer-volume scale. -/
def toIsRawInvariantDifferentialMeasurableWeilMeasureDataWithScale
    {L : PositiveDefiniteIntegralLattice n} [Nonempty (Fin n)]
    {inst : Fintype L.ConcreteProperRationalDoubleCosetSet}
    {P : ℝ} {hP : 0 < P}
    {D :
      RationalQuadraticSpaceMatrix.SpecialOrthogonalAdelicMeasurableWeilMeasureData
        L.rationalQuadraticSpaceMatrix}
    (C :
      RationalQuadraticSpaceMatrixFullAdelicDifferentialNormalizationCertificate
        L inst hP D) :
    L.rationalQuadraticSpaceMatrix
        |>.IsRawInvariantDifferentialMeasurableWeilMeasureDataWithScale
          (L.localPadicSpecialOrthogonalDifferentialFiniteStabilizerVolume P)
          D := by
  letI : NeZero n := ⟨by
    intro hn
    subst n
    exact Fin.elim0 (Classical.choice (inferInstance : Nonempty (Fin 0)))⟩
  exact ⟨
    RationalQuadraticSpaceMatrix.IsRawInvariantDifferentialFullAdelicGroupMeasureWithScale.of_latticeAmbientCertificate
      L hP C.toAmbientCertificate⟩

/-- A certified lattice datum satisfies the existential corrected
raw measurable-Weil normalization. -/
def toIsRawInvariantDifferentialMeasurableWeilMeasureData
    {L : PositiveDefiniteIntegralLattice n} [Nonempty (Fin n)]
    {inst : Fintype L.ConcreteProperRationalDoubleCosetSet}
    {P : ℝ} {hP : 0 < P}
    {D :
      RationalQuadraticSpaceMatrix.SpecialOrthogonalAdelicMeasurableWeilMeasureData
        L.rationalQuadraticSpaceMatrix}
    (C :
      RationalQuadraticSpaceMatrixFullAdelicDifferentialNormalizationCertificate
        L inst hP D) :
    L.rationalQuadraticSpaceMatrix
        |>.IsRawInvariantDifferentialMeasurableWeilMeasureData D :=
  C.toIsRawInvariantDifferentialMeasurableWeilMeasureDataWithScale
    |>.toIsRawInvariantDifferentialMeasurableWeilMeasureData

end RationalQuadraticSpaceMatrixFullAdelicDifferentialNormalizationCertificate

/-- The raw lattice differential measurable-Weil datum has the
corrected scale-explicit normalization whenever its local inverse products
have the certified cutoff limit. -/
def rationalQuadraticSpaceMatrixFullAdelicDifferentialMeasurableWeilMeasureData_isRawInvariantDifferentialWithScale
    (L : PositiveDefiniteIntegralLattice n) [Nonempty (Fin n)]
    (inst : Fintype L.ConcreteProperRationalDoubleCosetSet)
    {P : ℝ} (hP : 0 < P)
    (hconv : massLocalInverseProductTendsTo L P) :
    L.rationalQuadraticSpaceMatrix
        |>.IsRawInvariantDifferentialMeasurableWeilMeasureDataWithScale
          (L.localPadicSpecialOrthogonalDifferentialFiniteStabilizerVolume P)
          (L.rationalQuadraticSpaceMatrixFullAdelicDifferentialMeasurableWeilMeasureData
            inst hP) :=
  (RationalQuadraticSpaceMatrixFullAdelicDifferentialNormalizationCertificate.of_massLocalInverseProductTendsTo
      L inst hP hconv)
    |>.toIsRawInvariantDifferentialMeasurableWeilMeasureDataWithScale

/-- The raw lattice differential measurable-Weil datum satisfies the
corrected existential normalization whenever its local inverse products have
the certified cutoff limit. -/
def rationalQuadraticSpaceMatrixFullAdelicDifferentialMeasurableWeilMeasureData_isRawInvariantDifferential
    (L : PositiveDefiniteIntegralLattice n) [Nonempty (Fin n)]
    (inst : Fintype L.ConcreteProperRationalDoubleCosetSet)
    {P : ℝ} (hP : 0 < P)
    (hconv : massLocalInverseProductTendsTo L P) :
    L.rationalQuadraticSpaceMatrix
        |>.IsRawInvariantDifferentialMeasurableWeilMeasureData
          (L.rationalQuadraticSpaceMatrixFullAdelicDifferentialMeasurableWeilMeasureData
            inst hP) :=
  (RationalQuadraticSpaceMatrixFullAdelicDifferentialNormalizationCertificate.of_massLocalInverseProductTendsTo
      L inst hP hconv)
    |>.toIsRawInvariantDifferentialMeasurableWeilMeasureData

end PositiveDefiniteIntegralLattice
