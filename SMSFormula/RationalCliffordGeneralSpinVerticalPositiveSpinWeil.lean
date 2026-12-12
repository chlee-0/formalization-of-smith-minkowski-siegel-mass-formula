import SMSFormula.RationalCliffordGeneralSpinVerticalPositiveWeilBind
import SMSFormula.RationalCliffordGeneralSpinVerticalPositiveIdeleQuotient
import SMSFormula.AdelicCrossedPeriodization

/-!
# Spin Weil reduction inside the positive-idele vertical periodization

The rational `GSpin` diagonal has already been reindexed as the positive
rational idèle diagonal followed by the rational Spin diagonal.  This file
isolates the corresponding coset representative and moves the inner Spin sum
through the raw Spin quotient integral by the exact Spin measurable-Weil
identity.

No carrier restriction, local chart, measurable idèle-class representative,
or normalization coefficient is introduced here.
-/

noncomputable section

open PositiveDefiniteIntegralLattice
open MeasureTheory
open scoped ENNReal

namespace RationalQuadraticSpaceMatrix

variable {n : ℕ}

set_option synthInstance.maxHeartbeats 700000
set_option maxHeartbeats 2000000

local instance verticalPositiveSpinWeilDiagonalImageNormal
    (L : PositiveDefiniteIntegralLattice n) :
    (L.rationalQuadraticSpaceMatrix.rationalCliffordSpinCandidateDiagonalImageInGeneralSpin).Normal := by
  rw [L.rationalQuadraticSpaceMatrix.range_rationalCliffordSpinCandidateDiagonalToGeneralSpin_eq_ker]
  infer_instance

/-- An explicit quotient-by-subgroup decomposition whose inverse is literally
`(xi, h) |-> Quotient.out xi * h` (`Subgroup.equivQuotientOutMul`). -/
def rationalGeneralSpinDiagonalEquivQuotientSpinImageExplicit
    (L : PositiveDefiniteIntegralLattice n) :
    L.rationalQuadraticSpaceMatrix.rationalCliffordGeneralSpinFullAdelicDiagonalSubgroup ≃
      (L.rationalQuadraticSpaceMatrix.rationalCliffordGeneralSpinFullAdelicDiagonalSubgroup ⧸
          L.rationalQuadraticSpaceMatrix.rationalCliffordSpinCandidateDiagonalImageInGeneralSpin) ×
        L.rationalQuadraticSpaceMatrix.rationalCliffordSpinCandidateDiagonalImageInGeneralSpin :=
  Subgroup.equivQuotientOutMul _

/-- The rational `GSpin` diagonal representative selected for a positive
rational idèle diagonal point. -/
def rationalCliffordGeneralSpinDiagonalRepresentativeOfPositiveIdele
    (L : PositiveDefiniteIntegralLattice n) (hn : 3 ≤ n)
    (eta : positiveRationalIdeleDiagonalSubgroup) :
    L.rationalQuadraticSpaceMatrix.rationalCliffordGeneralSpinFullAdelicDiagonalSubgroup :=
  Quotient.out
    ((rationalGeneralSpinDiagonalQuotientEquivPositiveRationalIdeleDiagonal
        L hn).symm eta)

/-- Reindex every rational `GSpin` sum by positive-idèle cosets and the rational
Spin diagonal. -/
theorem tsum_rationalCliffordGeneralSpinDiagonal_eq_positiveIdele_spin_explicit
    (L : PositiveDefiniteIntegralLattice n) (hn : 3 ≤ n)
    (F : L.rationalQuadraticSpaceMatrix.rationalCliffordGeneralSpinFullAdelicDiagonalSubgroup →
      ℝ≥0∞) :
    let V := L.rationalQuadraticSpaceMatrix
    (∑' gamma, F gamma) =
      ∑' eta : positiveRationalIdeleDiagonalSubgroup,
        ∑' sigma : V.rationalCliffordSpinCandidateFullAdelicDiagonalSubgroup,
          F (rationalCliffordGeneralSpinDiagonalRepresentativeOfPositiveIdele
              L hn eta *
            V.rationalCliffordSpinCandidateDiagonalToGeneralSpin sigma) := by
  let V := L.rationalQuadraticSpaceMatrix
  rw [V.rationalCliffordSpinCandidateDiagonalImageInGeneralSpin.tsum_eq_tsum_quotient_out_mul,
    ← ((rationalGeneralSpinDiagonalQuotientEquivPositiveRationalIdeleDiagonal
      L hn).symm.toEquiv.tsum_eq _)]
  exact tsum_congr fun eta =>
    (V.rationalCliffordSpinCandidateDiagonalEquivImageInGeneralSpin.tsum_eq _).symm

/-! ## Pointwise Spin periodization -/

/-- For a positive rational-idèle diagonal branch, the ambient function on
`GSpin(A)` pulled back to `Spin(A)`. -/
def verticalPositiveSpinWeilIntegrand
    (L : PositiveDefiniteIntegralLattice n) (hn : 3 ≤ n)
    (eta : positiveRationalIdeleDiagonalSubgroup)
    (g : L.rationalQuadraticSpaceMatrix.FullAdelicCliffordGeneralSpinGroup)
    (f : L.rationalQuadraticSpaceMatrix.FullAdelicCliffordGeneralSpinGroup →
      ℝ≥0∞) :
    L.rationalQuadraticSpaceMatrix.FullAdelicCliffordSpinCandidateGroup →
      ℝ≥0∞ :=
  fun y =>
    f ((rationalCliffordGeneralSpinDiagonalRepresentativeOfPositiveIdele
          L hn eta :
        L.rationalQuadraticSpaceMatrix.FullAdelicCliffordGeneralSpinGroup) *
      (L.rationalQuadraticSpaceMatrix.fullAdelicCliffordSpinCandidateToGeneralSpinHom y * g))

theorem measurable_verticalPositiveSpinWeilIntegrand
    (L : PositiveDefiniteIntegralLattice n) (hn : 3 ≤ n)
    (eta : positiveRationalIdeleDiagonalSubgroup)
    (g : L.rationalQuadraticSpaceMatrix.FullAdelicCliffordGeneralSpinGroup)
    {f : L.rationalQuadraticSpaceMatrix.FullAdelicCliffordGeneralSpinGroup →
      ℝ≥0∞}
    (hf : Measurable f) :
    Measurable (verticalPositiveSpinWeilIntegrand L hn eta g f) := by
  exact hf.comp
    ((continuous_const.mul
      ((L.rationalQuadraticSpaceMatrix
          |>.continuous_cliffordSpinCandidateToCliffordGeneralSpinHom
            RationalAdele).mul continuous_const)).measurable)

/-- Pointwise, the rational `GSpin` periodization along a translated Spin
quotient is the positive rational-idèle sum of rational Spin
periodizations. -/
theorem leftPeriodize_GSpin_rightMul_spinQuotient_eq_tsum_positiveIdele_spin
    (L : PositiveDefiniteIntegralLattice n) (hn : 3 ≤ n)
    (q : L.rationalQuadraticSpaceMatrix.FullAdelicCliffordSpinCandidateLeftQuotient)
    (g : L.rationalQuadraticSpaceMatrix.FullAdelicCliffordGeneralSpinGroup)
    (f : L.rationalQuadraticSpaceMatrix.FullAdelicCliffordGeneralSpinGroup →
      ℝ≥0∞) :
    let V := L.rationalQuadraticSpaceMatrix
    leftPeriodize V.rationalCliffordGeneralSpinFullAdelicDiagonalSubgroup f
        (V.fullAdelicCliffordGeneralSpinLeftQuotientRightMul g
          (V.fullAdelicCliffordSpinCandidateLeftQuotientToGeneralSpin q)) =
      ∑' eta : positiveRationalIdeleDiagonalSubgroup,
        leftPeriodize V.rationalCliffordSpinCandidateFullAdelicDiagonalSubgroup
          (verticalPositiveSpinWeilIntegrand L hn eta g f) q := by
  let V := L.rationalQuadraticSpaceMatrix
  induction q using Quot.inductionOn with
  | _ y =>
    change leftPreperiodize V.rationalCliffordGeneralSpinFullAdelicDiagonalSubgroup f
        (V.fullAdelicCliffordSpinCandidateToGeneralSpinHom y * g) =
      ∑' eta : positiveRationalIdeleDiagonalSubgroup,
        leftPreperiodize V.rationalCliffordSpinCandidateFullAdelicDiagonalSubgroup
          (verticalPositiveSpinWeilIntegrand L hn eta g f) y
    rw [leftPreperiodize_map_mul_eq_tsum_quotient _ _ _ _
      V.rationalCliffordSpinCandidateDiagonalEquivImageInGeneralSpin (fun _ => rfl)]
    exact ((rationalGeneralSpinDiagonalQuotientEquivPositiveRationalIdeleDiagonal
      L hn).symm.toEquiv.tsum_eq _).symm

/-! ## The inner Spin Weil identity -/

/-- Integrating the pointwise decomposition over the raw Spin quotient
removes the rational Spin periodization by the already certified raw Spin
Weil identity.  The positive rational-idèle sum remains explicit. -/
theorem CliffordSpinCandidateRawOnoTamagawaData.lintegral_spinQuotient_GSpin_periodization_eq
    (L : PositiveDefiniteIntegralLattice n) (hn : 3 ≤ n)
    (D : L.rationalQuadraticSpaceMatrix.CliffordSpinCandidateRawOnoTamagawaData)
    (g : L.rationalQuadraticSpaceMatrix.FullAdelicCliffordGeneralSpinGroup)
    (f : L.rationalQuadraticSpaceMatrix.FullAdelicCliffordGeneralSpinGroup →
      ℝ≥0∞)
    (hf : Measurable f) :
    let V := L.rationalQuadraticSpaceMatrix
    ∫⁻ q : V.FullAdelicCliffordSpinCandidateLeftQuotient,
        leftPeriodize V.rationalCliffordGeneralSpinFullAdelicDiagonalSubgroup f
          (V.fullAdelicCliffordGeneralSpinLeftQuotientRightMul g
            (V.fullAdelicCliffordSpinCandidateLeftQuotientToGeneralSpin q))
        ∂D.spinData.quotientMeasure =
      ∑' eta : positiveRationalIdeleDiagonalSubgroup,
        ∫⁻ y : V.FullAdelicCliffordSpinCandidateGroup,
          verticalPositiveSpinWeilIntegrand L hn eta g f y
          ∂D.spinData.adelicMeasure := by
  let V := L.rationalQuadraticSpaceMatrix
  letI : Countable V.rationalCliffordSpinCandidateFullAdelicDiagonalSubgroup :=
    V.rationalCliffordSpinCandidateFullAdelicDiagonalSubgroup_countable
  letI : Countable positiveRationalUnitsSubgroup :=
    Function.Injective.countable
      (f := fun q : positiveRationalUnitsSubgroup => ((q : ℚˣ) : ℚ)) (by
        intro q r hqr
        apply Subtype.ext
        apply Units.ext
        exact hqr)
  letI : Countable positiveRationalIdeleDiagonalSubgroup :=
    Countable.of_equiv positiveRationalUnitsSubgroup
      positiveRationalUnitsEquivPositiveRationalIdeleDiagonal
  have hterm : ∀ eta : positiveRationalIdeleDiagonalSubgroup,
      AEMeasurable
        (leftPeriodize V.rationalCliffordSpinCandidateFullAdelicDiagonalSubgroup
          (verticalPositiveSpinWeilIntegrand L hn eta g f))
        D.spinData.quotientMeasure := by
    intro eta
    have hi : Measurable (verticalPositiveSpinWeilIntegrand L hn eta g f) :=
      measurable_verticalPositiveSpinWeilIntegrand L hn eta g hf
    exact (leftPeriodize_measurable_map_of_leftPreperiodize
      V.rationalCliffordSpinCandidateFullAdelicDiagonalSubgroup
      (leftPreperiodize_measurable_of_countable
        V.rationalCliffordSpinCandidateFullAdelicDiagonalSubgroup hi)).aemeasurable
  calc
    ∫⁻ q : V.FullAdelicCliffordSpinCandidateLeftQuotient,
        leftPeriodize V.rationalCliffordGeneralSpinFullAdelicDiagonalSubgroup f
          (V.fullAdelicCliffordGeneralSpinLeftQuotientRightMul g
            (V.fullAdelicCliffordSpinCandidateLeftQuotientToGeneralSpin q))
        ∂D.spinData.quotientMeasure =
      ∫⁻ q : V.FullAdelicCliffordSpinCandidateLeftQuotient,
        ∑' eta : positiveRationalIdeleDiagonalSubgroup,
          leftPeriodize V.rationalCliffordSpinCandidateFullAdelicDiagonalSubgroup
            (verticalPositiveSpinWeilIntegrand L hn eta g f) q
        ∂D.spinData.quotientMeasure := by
          apply lintegral_congr
          intro q
          exact leftPeriodize_GSpin_rightMul_spinQuotient_eq_tsum_positiveIdele_spin
            L hn q g f
    _ = ∑' eta : positiveRationalIdeleDiagonalSubgroup,
        ∫⁻ q : V.FullAdelicCliffordSpinCandidateLeftQuotient,
          leftPeriodize V.rationalCliffordSpinCandidateFullAdelicDiagonalSubgroup
            (verticalPositiveSpinWeilIntegrand L hn eta g f) q
          ∂D.spinData.quotientMeasure := by
            rw [lintegral_tsum hterm]
    _ = ∑' eta : positiveRationalIdeleDiagonalSubgroup,
        ∫⁻ y : V.FullAdelicCliffordSpinCandidateGroup,
          verticalPositiveSpinWeilIntegrand L hn eta g f y
          ∂D.spinData.adelicMeasure := by
            apply tsum_congr
            intro eta
            exact D.spinData.isMeasurableWeilQuotientMeasure
              |>.lintegral_leftPeriodize_eq
                (verticalPositiveSpinWeilIntegrand L hn eta g f)
                (measurable_verticalPositiveSpinWeilIntegrand L hn eta g hf)

/-- The complete section-free positive-idèle/Spin Weil expansion of the
ambient periodized vertical bind.  The only outer coefficient is the already
certified comparison from the independently chosen idèle-class Haar to the
differential Weil quotient. -/
theorem CliffordSpinCandidateRawOnoTamagawaData.lintegral_periodizedVerticalSpinFiberHaarBoundMeasure_eq_positiveSpinWeil
    (L : PositiveDefiniteIntegralLattice n) (hn : 3 ≤ n)
    (D : L.rationalQuadraticSpaceMatrix.CliffordSpinCandidateRawOnoTamagawaData)
    (hsurj : Function.Surjective
      L.rationalQuadraticSpaceMatrix.fullAdelicCliffordGeneralSpinLeftQuotientToIdeleClass)
    (f :
      L.rationalQuadraticSpaceMatrix.FullAdelicCliffordGeneralSpinGroup → ℝ≥0∞)
    (hf : Measurable f) :
    let V := L.rationalQuadraticSpaceMatrix
    ∫⁻ x, f x
        ∂V.fullAdelicCliffordGeneralSpinPeriodizedQuotientLift
          (D.verticalSpinFiberHaarBoundMeasure L hn hsurj) =
      (rationalIdeleClassHaarToDifferentialWeilScalar : ℝ≥0∞) *
        ∫⁻ a : positiveRationalAdeleUnitsSubgroup,
          ∑' eta : positiveRationalIdeleDiagonalSubgroup,
            ∫⁻ y : V.FullAdelicCliffordSpinCandidateGroup,
              verticalPositiveSpinWeilIntegrand L hn eta
                (V.verticalGeneralSpinRepresentative hsurj
                  (positiveRationalIdeleToIdeleClassHom a)) f y
              ∂D.spinData.adelicMeasure
          ∂(positiveRationalIdeleDifferentialHaarMeasure.restrict
            positiveRationalIdeleMeasurableFundamentalDomainSubtype) := by
  let V := L.rationalQuadraticSpaceMatrix
  dsimp only [V]
  rw [D.lintegral_periodizedVerticalSpinFiberHaarBoundMeasure_eq_positiveWeil
    L hn hsurj f hf]
  congr 1
  apply lintegral_congr
  intro a
  exact D.lintegral_spinQuotient_GSpin_periodization_eq L hn
    (V.verticalGeneralSpinRepresentative hsurj
      (positiveRationalIdeleToIdeleClassHom a)) f hf

end RationalQuadraticSpaceMatrix
