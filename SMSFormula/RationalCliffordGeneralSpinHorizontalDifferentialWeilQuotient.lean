import SMSFormula.RationalCliffordGeneralSpinHorizontalDifferentialWeilFiber
import SMSFormula.RationalCliffordGeneralSpinHorizontalFundamentalDomainComparison
import SMSFormula.AdelicCrossedPeriodization

/-!
# The specialized differential-Weil quotient identity for horizontal GSpin

This file compares the iterated differential quotient along

`A^× / Q^× -> GSpin(Q)\GSpin(A) -> SO(Q)\SO(A)`

with the quotient induced directly from the calibrated ambient differential
central extension.  The first step is the rational-diagonal exact sequence
needed to reindex the two periodizations.  It is proved here as a step of the
global quotient identity, not as a general central-extension result.
-/

noncomputable section

open MeasureTheory Set
open PositiveDefiniteIntegralLattice
open scoped ENNReal ProbabilityTheory

namespace RationalQuadraticSpaceMatrix

variable {n : ℕ} (V : RationalQuadraticSpaceMatrix n)

set_option synthInstance.maxHeartbeats 400000

private abbrev IdeleDiagonal := rationalIdeleDiagonalSubgroup
private abbrev GSpinDiagonal :=
  V.rationalCliffordGeneralSpinFullAdelicDiagonalSubgroup
private abbrev SODiagonal :=
  V.rationalSpecialOrthogonalFullAdelicDiagonalSubgroup

/-! ## The exact rational diagonal sequence -/

/-- Projection of the rational adelic `GSpin` diagonal to the rational
adelic `SO` diagonal. -/
private def rationalGSpinDiagonalToSO :
    V.GSpinDiagonal →* V.SODiagonal where
  toFun gamma := by
    refine ⟨V.fullAdelicCliffordGeneralSpinToSpecialOrthogonalHom gamma, ?_⟩
    rcases gamma.2 with ⟨g, hg⟩
    refine ⟨CliffordGeneralSpinIntrinsicPoint.toSpecialOrthogonalGroupHom V ℚ g, ?_⟩
    calc
      V.rationalSpecialOrthogonalFullAdelicDiagonalHom
          (CliffordGeneralSpinIntrinsicPoint.toSpecialOrthogonalGroupHom V ℚ g) =
          V.fullAdelicCliffordGeneralSpinToSpecialOrthogonalHom
            (V.rationalCliffordGeneralSpinFullAdelicDiagonalHom g) :=
        (V.rational_fullAdelic_diagonal_generalSpinToSpecialOrthogonal g).symm
      _ = V.fullAdelicCliffordGeneralSpinToSpecialOrthogonalHom gamma := by
        rw [hg]
  map_one' := by ext; simp
  map_mul' x y := by ext; simp

/-- The diagonal projection is surjective by rational fieldwise `GSpin -> SO`
surjectivity. -/
private theorem rationalGSpinDiagonalToSO_surjective :
    Function.Surjective V.rationalGSpinDiagonalToSO := by
  intro delta
  rcases delta.2 with ⟨h, hh⟩
  obtain ⟨g, hg⟩ :=
    CliffordGeneralSpinIntrinsicPoint.toSpecialOrthogonalGroupHom_surjective
      V ℚ h
  refine ⟨⟨V.rationalCliffordGeneralSpinFullAdelicDiagonalHom g,
    ⟨g, rfl⟩⟩, ?_⟩
  apply Subtype.ext
  change V.fullAdelicCliffordGeneralSpinToSpecialOrthogonalHom
      (V.rationalCliffordGeneralSpinFullAdelicDiagonalHom g) = delta
  rw [V.rational_fullAdelic_diagonal_generalSpinToSpecialOrthogonal, hg]
  exact hh

/-- Central inclusion from the rational idele diagonal to the rational
`GSpin` diagonal. -/
private def rationalIdeleDiagonalToGSpin :
    IdeleDiagonal →* V.GSpinDiagonal where
  toFun eta := by
    refine ⟨CliffordGeneralSpinIntrinsicPoint.scalarGroupHom
      V RationalAdele eta, ?_⟩
    rcases eta.2 with ⟨q, hq⟩
    refine ⟨CliffordGeneralSpinIntrinsicPoint.scalarGroupHom V ℚ q, ?_⟩
    calc
      V.rationalCliffordGeneralSpinFullAdelicDiagonalHom
          (CliffordGeneralSpinIntrinsicPoint.scalarGroupHom V ℚ q) =
          CliffordGeneralSpinIntrinsicPoint.scalarGroupHom V RationalAdele
            (rationalUnitFullAdelicDiagonalHom q) :=
        (V.rational_fullAdelic_diagonal_generalSpinScalar q).symm
      _ = CliffordGeneralSpinIntrinsicPoint.scalarGroupHom
          V RationalAdele eta := congrArg
            (CliffordGeneralSpinIntrinsicPoint.scalarGroupHom V RationalAdele) hq
  map_one' := Subtype.ext
    (CliffordGeneralSpinIntrinsicPoint.scalarGroupHom V RationalAdele).map_one
  map_mul' x y := Subtype.ext
    ((CliffordGeneralSpinIntrinsicPoint.scalarGroupHom V RationalAdele).map_mul x y)

private theorem rationalIdeleDiagonalToGSpin_injective :
    Function.Injective V.rationalIdeleDiagonalToGSpin := by
  intro a b hab
  apply Subtype.ext
  apply CliffordGeneralSpinIntrinsicPoint.scalarGroupHom_injective
    V RationalAdele
  exact congrArg Subtype.val hab

/-- Exactness of the literal rational diagonal sequence. -/
private theorem range_rationalIdeleDiagonalToGSpin_eq_ker :
    V.rationalIdeleDiagonalToGSpin.range =
      V.rationalGSpinDiagonalToSO.ker := by
  ext gamma
  constructor
  · rintro ⟨eta, rfl⟩
    change V.rationalGSpinDiagonalToSO
      (V.rationalIdeleDiagonalToGSpin eta) = 1
    apply Subtype.ext
    change V.fullAdelicCliffordGeneralSpinToSpecialOrthogonalHom
        (CliffordGeneralSpinIntrinsicPoint.scalarGroupHom
          V RationalAdele eta) = 1
    have heta : CliffordGeneralSpinIntrinsicPoint.scalarGroupHom
        V RationalAdele eta ∈
          (CliffordGeneralSpinIntrinsicPoint.toSpecialOrthogonalGroupHom
            V RationalAdele).ker := by
      rw [← CliffordGeneralSpinIntrinsicPoint.range_scalarGroupHom_eq_ker_toSpecialOrthogonalGroupHom
        V RationalAdele]
      exact ⟨eta, rfl⟩
    exact heta
  · intro hgamma
    rcases gamma.2 with ⟨g, hg⟩
    have hproj : CliffordGeneralSpinIntrinsicPoint.toSpecialOrthogonalGroupHom
        V ℚ g = 1 := by
      apply V.rationalSpecialOrthogonalFullAdelicDiagonalHom_injective
      calc
        V.rationalSpecialOrthogonalFullAdelicDiagonalHom
            (CliffordGeneralSpinIntrinsicPoint.toSpecialOrthogonalGroupHom V ℚ g) =
            V.fullAdelicCliffordGeneralSpinToSpecialOrthogonalHom
              (V.rationalCliffordGeneralSpinFullAdelicDiagonalHom g) :=
          (V.rational_fullAdelic_diagonal_generalSpinToSpecialOrthogonal g).symm
        _ = V.fullAdelicCliffordGeneralSpinToSpecialOrthogonalHom gamma := by
          rw [hg]
        _ = 1 := congrArg Subtype.val hgamma
        _ = V.rationalSpecialOrthogonalFullAdelicDiagonalHom 1 := by simp
    have hgker : g ∈
        (CliffordGeneralSpinIntrinsicPoint.toSpecialOrthogonalGroupHom V ℚ).ker :=
      hproj
    rw [← CliffordGeneralSpinIntrinsicPoint.range_scalarGroupHom_eq_ker_toSpecialOrthogonalGroupHom
      V ℚ] at hgker
    rcases hgker with ⟨q, hq⟩
    let eta : IdeleDiagonal :=
      ⟨rationalUnitFullAdelicDiagonalHom q, ⟨q, rfl⟩⟩
    refine ⟨eta, ?_⟩
    apply Subtype.ext
    change CliffordGeneralSpinIntrinsicPoint.scalarGroupHom
        V RationalAdele (rationalUnitFullAdelicDiagonalHom q) = gamma
    calc
      CliffordGeneralSpinIntrinsicPoint.scalarGroupHom
          V RationalAdele (rationalUnitFullAdelicDiagonalHom q) =
          V.rationalCliffordGeneralSpinFullAdelicDiagonalHom
            (CliffordGeneralSpinIntrinsicPoint.scalarGroupHom V ℚ q) :=
        V.rational_fullAdelic_diagonal_generalSpinScalar q
      _ = V.rationalCliffordGeneralSpinFullAdelicDiagonalHom g := by rw [hq]
      _ = gamma := hg

/-- The rational idèle diagonal is the kernel of the diagonal projection. -/
private def ideleDiagonalEquivKer :
    IdeleDiagonal ≃ V.rationalGSpinDiagonalToSO.ker :=
  ((MonoidHom.ofInjective V.rationalIdeleDiagonalToGSpin_injective).trans
    (MulEquiv.subgroupCongr V.range_rationalIdeleDiagonalToGSpin_eq_ker)).toEquiv

/-- The rational `GSpin` diagonal modulo its scalar kernel is the rational
`SO` diagonal. -/
private def quotientKerEquivSODiagonal :
    V.GSpinDiagonal ⧸ V.rationalGSpinDiagonalToSO.ker ≃ V.SODiagonal :=
  (QuotientGroup.quotientKerEquivOfSurjective _
    V.rationalGSpinDiagonalToSO_surjective).toEquiv

private theorem quotientKerEquivSODiagonal_apply
    (xi : V.GSpinDiagonal ⧸ V.rationalGSpinDiagonalToSO.ker) :
    ((V.quotientKerEquivSODiagonal xi : V.SODiagonal) :
        V.FullAdelicSpecialOrthogonalGroup) =
      V.fullAdelicCliffordGeneralSpinToSpecialOrthogonalHom
        (Quotient.out (s := QuotientGroup.leftRel _) xi : V.GSpinDiagonal) := by
  conv_lhs => rw [← QuotientGroup.out_eq' xi]
  rfl

end RationalQuadraticSpaceMatrix

namespace PositiveDefiniteIntegralLattice

open RationalQuadraticSpaceMatrix

variable {r : ℕ}

set_option synthInstance.maxHeartbeats 400000

/-- The measurable ambient `SO` function obtained by integrating a fixed
test function over the descended differential central fiber. -/
private noncomputable def differentialCentralFiberLIntegral
    (L : PositiveDefiniteIntegralLattice (r + 2))
    (f : L.rationalQuadraticSpaceMatrix.FullAdelicCliffordGeneralSpinGroup →
      ℝ≥0∞) :
    L.rationalQuadraticSpaceMatrix.FullAdelicSpecialOrthogonalGroup → ℝ≥0∞ :=
  fun h ↦ ∫⁻ x, f x ∂L.fullAdelicDifferentialCentralFiberKernelAtSO h

private theorem measurable_differentialCentralFiberLIntegral
    (L : PositiveDefiniteIntegralLattice (r + 2))
    (f : L.rationalQuadraticSpaceMatrix.FullAdelicCliffordGeneralSpinGroup →
      ℝ≥0∞)
    (hf : Measurable f) :
    Measurable (L.differentialCentralFiberLIntegral f) := by
  exact hf.lintegral_kernel

/-- The descended central-fiber integral over `π y` is the scalar orbit
integral through `y`. -/
private theorem differentialCentralFiberLIntegral_projection
    (L : PositiveDefiniteIntegralLattice (r + 2))
    (f : L.rationalQuadraticSpaceMatrix.FullAdelicCliffordGeneralSpinGroup →
      ℝ≥0∞)
    (hf : Measurable f)
    (y : L.rationalQuadraticSpaceMatrix.FullAdelicCliffordGeneralSpinGroup) :
    L.differentialCentralFiberLIntegral f
        (L.rationalQuadraticSpaceMatrix.fullAdelicCliffordGeneralSpinToSpecialOrthogonalHom
          y) =
      ∫⁻ a,
        f (CliffordGeneralSpinIntrinsicPoint.scalarGroupHom
          L.rationalQuadraticSpaceMatrix RationalAdele a * y)
        ∂rationalIdeleDifferentialHaarMeasure := by
  have horbit : Measurable (fun a : RationalAdeleˣ ↦
      CliffordGeneralSpinIntrinsicPoint.scalarGroupHom
        L.rationalQuadraticSpaceMatrix RationalAdele a * y) :=
    ((L.rationalQuadraticSpaceMatrix.continuous_fullAdelicCliffordGeneralSpinScalarGroupHom.comp
      continuous_id).mul continuous_const).measurable
  unfold differentialCentralFiberLIntegral
  rw [L.fullAdelicDifferentialCentralFiberKernelAtSO_comp_projection,
    L.rationalQuadraticSpaceMatrix.fullAdelicDifferentialCentralFiberKernel_apply,
    lintegral_map' hf.aemeasurable horbit.aemeasurable]

/-- Pointwise crossed-periodization identity on an ambient representative:
the differential idele quotient of the rational `GSpin` periodization is the
rational `SO` periodization of the descended central-fiber integral. -/
private theorem lintegral_horizontalDifferentialWeil_periodization_mk
    (L : PositiveDefiniteIntegralLattice (r + 2))
    (inst : Fintype L.ConcreteProperRationalDoubleCosetSet)
    (x : L.rationalQuadraticSpaceMatrix.FullAdelicCliffordGeneralSpinGroup)
    (f : L.rationalQuadraticSpaceMatrix.FullAdelicCliffordGeneralSpinGroup →
      ℝ≥0∞)
    (hf : Measurable f) :
    ∫⁻ z,
        leftPeriodize
          L.rationalQuadraticSpaceMatrix.GSpinDiagonal f z
        ∂L.horizontalDifferentialWeilFiberKernelAtSO inst
          (L.rationalQuadraticSpaceMatrix.fullAdelicSpecialOrthogonalLeftQuotientMap
            (L.rationalQuadraticSpaceMatrix.fullAdelicCliffordGeneralSpinToSpecialOrthogonalHom
              x)) =
      leftPeriodize L.rationalQuadraticSpaceMatrix.SODiagonal
        (L.differentialCentralFiberLIntegral f)
        (L.rationalQuadraticSpaceMatrix.fullAdelicSpecialOrthogonalLeftQuotientMap
          (L.rationalQuadraticSpaceMatrix.fullAdelicCliffordGeneralSpinToSpecialOrthogonalHom
            x)) := by
  let V := L.rationalQuadraticSpaceMatrix
  letI : Countable V.GSpinDiagonal :=
    V.rationalCliffordGeneralSpinFullAdelicDiagonalSubgroup_countable
  have hpre : Measurable (leftPreperiodize V.GSpinDiagonal f) :=
    leftPreperiodize_measurable_of_countable V.GSpinDiagonal hf
  have hperiod : Measurable (leftPeriodize V.GSpinDiagonal f) :=
    leftPeriodize_measurable_map_of_leftPreperiodize V.GSpinDiagonal hpre
  have hhorizontal :
      V.fullAdelicSpecialOrthogonalLeftQuotientMap
          (V.fullAdelicCliffordGeneralSpinToSpecialOrthogonalHom x) =
        V.fullAdelicCliffordGeneralSpinLeftQuotientToSpecialOrthogonal
          (V.fullAdelicCliffordGeneralSpinLeftQuotientMap x) := by
    exact (V.fullAdelicCliffordGeneralSpinLeftQuotientToSpecialOrthogonal_mk x).symm
  letI : Countable rationalIdeleDiagonalSubgroup :=
    rationalIdeleDiagonalSubgroup_countable
  have hscalar : Continuous fun a : RationalAdeleˣ =>
      (CliffordGeneralSpinIntrinsicPoint.scalarGroupHom V RationalAdele a :
        V.FullAdelicCliffordGeneralSpinGroup) :=
    V.continuous_fullAdelicCliffordGeneralSpinScalarGroupHom.comp continuous_id
  rw [hhorizontal, L.horizontalDifferentialWeilFiberKernelAtSO_comp_horizontalMap,
    V.lintegral_horizontalDifferentialWeilFiberMeasure_mk x _ hperiod]
  change
    (∫⁻ a in rationalIdeleMeasurableFundamentalDomain,
      leftPreperiodize V.GSpinDiagonal f
        (CliffordGeneralSpinIntrinsicPoint.scalarGroupHom V RationalAdele a * x)
      ∂rationalIdeleDifferentialHaarMeasure) =
      leftPreperiodize V.SODiagonal (L.differentialCentralFiberLIntegral f)
        (V.fullAdelicCliffordGeneralSpinToSpecialOrthogonalHom x)
  rw [← tsum_quotient_out_comp_eq_leftPreperiodize _ _ _ _
    V.quotientKerEquivSODiagonal V.quotientKerEquivSODiagonal_apply]
  simp_rw [leftPreperiodize_map_mul_eq_tsum_quotient _ _ _ _ V.ideleDiagonalEquivKer
    (fun _ => rfl)]
  have hphi : ∀ c : V.FullAdelicCliffordGeneralSpinGroup, Measurable fun m : RationalAdeleˣ =>
      f (c * (CliffordGeneralSpinIntrinsicPoint.scalarGroupHom V RationalAdele m * x)) :=
    fun c => hf.comp (continuous_const.mul (hscalar.mul continuous_const)).measurable
  letI : Countable (V.GSpinDiagonal ⧸ V.rationalGSpinDiagonalToSO.ker) :=
    Quotient.countable
  refine (lintegral_tsum fun xi => ?_).trans (tsum_congr fun xi => ?_)
  · exact (leftPreperiodize_measurable_of_countable _ (hphi _)).aemeasurable
  refine (lintegral_restrict_leftPeriodize_eq_lintegral_of_isFundamentalDomain
    (Gamma := rationalIdeleDiagonalSubgroup)
    (μG := rationalIdeleDifferentialHaarMeasure)
    (F := rationalIdeleMeasurableFundamentalDomain)
    (hphi ((Quotient.out (s := QuotientGroup.leftRel _) xi : V.GSpinDiagonal) :
      V.FullAdelicCliffordGeneralSpinGroup))
    rationalIdeleDifferentialHaar_isFundamentalDomain).trans ?_
  rw [L.differentialCentralFiberLIntegral_projection f hf]
  refine lintegral_congr fun a => ?_
  dsimp only
  rw [← mul_assoc, ← mul_assoc,
    V.cliffordGeneralSpin_scalar_commutes RationalAdele a]

/-- Quotient-valued form of the pointwise crossed-periodization identity. -/
private theorem lintegral_horizontalDifferentialWeil_periodization
    (L : PositiveDefiniteIntegralLattice (r + 2))
    (inst : Fintype L.ConcreteProperRationalDoubleCosetSet)
    (q : L.rationalQuadraticSpaceMatrix.FullAdelicSpecialOrthogonalLeftQuotient)
    (f : L.rationalQuadraticSpaceMatrix.FullAdelicCliffordGeneralSpinGroup →
      ℝ≥0∞)
    (hf : Measurable f) :
    ∫⁻ z,
        leftPeriodize
          L.rationalQuadraticSpaceMatrix.GSpinDiagonal f z
        ∂L.horizontalDifferentialWeilFiberKernelAtSO inst q =
      leftPeriodize L.rationalQuadraticSpaceMatrix.SODiagonal
        (L.differentialCentralFiberLIntegral f) q := by
  induction q using Quot.inductionOn with
  | h h =>
      obtain ⟨x, hx⟩ :=
        L.fullAdelicCliffordGeneralSpinToSpecialOrthogonalHom_surjective h
      subst h
      exact L.lintegral_horizontalDifferentialWeil_periodization_mk
        inst x f hf

/-! ## The specialized iterated Weil identity -/

/-- The literal differential idele-class fibers bound over the raw lattice
`SO` quotient satisfy the measurable Weil formula for the actual lattice
ambient differential central-fiber bind. -/
theorem horizontalDifferentialWeilSOFiberBoundMeasure_isMeasurableWeil
    (L : PositiveDefiniteIntegralLattice (r + 2)) [Nonempty (Fin (r + 2))]
    (hn : 3 ≤ r + 2)
    (inst : Fintype L.ConcreteProperRationalDoubleCosetSet)
    {P : ℝ} (hP : 0 < P)
    (hconv : massLocalInverseProductTendsTo L P) :
    IsLeftMeasurableWeilQuotientMeasure
      L.rationalQuadraticSpaceMatrix.GSpinDiagonal
      (L.fullAdelicDifferentialCentralFiberBoundMeasure P)
      (L.horizontalDifferentialWeilSOFiberBoundMeasure inst
        (cliffordSpinCandidateRawOnoTamagawaDataOfLattice
          L hn inst hP hconv).specialOrthogonalData.quotientMeasure) where
  lintegral_leftPeriodize_eq f hf := by
    let V := L.rationalQuadraticSpaceMatrix
    let D := cliffordSpinCandidateRawOnoTamagawaDataOfLattice
      L hn inst hP hconv
    let k := L.differentialCentralFiberLIntegral f
    have hk : Measurable k :=
      L.measurable_differentialCentralFiberLIntegral f hf
    have hpre : Measurable (leftPreperiodize V.GSpinDiagonal f) := by
      letI : Countable V.GSpinDiagonal :=
        V.rationalCliffordGeneralSpinFullAdelicDiagonalSubgroup_countable
      exact leftPreperiodize_measurable_of_countable V.GSpinDiagonal hf
    have hperiod : Measurable (leftPeriodize V.GSpinDiagonal f) :=
      leftPeriodize_measurable_map_of_leftPreperiodize V.GSpinDiagonal hpre
    calc
      ∫⁻ z, leftPeriodize V.GSpinDiagonal f z
          ∂L.horizontalDifferentialWeilSOFiberBoundMeasure inst
            D.specialOrthogonalData.quotientMeasure =
        ∫⁻ q, ∫⁻ z, leftPeriodize V.GSpinDiagonal f z
            ∂L.horizontalDifferentialWeilFiberKernelAtSO inst q
          ∂D.specialOrthogonalData.quotientMeasure := by
        rw [horizontalDifferentialWeilSOFiberBoundMeasure,
          Measure.lintegral_bind
            (L.horizontalDifferentialWeilFiberKernelAtSO inst).aemeasurable
            hperiod.aemeasurable]
      _ = ∫⁻ q, leftPeriodize V.SODiagonal k q
          ∂D.specialOrthogonalData.quotientMeasure := by
        apply lintegral_congr
        intro q
        exact L.lintegral_horizontalDifferentialWeil_periodization
          inst q f hf
      _ = ∫⁻ h, k h
          ∂D.specialOrthogonalData.adelicMeasure :=
        D.specialOrthogonalData.isMeasurableWeilQuotientMeasure
          |>.lintegral_leftPeriodize_eq k hk
      _ = ∫⁻ h, ∫⁻ x, f x
            ∂L.fullAdelicDifferentialCentralFiberKernelAtSO h
          ∂L.rationalQuadraticSpaceMatrixFullAdelicDifferentialMeasure P := by
        rfl
      _ = ∫⁻ x, f x
          ∂L.fullAdelicDifferentialCentralFiberBoundMeasure P :=
        (L.lintegral_fullAdelicDifferentialCentralFiberBoundMeasure
          P f hf).symm

/-- The specialized central-extension Weil identity: binding the actual
differential idele-class quotient fibers over the raw lattice `SO` quotient
is exactly the quotient measure induced from the lattice ambient differential
central-fiber bind on the rational `GSpin` quotient. -/
theorem horizontalDifferentialWeilSOFiberBoundMeasure_eq_ambientQuotient
    (L : PositiveDefiniteIntegralLattice (r + 2)) [Nonempty (Fin (r + 2))]
    (hn : 3 ≤ r + 2)
    (inst : Fintype L.ConcreteProperRationalDoubleCosetSet)
    {P : ℝ} (hP : 0 < P)
    (hconv : massLocalInverseProductTendsTo L P)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    L.horizontalDifferentialWeilSOFiberBoundMeasure inst
        (cliffordSpinCandidateRawOnoTamagawaDataOfLattice
          L hn inst hP hconv).specialOrthogonalData.quotientMeasure =
      (L.fullAdelicDifferentialCentralFiberMeasurableWeilData
        hP S).quotientMeasure := by
  let V := L.rationalQuadraticSpaceMatrix
  let Q : V.CliffordGeneralSpinMeasurableWeilMeasureData :=
    { adelicMeasure := L.fullAdelicDifferentialCentralFiberBoundMeasure P
      quotientMeasure :=
        L.horizontalDifferentialWeilSOFiberBoundMeasure inst
          (cliffordSpinCandidateRawOnoTamagawaDataOfLattice
            L hn inst hP hconv).specialOrthogonalData.quotientMeasure
      isMeasurableWeilQuotientMeasure :=
        L.horizontalDifferentialWeilSOFiberBoundMeasure_isMeasurableWeil
          hn inst hP hconv }
  calc
    L.horizontalDifferentialWeilSOFiberBoundMeasure inst
        (cliffordSpinCandidateRawOnoTamagawaDataOfLattice
          L hn inst hP hconv).specialOrthogonalData.quotientMeasure =
      leftQuotientFundamentalDomainMeasure V.GSpinDiagonal
        (L.fullAdelicDifferentialCentralFiberBoundMeasure P)
        V.fullAdelicCliffordGeneralSpinMeasurableFundamentalDomain :=
      Q.quotientMeasure_eq_fundamentalDomain V
    _ = (L.fullAdelicDifferentialCentralFiberMeasurableWeilData
          hP S).quotientMeasure :=
      (L.fullAdelicDifferentialCentralFiberQuotientMeasure_eq_fundamentalDomain
        hP S).symm

end PositiveDefiniteIntegralLattice
