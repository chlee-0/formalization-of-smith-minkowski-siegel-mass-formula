import SMSFormula.RationalCliffordGeneralSpinHorizontalFiberHaarKernel
import SMSFormula.RationalCliffordGeneralSpinLatticeFullAdelicSOSurjectivity
import SMSFormula.SpecialOrthogonalFullAdelicProperQuotientMeasurableEquiv
import SMSFormula.SpecialOrthogonalFullAdelicRealFiniteCosetTransport
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Measurable descent of the horizontal fiber-Haar kernel

This module completes measurable descent of the horizontal fiber-Haar kernel.
For a lattice form, the rational adelic `SO` quotient is countably separated
through its exact measurable proper-domain model.  Full adelic intrinsic
`GSpin` is Polish through its right uniformity, local compactness, and the
existing finite-coordinate second-countability theorem.  The composite from
that standard-Borel group through the rational `GSpin` quotient to the `SO`
quotient is a measurable surjection, so Mathlib's measurable-surjection
theorem descends the existing measurable pullback.

The resulting genuine `SO`-indexed kernel pulls back exactly to the original
section-free horizontal fiber-Haar kernel.  No measurable lift or topological-
quotient assertion is used.
-/

noncomputable section

open MeasureTheory
open MeasurableSpace
open Filter
open PositiveDefiniteIntegralLattice
open scoped ProbabilityTheory Uniformity

namespace RationalQuadraticSpaceMatrix

variable {n : ℕ} (V : RationalQuadraticSpaceMatrix n)

end RationalQuadraticSpaceMatrix

/-- Countable separation transfers backwards along a measurable equivalence. -/
theorem MeasurableEquiv.countablySeparated
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) [CountablySeparated β] : CountablySeparated α := by
  refine ⟨?_⟩
  rcases (inferInstance : CountablySeparated β).countably_separated.1 with
    ⟨S, hScount, hSmeas, hSsep⟩
  refine ⟨⟨(fun s : Set β => e ⁻¹' s) '' S, hScount.image _, ?_, ?_⟩⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact e.measurable (hSmeas s hs)
  · intro x _ y _ hxy
    apply e.injective
    apply hSsep (e x) (Set.mem_univ _) (e y) (Set.mem_univ _)
    intro s hs
    simpa only [Set.mem_preimage] using hxy (e ⁻¹' s) ⟨s, hs, rfl⟩

namespace PositiveDefiniteIntegralLattice

variable {r : ℕ}

set_option synthInstance.maxHeartbeats 600000
set_option maxHeartbeats 1800000

/-- The rational adelic `SO` quotient of a lattice form is countably
separated through its exact measurable proper-domain model. -/
theorem fullAdelicSpecialOrthogonalLeftQuotient_countablySeparated
    (L : PositiveDefiniteIntegralLattice (r + 2))
    (inst : Fintype L.ConcreteProperRationalDoubleCosetSet) :
    CountablySeparated
      L.rationalQuadraticSpaceMatrix.FullAdelicSpecialOrthogonalLeftQuotient := by
  let e :=
    (L.rationalQuadraticSpaceMatrixFullAdelicLeftQuotientMeasurableEquiv).trans
      (L.concreteFullAdelicSpecialOrthogonalLeftQuotientProperDomainMeasurableEquiv
        inst)
  letI : SecondCountableTopology
      L.ConcreteFullAdelicSpecialOrthogonalGroup :=
    L.concreteFullAdelicSpecialOrthogonalGroupSecondCountableTopology
  letI : T2Space L.ConcreteRealSpecialOrthogonalGroup := by
    infer_instance
  letI : T2Space RationalFiniteAdele := RestrictedProduct.instT2Space
  letI : T2Space (Matrix (Fin (r + 2)) (Fin (r + 2)) RationalFiniteAdele) :=
    inferInstance
  letI : T2Space
      (Matrix (Fin (r + 2)) (Fin (r + 2)) RationalFiniteAdele)ˣ :=
    Units.isEmbedding_embedProduct.t2Space
  letI : T2Space L.ConcreteFiniteAdelicOrthogonalGroup :=
    L.isClosed_finiteAdelicOrthogonalMatrixSubgroup
      |>.isClosedEmbedding_subtypeVal.isEmbedding.t2Space
  letI : T2Space L.ConcreteFiniteAdelicSpecialOrthogonalGroup :=
    L.isClosed_finiteAdelicSpecialOrthogonalMatrixSubgroup
      |>.isClosedEmbedding_subtypeVal.isEmbedding.t2Space
  letI : T2Space
      (L.ConcreteRealSpecialOrthogonalGroup ×
        L.ConcreteFiniteAdelicSpecialOrthogonalGroup) := by
    infer_instance
  letI : T2Space L.ConcreteFullAdelicSpecialOrthogonalGroup :=
    L.fullAdelicSpecialOrthogonalGroupRealFiniteContinuousEquiv.symm
      |>.toHomeomorph.t2Space
  letI : T1Space L.ConcreteFullAdelicSpecialOrthogonalGroup :=
    T2Space.t1Space
  letI : CountablyGenerated L.ConcreteFullAdelicSpecialOrthogonalGroup :=
    BorelSpace.countablyGenerated
  letI : CountablySeparated L.ConcreteFullAdelicSpecialOrthogonalGroup :=
    countablySeparated_of_separatesPoints
  letI : CountablySeparated
      {z : L.ConcreteFullAdelicSpecialOrthogonalGroup //
        z ∈ L.concreteFullAdelicProperTransversal} := by
    infer_instance
  exact e.countablySeparated

/-- The representative-independent horizontal fiber-Haar family is measurable
on the lattice rational adelic `SO` quotient.  The standard-Borel source is
the full adelic `GSpin` group itself, mapped surjectively through its rational
left quotient and then the horizontal map. -/
theorem measurable_horizontalFiberHaarMeasureAtSO
    (L : PositiveDefiniteIntegralLattice (r + 2))
    (inst : Fintype L.ConcreteProperRationalDoubleCosetSet) :
    Measurable
      (L.rationalQuadraticSpaceMatrix.horizontalFiberHaarMeasureAtSO
        (fullAdelicCliffordGeneralSpinLeftQuotientToSpecialOrthogonal_surjective
          L)) := by
  let V := L.rationalQuadraticSpaceMatrix
  let hsurj :=
    fullAdelicCliffordGeneralSpinLeftQuotientToSpecialOrthogonal_surjective L
  let f : V.FullAdelicCliffordGeneralSpinGroup →
      V.FullAdelicSpecialOrthogonalLeftQuotient :=
    V.fullAdelicCliffordGeneralSpinLeftQuotientToSpecialOrthogonal ∘
      V.fullAdelicCliffordGeneralSpinLeftQuotientMap
  letI : StandardBorelSpace V.FullAdelicCliffordGeneralSpinGroup :=
    V.fullAdelicCliffordGeneralSpinGroupStandardBorelSpaceForMeasurableDescent
  letI : CountablySeparated
      V.FullAdelicSpecialOrthogonalLeftQuotient :=
    L.fullAdelicSpecialOrthogonalLeftQuotient_countablySeparated inst
  have hf : Measurable f :=
    V.fullAdelicCliffordGeneralSpinLeftQuotientToSpecialOrthogonal_measurable.comp
      V.fullAdelicCliffordGeneralSpinLeftQuotientMap_measurable
  have hqsurj : Function.Surjective
      V.fullAdelicCliffordGeneralSpinLeftQuotientMap := by
    intro q
    induction q using Quot.inductionOn with
    | _ x => exact ⟨x, rfl⟩
  have hfsurj : Function.Surjective f := hsurj.comp hqsurj
  apply (hf.measurable_comp_iff_of_surjective hfsurj).mp
  simpa only [f, Function.comp_def] using
    (V.measurable_horizontalFiberHaarMeasureAtSO_comp_horizontalMap hsurj).comp
      V.fullAdelicCliffordGeneralSpinLeftQuotientMap_measurable

/-- The genuine measurable horizontal fiber-Haar kernel indexed by the
lattice rational adelic `SO` quotient. -/
noncomputable def horizontalFiberHaarKernelAtSO
    (L : PositiveDefiniteIntegralLattice (r + 2))
    (inst : Fintype L.ConcreteProperRationalDoubleCosetSet) :
    ProbabilityTheory.Kernel
      L.rationalQuadraticSpaceMatrix.FullAdelicSpecialOrthogonalLeftQuotient
      L.rationalQuadraticSpaceMatrix.FullAdelicCliffordGeneralSpinLeftQuotient :=
  ⟨L.rationalQuadraticSpaceMatrix.horizontalFiberHaarMeasureAtSO
      (fullAdelicCliffordGeneralSpinLeftQuotientToSpecialOrthogonal_surjective
        L),
    L.measurable_horizontalFiberHaarMeasureAtSO inst⟩

@[simp]
theorem horizontalFiberHaarKernelAtSO_apply
    (L : PositiveDefiniteIntegralLattice (r + 2))
    (inst : Fintype L.ConcreteProperRationalDoubleCosetSet)
    (q : L.rationalQuadraticSpaceMatrix.FullAdelicSpecialOrthogonalLeftQuotient) :
    L.horizontalFiberHaarKernelAtSO inst q =
      L.rationalQuadraticSpaceMatrix.horizontalFiberHaarMeasureAtSO
        (fullAdelicCliffordGeneralSpinLeftQuotientToSpecialOrthogonal_surjective
          L) q :=
  rfl

/-- Pulling the descended kernel back along the horizontal map recovers the
original section-free measurable kernel exactly. -/
theorem horizontalFiberHaarKernelAtSO_comp_horizontalMap
    (L : PositiveDefiniteIntegralLattice (r + 2))
    (inst : Fintype L.ConcreteProperRationalDoubleCosetSet)
    (z : L.rationalQuadraticSpaceMatrix.FullAdelicCliffordGeneralSpinLeftQuotient) :
    L.horizontalFiberHaarKernelAtSO inst
        (L.rationalQuadraticSpaceMatrix.fullAdelicCliffordGeneralSpinLeftQuotientToSpecialOrthogonal
          z) =
      L.rationalQuadraticSpaceMatrix.horizontalFiberHaarKernel z := by
  rw [L.horizontalFiberHaarKernelAtSO_apply,
    L.rationalQuadraticSpaceMatrix.horizontalFiberHaarKernel_apply]
  exact
    L.rationalQuadraticSpaceMatrix.horizontalFiberHaarMeasureAtSO_image
      (fullAdelicCliffordGeneralSpinLeftQuotientToSpecialOrthogonal_surjective
        L) z

end PositiveDefiniteIntegralLattice
