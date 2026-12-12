import SMSFormula.RationalCliffordGeneralSpinFiniteAdelicLocalCompactness
import SMSFormula.RationalCliffordSpinCandidatePlacewiseSpinorNormContinuity
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# The Borel structure on full adelic intrinsic general Spin

Full adelic intrinsic `GSpin` carries the Borel measurable structure of its
finite-coordinate topology.  This file declares that global instance and the
explicit second-countability, Polish and standard-Borel witnesses next to the
topology and local compactness of the group, so that consumers do not import
the quotient pushforward or the horizontal measurable descent for them.
-/

noncomputable section

open PositiveDefiniteIntegralLattice

namespace RationalQuadraticSpaceMatrix

variable {n : ℕ} (V : RationalQuadraticSpaceMatrix n)

section MeasurableStructure

open MeasureTheory

/-- The full-adelic intrinsic general-Spin carrier uses its finite-coordinate
Borel measurable structure. -/
instance fullAdelicCliffordGeneralSpinGroupMeasurableSpace :
    MeasurableSpace V.FullAdelicCliffordGeneralSpinGroup :=
  borel V.FullAdelicCliffordGeneralSpinGroup

instance fullAdelicCliffordGeneralSpinGroupBorelSpace :
    BorelSpace V.FullAdelicCliffordGeneralSpinGroup :=
  ⟨rfl⟩

end MeasurableStructure

section SecondCountable

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 400000

/-- A witness that full-adelic intrinsic general Spin is second countable in
its finite-coordinate topology.  It is not a global instance; the quotient
Borel comparison and the Polish witness below use it explicitly. -/
noncomputable def fullAdelicCliffordGeneralSpinGroupSecondCountableTopology :
    SecondCountableTopology V.FullAdelicCliffordGeneralSpinGroup := by
  letI : T2Space RationalFiniteAdele := RestrictedProduct.instT2Space
  letI : T2Space RationalInfiniteAdele :=
    rationalInfiniteAdeleHomeomorphReal.symm.t2Space
  letI : T2Space RationalAdele := by
    change T2Space (RationalInfiniteAdele × RationalFiniteAdele)
    infer_instance
  let hCoeff : SecondCountableTopology (Finset (Fin n) → RationalAdele) :=
    TopologicalSpace.instSecondCountableTopologyForallOfCountable
  letI := hCoeff
  let hCoeffPair : SecondCountableTopology
      ((Finset (Fin n) → RationalAdele) ×
        (Finset (Fin n) → RationalAdele)) :=
    @TopologicalSpace.instSecondCountableTopologyProd _ _ _ _ hCoeff hCoeff
  letI : SecondCountableTopology RationalAdeleᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology
  letI : SecondCountableTopology (RationalAdele × RationalAdeleᵐᵒᵖ) :=
    inferInstance
  let hUnits : SecondCountableTopology RationalAdeleˣ :=
    Units.isEmbedding_embedProduct.secondCountableTopology
  letI := hCoeffPair
  letI := hUnits
  let hCliffordUnits : SecondCountableTopology
      (((Finset (Fin n) → RationalAdele) ×
          (Finset (Fin n) → RationalAdele)) × RationalAdeleˣ) :=
    @TopologicalSpace.instSecondCountableTopologyProd _ _ _ _
      hCoeffPair hUnits
  let hSO : SecondCountableTopology V.FullAdelicSpecialOrthogonalGroup :=
    V.fullAdelicSpecialOrthogonalGroupRealFiniteContinuousEquiv.toHomeomorph
      |>.isEmbedding.secondCountableTopology
  let hClosed : SecondCountableTopology
      (V.CliffordGeneralSpinClosedCoordinateSpace RationalAdele) :=
    @TopologicalSpace.instSecondCountableTopologyProd _ _ _ _
      hCliffordUnits hSO
  letI := hClosed
  exact V.cliffordGeneralSpinClosedCoordinateMap_isClosedEmbedding RationalAdele
    |>.isEmbedding.secondCountableTopology

end SecondCountable

section Polish

open MeasureTheory
open MeasurableSpace
open Filter
open scoped ProbabilityTheory Uniformity

/-- Full adelic intrinsic `GSpin` is Polish for its existing finite-coordinate
topology.  The right uniformity is complete by local compactness, while the
existing adelic Borel comparison supplies second countability. -/
noncomputable def
    fullAdelicCliffordGeneralSpinGroupPolishSpaceForMeasurableDescent :
    PolishSpace V.FullAdelicCliffordGeneralSpinGroup := by
  letI : T2Space RationalFiniteAdele := RestrictedProduct.instT2Space
  letI : T2Space RationalInfiniteAdele :=
    rationalInfiniteAdeleHomeomorphReal.symm.t2Space
  letI : T2Space RationalAdele := by
    change T2Space (RationalInfiniteAdele × RationalFiniteAdele)
    infer_instance
  letI : SecondCountableTopology V.FullAdelicCliffordGeneralSpinGroup :=
    V.fullAdelicCliffordGeneralSpinGroupSecondCountableTopology
  letI : UniformSpace V.FullAdelicCliffordGeneralSpinGroup :=
    IsTopologicalGroup.rightUniformSpace _
  letI : IsRightUniformGroup V.FullAdelicCliffordGeneralSpinGroup := ⟨rfl⟩
  letI : FirstCountableTopology V.FullAdelicCliffordGeneralSpinGroup :=
    TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _
  letI : CompleteSpace V.FullAdelicCliffordGeneralSpinGroup :=
    IsRightUniformGroup.completeSpace_of_weaklyLocallyCompactSpace
  haveI : (𝓤 V.FullAdelicCliffordGeneralSpinGroup).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_one'
      V.FullAdelicCliffordGeneralSpinGroup]
    exact Filter.comap.isCountablyGenerated _ _
  letI : T1Space V.FullAdelicCliffordGeneralSpinGroup := T2Space.t1Space
  letI : T0Space V.FullAdelicCliffordGeneralSpinGroup := T1Space.t0Space
  letI : TopologicalSpace.IsCompletelyMetrizableSpace
      V.FullAdelicCliffordGeneralSpinGroup :=
    TopologicalSpace.IsCompletelyMetrizableSpace.of_completeSpace_metrizable
  exact {}

/-- The existing Borel measurable structure on full adelic intrinsic `GSpin`
is standard Borel. -/
noncomputable def
    fullAdelicCliffordGeneralSpinGroupStandardBorelSpaceForMeasurableDescent :
    StandardBorelSpace V.FullAdelicCliffordGeneralSpinGroup := by
  letI : PolishSpace V.FullAdelicCliffordGeneralSpinGroup :=
    V.fullAdelicCliffordGeneralSpinGroupPolishSpaceForMeasurableDescent
  infer_instance

end Polish

end RationalQuadraticSpaceMatrix
