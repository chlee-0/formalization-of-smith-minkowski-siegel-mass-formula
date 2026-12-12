import SMSFormula.RationalCliffordGeneralSpinHorizontalBlockHaar
import SMSFormula.MeasureOpenCover

/-!
# Haar regularity of the horizontal finite-adelic general Spin measure

Exact recovery on the open genuine Haar blocks makes the directed horizontal
finite-adelic measure locally finite and positive on every nonempty open set.
Together with its established global left invariance, this packages the
measure as Haar at its explicit coherent cylinder scale.
-/

noncomputable section

open MeasureTheory
open Topology
open PositiveDefiniteIntegralLattice

namespace RationalQuadraticSpaceMatrix

variable {n : ℕ}

set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 2000000

local instance horizontalFiniteHaarMeasurableSpace
    (V : RationalQuadraticSpaceMatrix n) :
    MeasurableSpace V.FiniteAdelicCliffordGeneralSpinGroup :=
  borel _

local instance horizontalFiniteHaarBorelSpace
    (V : RationalQuadraticSpaceMatrix n) :
    BorelSpace V.FiniteAdelicCliffordGeneralSpinGroup :=
  ⟨rfl⟩

local instance horizontalFiniteHaarBlockBorelSpace
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    BorelSpace (V.CliffordGeneralSpinHorizontalGenuinePrincipalBlock S) :=
  Subtype.borelSpace _

/-- The finite-adelic intrinsic `GSpin` carrier is second countable through
its finite coordinate embedding. -/
noncomputable instance finiteAdelicCliffordGeneralSpinGroupSecondCountableTopology_horizontal
    (V : RationalQuadraticSpaceMatrix n) :
    SecondCountableTopology V.FiniteAdelicCliffordGeneralSpinGroup := by
  let hClifford : SecondCountableTopology
      (Finset (Fin n) → RationalFiniteAdele) :=
    TopologicalSpace.instSecondCountableTopologyForallOfCountable
  letI : SecondCountableTopology RationalFiniteAdeleᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology
  letI : SecondCountableTopology
      (RationalFiniteAdele × RationalFiniteAdeleᵐᵒᵖ) :=
    inferInstance
  let hUnits : SecondCountableTopology RationalFiniteAdeleˣ :=
    Units.isEmbedding_embedProduct.secondCountableTopology
  let hMatrix : SecondCountableTopology
      (Matrix (Fin n) (Fin n) RationalFiniteAdele) :=
    TopologicalSpace.instSecondCountableTopologyForallOfCountable
  letI := hClifford
  letI := hUnits
  letI := hMatrix
  let hTarget : SecondCountableTopology
      (((Finset (Fin n) → RationalFiniteAdele) × RationalFiniteAdeleˣ) ×
        (Matrix (Fin n) (Fin n) RationalFiniteAdele ×
          Matrix (Fin n) (Fin n) RationalFiniteAdele)) :=
    @TopologicalSpace.instSecondCountableTopologyProd _ _ _ _
      (@TopologicalSpace.instSecondCountableTopologyProd _ _ _ _
        hClifford hUnits)
      (@TopologicalSpace.instSecondCountableTopologyProd _ _ _ _
        hMatrix hMatrix)
  letI := hTarget
  exact (V.cliffordGeneralSpinPointCoordinateMap_isEmbedding RationalFiniteAdele)
    |>.secondCountableTopology

private theorem haar_comap_genuineBlock
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    Measure.IsHaarMeasure (V.finiteAdelicCliffordGeneralSpinHorizontalGroupMeasure.comap
      (Subtype.val : V.CliffordGeneralSpinHorizontalGenuinePrincipalBlock S → _)) := by
  change Measure.IsHaarMeasure (V.finiteAdelicCliffordGeneralSpinHorizontalGroupMeasure.comap
    (V.cliffordGeneralSpinHorizontalGenuinePrincipalBlockAmbientInclusion S))
  rw [V.finiteAdelicCliffordGeneralSpinHorizontalGroupMeasure_comap_genuineBlock]
  exact V.cliffordGeneralSpinHorizontalCoherentGenuinePrincipalBlockMeasure_isHaarMeasure S

/-- Exact recovery on the open Haar blocks makes the directed finite-adelic
horizontal measure locally finite. -/
instance finiteAdelicCliffordGeneralSpinHorizontalGroupMeasure_isLocallyFinite
    (V : RationalQuadraticSpaceMatrix n) :
    IsLocallyFiniteMeasure
      V.finiteAdelicCliffordGeneralSpinHorizontalGroupMeasure := by
  refine isLocallyFiniteMeasure_of_comap_indexed_open_cover _ _
    (V.isOpen_cliffordGeneralSpinHorizontalGenuinePrincipalBlock)
    (V.exists_mem_cliffordGeneralSpinHorizontalGenuinePrincipalBlock) ?_
  intro S
  letI : LocallyCompactSpace (V.CliffordGeneralSpinHorizontalGenuinePrincipalBlock S) :=
    (V.isOpen_cliffordGeneralSpinHorizontalGenuinePrincipalBlock S).locallyCompactSpace
  letI := haar_comap_genuineBlock V S
  exact inferInstanceAs (IsLocallyFiniteMeasure (V.finiteAdelicCliffordGeneralSpinHorizontalGroupMeasure.comap
    (Subtype.val : V.CliffordGeneralSpinHorizontalGenuinePrincipalBlock S → _)))

/-- The directed finite-adelic horizontal measure is positive on every
nonempty open set. -/
theorem finiteAdelicCliffordGeneralSpinHorizontalGroupMeasure_isOpenPosMeasure
    (V : RationalQuadraticSpaceMatrix n) :
    Measure.IsOpenPosMeasure
      V.finiteAdelicCliffordGeneralSpinHorizontalGroupMeasure := by
  exact isOpenPosMeasure_of_comap_indexed_open_cover _ _
    (V.isOpen_cliffordGeneralSpinHorizontalGenuinePrincipalBlock)
    (V.exists_mem_cliffordGeneralSpinHorizontalGenuinePrincipalBlock)
    (fun S => (haar_comap_genuineBlock V S).toIsOpenPosMeasure)

/-- The directed finite-adelic horizontal measure is Haar at its explicit
coherent block scale. -/
theorem finiteAdelicCliffordGeneralSpinHorizontalGroupMeasure_isHaarMeasure
    (V : RationalQuadraticSpaceMatrix n) :
    Measure.IsHaarMeasure
      V.finiteAdelicCliffordGeneralSpinHorizontalGroupMeasure := by
  letI : IsLocallyFiniteMeasure
      V.finiteAdelicCliffordGeneralSpinHorizontalGroupMeasure :=
    V.finiteAdelicCliffordGeneralSpinHorizontalGroupMeasure_isLocallyFinite
  refine
    { toIsMulLeftInvariant :=
        V.finiteAdelicCliffordGeneralSpinHorizontalGroupMeasure_isMulLeftInvariant
      toIsOpenPosMeasure :=
        V.finiteAdelicCliffordGeneralSpinHorizontalGroupMeasure_isOpenPosMeasure
      lt_top_of_isCompact := fun _K hK ↦
        hK.measure_lt_top_of_nhdsWithin fun _ _ ↦
          V.finiteAdelicCliffordGeneralSpinHorizontalGroupMeasure.finiteAt_nhdsWithin
            _ _ }

instance finiteAdelicCliffordGeneralSpinHorizontalGroupMeasure_isSigmaFinite
    (V : RationalQuadraticSpaceMatrix n) :
    SigmaFinite V.finiteAdelicCliffordGeneralSpinHorizontalGroupMeasure :=
  sigmaFinite_of_locallyFinite

end RationalQuadraticSpaceMatrix
