import SMSFormula.RationalCliffordSpinCandidateFiniteAdelicDirectedMeasure
import Mathlib.MeasureTheory.Measure.Regular
import SMSFormula.MeasureOpenCover

/-!
# Haar packaging for the directed finite-adelic Clifford--Spin measure

The normalized good-place tail is a finite left-invariant measure on a compact
group, hence Haar.  The exceptional finite product is a product of the
completed local Spin Haar measures.  Product and continuous multiplicative-
equivalence transport therefore show that every coherent genuine block
measure is Haar.

Exact recovery on the open genuine blocks then proves that the directed
finite-adelic measure is locally finite and positive on every nonempty open
set.  Together with its completed global left invariance, this packages the
measure as Haar, sigma-finite, and regular.  No empty-block mass-one formula,
analytic top-form identification, or Tamagawa normalization is asserted.
-/

noncomputable section

open MeasureTheory
open PositiveDefiniteIntegralLattice
open Topology
open scoped ENNReal

namespace RationalQuadraticSpaceMatrix

variable {n : ℕ}

set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 2000000

local instance finiteAdelicSpinHaarPrimeFact
    (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    Fact (Nat.Prime (Rat.HeightOneSpectrum.primesEquiv v).1) :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩

local instance finiteAdelicSpinHaarGroupMeasurableSpace
    (V : RationalQuadraticSpaceMatrix n)
    (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    MeasurableSpace (V.HeightOnePadicCliffordSpinCandidateGroup v) :=
  borel _

local instance finiteAdelicSpinHaarGroupBorelSpace
    (V : RationalQuadraticSpaceMatrix n)
    (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    BorelSpace (V.HeightOnePadicCliffordSpinCandidateGroup v) :=
  ⟨rfl⟩

local instance finiteAdelicSpinHaarGroupSecondCountable
    (V : RationalQuadraticSpaceMatrix n)
    (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    SecondCountableTopology
      (V.HeightOnePadicCliffordSpinCandidateGroup v) := by
  infer_instance

local instance finiteAdelicSpinHaarIntegralFactorBorelSpace
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ))
    (v : V.CliffordSpinCandidateAdmissibleIntegralPlace S) :
    BorelSpace
      (V.FiniteAdelicCliffordSpinCandidateAdmissibleIntegralLocalFactor S v) :=
  Subtype.borelSpace _

local instance finiteAdelicSpinHaarIntegralFactorSecondCountable
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ))
    (v : V.CliffordSpinCandidateAdmissibleIntegralPlace S) :
    SecondCountableTopology
      (V.FiniteAdelicCliffordSpinCandidateAdmissibleIntegralLocalFactor S v) :=
  TopologicalSpace.Subtype.secondCountableTopology _

local instance finiteAdelicSpinHaarLocalFactorSecondCountable
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ))
    (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    SecondCountableTopology
      (V.FiniteAdelicCliffordSpinCandidateAdmissiblePrincipalBlockLocalFactor
        S v) :=
  TopologicalSpace.Subtype.secondCountableTopology _

local instance finiteAdelicSpinHaarExceptionalSecondCountable
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    SecondCountableTopology
      (V.FiniteAdelicCliffordSpinCandidateAdmissibleExceptionalProduct S) :=
  TopologicalSpace.instSecondCountableTopologyForallOfCountable

local instance finiteAdelicSpinHaarExceptionalBorelSpace
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    BorelSpace
      (V.FiniteAdelicCliffordSpinCandidateAdmissibleExceptionalProduct S) :=
  Pi.borelSpace

local instance finiteAdelicSpinHaarTailBorelSpace
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    BorelSpace
      (V.FiniteAdelicCliffordSpinCandidateAdmissibleIntegralTail S) :=
  Pi.borelSpace

local instance finiteAdelicSpinHaarTailSecondCountable
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    SecondCountableTopology
      (V.FiniteAdelicCliffordSpinCandidateAdmissibleIntegralTail S) :=
  TopologicalSpace.instSecondCountableTopologyForallOfCountable

local instance finiteAdelicSpinHaarMixedBorelSpace
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    BorelSpace
      (V.FiniteAdelicCliffordSpinCandidateAdmissibleMixedPrincipalBlock S) :=
  Pi.borelSpace

local instance finiteAdelicSpinHaarMixedSecondCountable
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    SecondCountableTopology
      (V.FiniteAdelicCliffordSpinCandidateAdmissibleMixedPrincipalBlock S) :=
  TopologicalSpace.instSecondCountableTopologyForallOfCountable

local instance finiteAdelicSpinHaarFiniteGroupMeasurableSpace
    (V : RationalQuadraticSpaceMatrix n) :
    MeasurableSpace V.FiniteAdelicCliffordSpinCandidateGroup :=
  borel _

local instance finiteAdelicSpinHaarFiniteGroupBorelSpace
    (V : RationalQuadraticSpaceMatrix n) :
    BorelSpace V.FiniteAdelicCliffordSpinCandidateGroup :=
  ⟨rfl⟩

local instance finiteAdelicSpinHaarGenuineBorelSpace
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    BorelSpace
      (V.FiniteAdelicCliffordSpinCandidateGenuineAdmissiblePrincipalBlock S) :=
  Subtype.borelSpace _

/-- Every coherently scaled genuine block measure is Haar. -/
theorem
    finiteAdelicCliffordSpinCandidateCoherentGenuineAdmissiblePrincipalBlockMeasure_isHaarMeasure
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    Measure.IsHaarMeasure
      (V.finiteAdelicCliffordSpinCandidateCoherentGenuineAdmissiblePrincipalBlockMeasure
        S) := by
  letI : Measure.IsHaarMeasure
      (V.finiteAdelicCliffordSpinCandidateAdmissibleMixedPrincipalBlockCylinderMeasure
        S) :=
    V.finiteAdelicCliffordSpinCandidateAdmissibleMixedPrincipalBlockCylinderMeasure_isHaarMeasure
      S
  have hraw : Measure.IsHaarMeasure
      (V.finiteAdelicCliffordSpinCandidateGenuineAdmissiblePrincipalBlockMeasure
        S) := by
    unfold
      finiteAdelicCliffordSpinCandidateGenuineAdmissiblePrincipalBlockMeasure
    change Measure.IsHaarMeasure
      (Measure.map
        (V.finiteAdelicCliffordSpinCandidateGenuineAdmissibleBlockContinuousMulEquiv
          S).symm
        (V.finiteAdelicCliffordSpinCandidateAdmissibleMixedPrincipalBlockCylinderMeasure
          S))
    infer_instance
  letI : Measure.IsHaarMeasure
      (V.finiteAdelicCliffordSpinCandidateGenuineAdmissiblePrincipalBlockMeasure
        S) := hraw
  rw [
    V.finiteAdelicCliffordSpinCandidateCoherentGenuineAdmissiblePrincipalBlockMeasure_eq_weight_smul]
  exact Measure.IsHaarMeasure.smul _
    (V.finiteAdelicCliffordSpinCandidateAdmissibleBlockWeight_ne_zero S)
    (V.finiteAdelicCliffordSpinCandidateAdmissibleBlockWeight_ne_top S)

/-! ## The full directed measure -/

/-- The finite-adelic Spin-candidate carrier is second countable through its
finite coordinate embedding. -/
noncomputable instance
    finiteAdelicCliffordSpinCandidateGroupSecondCountableTopology
    (V : RationalQuadraticSpaceMatrix n) :
    SecondCountableTopology V.FiniteAdelicCliffordSpinCandidateGroup := by
  letI : SecondCountableTopology (Finset (Fin n) → RationalFiniteAdele) :=
    TopologicalSpace.instSecondCountableTopologyForallOfCountable
  letI : SecondCountableTopology
      (Matrix (Fin n) (Fin n) RationalFiniteAdele) :=
    TopologicalSpace.instSecondCountableTopologyForallOfCountable
  exact
    (V.cliffordSpinCandidatePointCoordinateMap_isEmbedding RationalFiniteAdele)
      |>.secondCountableTopology

private theorem haar_comap_genuineBlock
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    Measure.IsHaarMeasure (V.finiteAdelicCliffordSpinCandidateCoherentGroupMeasure.comap
      (Subtype.val : V.FiniteAdelicCliffordSpinCandidateGenuineAdmissiblePrincipalBlock S → _)) := by
  change Measure.IsHaarMeasure (V.finiteAdelicCliffordSpinCandidateCoherentGroupMeasure.comap
    (V.finiteAdelicCliffordSpinCandidateGenuineAdmissiblePrincipalBlockInclusionHom S))
  rw [V.finiteAdelicCliffordSpinCandidateCoherentGroupMeasure_comap_genuineBlock]
  exact V.finiteAdelicCliffordSpinCandidateCoherentGenuineAdmissiblePrincipalBlockMeasure_isHaarMeasure S

/-- Exact recovery on the open Haar blocks makes the directed full measure
locally finite. -/
instance finiteAdelicCliffordSpinCandidateCoherentGroupMeasure_isLocallyFinite
    (V : RationalQuadraticSpaceMatrix n) :
    IsLocallyFiniteMeasure
      V.finiteAdelicCliffordSpinCandidateCoherentGroupMeasure := by
  refine isLocallyFiniteMeasure_of_comap_indexed_open_cover _ _
    (V.isOpen_finiteAdelicCliffordSpinCandidateGenuineAdmissiblePrincipalBlock)
    (V.exists_mem_finiteAdelicCliffordSpinCandidateGenuineAdmissiblePrincipalBlock) ?_
  intro S
  letI : LocallyCompactSpace (V.FiniteAdelicCliffordSpinCandidateGenuineAdmissiblePrincipalBlock S) :=
    V.finiteAdelicCliffordSpinCandidateGenuineAdmissiblePrincipalBlockLocallyCompactSpace S
  letI := haar_comap_genuineBlock V S
  exact inferInstanceAs (IsLocallyFiniteMeasure (V.finiteAdelicCliffordSpinCandidateCoherentGroupMeasure.comap
    (Subtype.val : V.FiniteAdelicCliffordSpinCandidateGenuineAdmissiblePrincipalBlock S → _)))

/-- The directed full measure is positive on every nonempty open set. -/
theorem finiteAdelicCliffordSpinCandidateCoherentGroupMeasure_isOpenPosMeasure
    (V : RationalQuadraticSpaceMatrix n) :
    Measure.IsOpenPosMeasure
      V.finiteAdelicCliffordSpinCandidateCoherentGroupMeasure := by
  exact isOpenPosMeasure_of_comap_indexed_open_cover _ _
    (V.isOpen_finiteAdelicCliffordSpinCandidateGenuineAdmissiblePrincipalBlock)
    (V.exists_mem_finiteAdelicCliffordSpinCandidateGenuineAdmissiblePrincipalBlock)
    (fun S => (haar_comap_genuineBlock V S).toIsOpenPosMeasure)

/-- The directed finite-adelic Spin measure is a genuine Haar measure at its
explicit coherent block scale. -/
theorem finiteAdelicCliffordSpinCandidateCoherentGroupMeasure_isHaarMeasure
    (V : RationalQuadraticSpaceMatrix n) :
    Measure.IsHaarMeasure
      V.finiteAdelicCliffordSpinCandidateCoherentGroupMeasure := by
  letI : IsLocallyFiniteMeasure
      V.finiteAdelicCliffordSpinCandidateCoherentGroupMeasure :=
    V.finiteAdelicCliffordSpinCandidateCoherentGroupMeasure_isLocallyFinite
  refine
    { toIsMulLeftInvariant :=
        V.finiteAdelicCliffordSpinCandidateCoherentGroupMeasure_isMulLeftInvariant
      toIsOpenPosMeasure :=
        V.finiteAdelicCliffordSpinCandidateCoherentGroupMeasure_isOpenPosMeasure
      lt_top_of_isCompact := fun _K hK =>
        hK.measure_lt_top_of_nhdsWithin fun _ _ =>
          V.finiteAdelicCliffordSpinCandidateCoherentGroupMeasure.finiteAt_nhdsWithin
            _ _ }

/-- Second countability and local finiteness make the directed measure
sigma-finite. -/
instance finiteAdelicCliffordSpinCandidateCoherentGroupMeasure_isSigmaFinite
    (V : RationalQuadraticSpaceMatrix n) :
    SigmaFinite V.finiteAdelicCliffordSpinCandidateCoherentGroupMeasure := by
  exact sigmaFinite_of_locallyFinite

/-- The directed finite-adelic Spin Haar measure is regular. -/
theorem finiteAdelicCliffordSpinCandidateCoherentGroupMeasure_regular
    (V : RationalQuadraticSpaceMatrix n) :
    Measure.Regular V.finiteAdelicCliffordSpinCandidateCoherentGroupMeasure := by
  letI : RegularSpace V.FiniteAdelicCliffordSpinCandidateGroup :=
    IsTopologicalGroup.regularSpace V.FiniteAdelicCliffordSpinCandidateGroup
  letI : TopologicalSpace.PseudoMetrizableSpace
      V.FiniteAdelicCliffordSpinCandidateGroup :=
    TopologicalSpace.PseudoMetrizableSpace.of_regularSpace_secondCountableTopology
      V.FiniteAdelicCliffordSpinCandidateGroup
  exact
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure
      V.finiteAdelicCliffordSpinCandidateCoherentGroupMeasure

end RationalQuadraticSpaceMatrix
