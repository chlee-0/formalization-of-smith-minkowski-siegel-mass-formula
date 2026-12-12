import SMSFormula.MeasureDirectedSup
import SMSFormula.RationalSpecialOrthogonalFiniteAdelicGenuinePrincipalBlockMeasure

/-!
# General finite-adelic invariant-differential measure

The genuine finite-adelic principal blocks form a directed open cover.  Their
coherently normalized differential measures map to a monotone family of
ambient measures.  The pointwise directed supremum on measurable sets is
therefore a measure, and its comap to every genuine principal block is exactly
the block measure.

The resulting finite-adelic measure is left invariant.  The proof localizes a
given translating element and a given ambient block in their union block and
uses the verified blockwise left invariance.  No unrestricted-family topology,
reference Haar rescaling, or full-adelic measure is used.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace RationalQuadraticSpaceMatrix

variable {n : ℕ}

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

local instance finiteAdelicDifferentialMeasurePrimeFact
    (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    Fact (Nat.Prime (Rat.HeightOneSpectrum.primesEquiv v).1) :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩

local instance finiteAdelicDifferentialMeasureDecidableEq :
    DecidableEq (IsDedekindDomain.HeightOneSpectrum ℤ) :=
  Classical.decEq _

local instance finiteAdelicDifferentialMeasureGroupMeasurableSpace
    (V : RationalQuadraticSpaceMatrix n)
    (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    MeasurableSpace (V.HeightOnePadicSpecialOrthogonalGroup v) :=
  borel _

local instance finiteAdelicDifferentialMeasureGroupBorelSpace
    (V : RationalQuadraticSpaceMatrix n)
    (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    BorelSpace (V.HeightOnePadicSpecialOrthogonalGroup v) :=
  ⟨rfl⟩

local instance finiteAdelicDifferentialMeasureGroupSecondCountable
    (V : RationalQuadraticSpaceMatrix n)
    (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    SecondCountableTopology
      (V.HeightOnePadicSpecialOrthogonalGroup v) :=
  PositiveDefiniteIntegralLattice.padicCayleySpecialOrthogonalGroup_secondCountable
    V.pairingMatrix (Rat.HeightOneSpectrum.primesEquiv v).1

local instance finiteAdelicDifferentialMeasureLocalFactorSecondCountable
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ))
    (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    SecondCountableTopology
      (V.FiniteAdelicSpecialOrthogonalPrincipalBlockLocalFactor S v) :=
  TopologicalSpace.Subtype.secondCountableTopology _

local instance finiteAdelicDifferentialMeasureLocalFactorBorelSpace
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ))
    (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    BorelSpace
      (V.FiniteAdelicSpecialOrthogonalPrincipalBlockLocalFactor S v) :=
  Subtype.borelSpace _

local instance finiteAdelicDifferentialMeasureMixedSecondCountable
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    SecondCountableTopology
      (V.FiniteAdelicSpecialOrthogonalMixedPrincipalBlock S) :=
  TopologicalSpace.instSecondCountableTopologyForallOfCountable

local instance finiteAdelicDifferentialMeasureMixedBorelSpace
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    BorelSpace
      (V.FiniteAdelicSpecialOrthogonalMixedPrincipalBlock S) :=
  Pi.borelSpace

local instance finiteAdelicDifferentialMeasureFiniteGroupMeasurableSpace
    (V : RationalQuadraticSpaceMatrix n) :
    MeasurableSpace V.FiniteAdelicSpecialOrthogonalGroup :=
  borel _

local instance finiteAdelicDifferentialMeasureFiniteGroupBorelSpace
    (V : RationalQuadraticSpaceMatrix n) :
    BorelSpace V.FiniteAdelicSpecialOrthogonalGroup :=
  ⟨rfl⟩

local instance finiteAdelicDifferentialMeasureGenuineMeasurableSpace
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    MeasurableSpace
      (V.FiniteAdelicSpecialOrthogonalGenuinePrincipalBlock S) :=
  borel _

local instance finiteAdelicDifferentialMeasureGenuineBorelSpace
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    BorelSpace
      (V.FiniteAdelicSpecialOrthogonalGenuinePrincipalBlock S) :=
  ⟨rfl⟩

/-! ## The directed genuine open cover -/

theorem finiteAdelicSpecialOrthogonalGenuinePrincipalBlock_mono
    (V : RationalQuadraticSpaceMatrix n)
    {S T : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)}
    (hST : S ⊆ T) :
    (V.finiteAdelicSpecialOrthogonalGenuinePrincipalBlockSubgroup S :
      Set V.FiniteAdelicSpecialOrthogonalGroup) ⊆
      V.finiteAdelicSpecialOrthogonalGenuinePrincipalBlockSubgroup T := by
  intro a ha
  change
    V.finiteAdelicSpecialOrthogonalRestrictedFamilyMulEquiv a ∈
      V.finiteAdelicSpecialOrthogonalRestrictedFamilyPrincipalBlock T
  exact
    V.finiteAdelicSpecialOrthogonalRestrictedFamilyPrincipalBlock_mono hST ha

theorem exists_mem_finiteAdelicSpecialOrthogonalGenuinePrincipalBlock
    (V : RationalQuadraticSpaceMatrix n)
    (a : V.FiniteAdelicSpecialOrthogonalGroup) :
    ∃ S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ),
      a ∈ V.finiteAdelicSpecialOrthogonalGenuinePrincipalBlockSubgroup S := by
  obtain ⟨S, hS⟩ :=
    V.exists_mem_finiteAdelicSpecialOrthogonalRestrictedFamilyPrincipalBlock
      (V.finiteAdelicSpecialOrthogonalRestrictedFamilyMulEquiv a)
  exact ⟨S, hS⟩

def finiteAdelicSpecialOrthogonalGenuinePrincipalBlockAmbientMeasure
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    Measure V.FiniteAdelicSpecialOrthogonalGroup :=
  Measure.map
    (fun a : V.FiniteAdelicSpecialOrthogonalGenuinePrincipalBlock S => a.1)
    (V.finiteAdelicSpecialOrthogonalCoherentGenuinePrincipalBlockMeasure S)

theorem finiteAdelicSpecialOrthogonalGenuinePrincipalBlockSubtypeVal_measurableEmbedding
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    MeasurableEmbedding
      (fun a : V.FiniteAdelicSpecialOrthogonalGenuinePrincipalBlock S =>
        a.1) := by
  let f :
      V.FiniteAdelicSpecialOrthogonalGenuinePrincipalBlock S →
        V.FiniteAdelicSpecialOrthogonalGroup :=
    fun a => a.1
  have hf : Topology.IsEmbedding f :=
    (V.isOpen_finiteAdelicSpecialOrthogonalGenuinePrincipalBlockSubgroup S
      |>.isOpenEmbedding_subtypeVal).isEmbedding
  apply hf.measurableEmbedding
  simpa [f] using
    (V.isOpen_finiteAdelicSpecialOrthogonalGenuinePrincipalBlockSubgroup
      S).measurableSet

theorem finiteAdelicSpecialOrthogonalGenuinePrincipalBlockAmbientMeasure_apply_image
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ))
    (s : Set (V.FiniteAdelicSpecialOrthogonalGenuinePrincipalBlock S)) :
    V.finiteAdelicSpecialOrthogonalGenuinePrincipalBlockAmbientMeasure S
        ((fun a :
          V.FiniteAdelicSpecialOrthogonalGenuinePrincipalBlock S => a.1) '' s) =
      V.finiteAdelicSpecialOrthogonalCoherentGenuinePrincipalBlockMeasure S
        s := by
  unfold finiteAdelicSpecialOrthogonalGenuinePrincipalBlockAmbientMeasure
  rw [(V.finiteAdelicSpecialOrthogonalGenuinePrincipalBlockSubtypeVal_measurableEmbedding S).map_apply]
  rw [Set.preimage_image_eq _ (V.finiteAdelicSpecialOrthogonalGenuinePrincipalBlockSubtypeVal_measurableEmbedding S).injective]

theorem finiteAdelicSpecialOrthogonalGenuinePrincipalBlockAmbientMeasure_mono
    (V : RationalQuadraticSpaceMatrix n)
    {S T : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)}
    (hST : S ⊆ T) :
    V.finiteAdelicSpecialOrthogonalGenuinePrincipalBlockAmbientMeasure S ≤ V.finiteAdelicSpecialOrthogonalGenuinePrincipalBlockAmbientMeasure T := by
  unfold finiteAdelicSpecialOrthogonalGenuinePrincipalBlockAmbientMeasure
  exact (Measure.map_le_and_comap_eq_of_transition
    (V.finiteAdelicSpecialOrthogonalGenuinePrincipalBlockSubtypeVal_measurableEmbedding T)
    (V.finiteAdelicSpecialOrthogonalGenuinePrincipalBlockInclusion_measurableEmbedding S T hST) rfl
    (V.finiteAdelicSpecialOrthogonalCoherentGenuinePrincipalBlockMeasure_comap S T hST)).1

theorem finiteAdelicSpecialOrthogonalGenuinePrincipalBlockAmbientMeasure_apply_image_of_subset
    (V : RationalQuadraticSpaceMatrix n)
    {S T : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)}
    (hST : S ⊆ T)
    (s : Set (V.FiniteAdelicSpecialOrthogonalGenuinePrincipalBlock S)) :
    V.finiteAdelicSpecialOrthogonalGenuinePrincipalBlockAmbientMeasure T
        ((fun a :
          V.FiniteAdelicSpecialOrthogonalGenuinePrincipalBlock S => a.1) '' s) =
      V.finiteAdelicSpecialOrthogonalCoherentGenuinePrincipalBlockMeasure S
        s := by
  unfold finiteAdelicSpecialOrthogonalGenuinePrincipalBlockAmbientMeasure
  rw [← (V.finiteAdelicSpecialOrthogonalGenuinePrincipalBlockSubtypeVal_measurableEmbedding S).comap_apply,
    (Measure.map_le_and_comap_eq_of_transition
    (i := fun a : V.FiniteAdelicSpecialOrthogonalGenuinePrincipalBlock S => a.1)
    (V.finiteAdelicSpecialOrthogonalGenuinePrincipalBlockSubtypeVal_measurableEmbedding T)
    (V.finiteAdelicSpecialOrthogonalGenuinePrincipalBlockInclusion_measurableEmbedding S T hST) rfl
    (V.finiteAdelicSpecialOrthogonalCoherentGenuinePrincipalBlockMeasure_comap S T hST)).2]

def finiteAdelicInvariantDifferentialGroupMeasure
    (V : RationalQuadraticSpaceMatrix n) :
    Measure V.FiniteAdelicSpecialOrthogonalGroup :=
  Measure.directedSup V.finiteAdelicSpecialOrthogonalGenuinePrincipalBlockAmbientMeasure
    (fun _ _ hST => V.finiteAdelicSpecialOrthogonalGenuinePrincipalBlockAmbientMeasure_mono hST)

theorem finiteAdelicInvariantDifferentialGroupMeasure_comap_genuineBlock
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    V.finiteAdelicInvariantDifferentialGroupMeasure.comap
        (fun a :
          V.FiniteAdelicSpecialOrthogonalGenuinePrincipalBlock S => a.1) =
      V.finiteAdelicSpecialOrthogonalCoherentGenuinePrincipalBlockMeasure S := by
  unfold finiteAdelicInvariantDifferentialGroupMeasure
  exact Measure.comap_directedSup_eq_of_apply_image _ _ (V.finiteAdelicSpecialOrthogonalGenuinePrincipalBlockSubtypeVal_measurableEmbedding S) S _
    fun _ hT s => V.finiteAdelicSpecialOrthogonalGenuinePrincipalBlockAmbientMeasure_apply_image_of_subset hT s

private theorem finiteAdelicSpecialOrthogonalGenuinePrincipalBlockAmbientMeasure_map_mul_left_le
    (V : RationalQuadraticSpaceMatrix n)
    (g : V.FiniteAdelicSpecialOrthogonalGroup)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ))
    (hg :
      g ∈ V.finiteAdelicSpecialOrthogonalGenuinePrincipalBlockSubgroup S)
    (T : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    Measure.map (fun a => g * a) (V.finiteAdelicSpecialOrthogonalGenuinePrincipalBlockAmbientMeasure T) ≤
      V.finiteAdelicSpecialOrthogonalGenuinePrincipalBlockAmbientMeasure (S ∪ T) := by
  let gU : V.FiniteAdelicSpecialOrthogonalGenuinePrincipalBlock (S ∪ T) :=
    ⟨g, V.finiteAdelicSpecialOrthogonalGenuinePrincipalBlock_mono Finset.subset_union_left hg⟩
  have hi := V.finiteAdelicSpecialOrthogonalGenuinePrincipalBlockInclusion_measurableEmbedding
    T (S ∪ T) Finset.subset_union_right
  have hmapi : Measure.map
      (V.finiteAdelicSpecialOrthogonalGenuinePrincipalBlockInclusionHom T (S ∪ T) Finset.subset_union_right)
      (V.finiteAdelicSpecialOrthogonalCoherentGenuinePrincipalBlockMeasure T) ≤
      V.finiteAdelicSpecialOrthogonalCoherentGenuinePrincipalBlockMeasure (S ∪ T) := by
    rw [← V.finiteAdelicSpecialOrthogonalCoherentGenuinePrincipalBlockMeasure_comap T (S ∪ T)
      Finset.subset_union_right, hi.map_comap]
    exact Measure.restrict_le_self
  unfold finiteAdelicSpecialOrthogonalGenuinePrincipalBlockAmbientMeasure
  exact Measure.map_map_le_of_transition hi.measurable
    continuous_subtype_val.measurable continuous_subtype_val.measurable
    (measurable_const_mul g) (measurable_const_mul gU) rfl hmapi
    (Measure.IsMulLeftInvariant.map_mul_left_eq_self gU)

instance finiteAdelicInvariantDifferentialGroupMeasure_isMulLeftInvariant
    (V : RationalQuadraticSpaceMatrix n) :
    Measure.IsMulLeftInvariant V.finiteAdelicInvariantDifferentialGroupMeasure := by
  unfold finiteAdelicInvariantDifferentialGroupMeasure
  refine Measure.directedSup_isMulLeftInvariant _ _ fun g T => ?_
  obtain ⟨S, hg⟩ := V.exists_mem_finiteAdelicSpecialOrthogonalGenuinePrincipalBlock g
  exact ⟨S ∪ T, V.finiteAdelicSpecialOrthogonalGenuinePrincipalBlockAmbientMeasure_map_mul_left_le g S hg T⟩

end RationalQuadraticSpaceMatrix
