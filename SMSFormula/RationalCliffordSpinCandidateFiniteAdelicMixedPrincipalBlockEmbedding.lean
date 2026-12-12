import SMSFormula.MeasureProdComap
import SMSFormula.RationalCliffordSpinCandidateFiniteAdelicMixedPrincipalBlockTransition
import Mathlib.Topology.Defs.Induced

/-!
# Direct embeddings between mixed finite-adelic principal blocks

For finite exceptional sets `S ⊆ T`, this module embeds the direct mixed
`S`-block into the direct mixed `T`-block without transporting any topology
through the restricted-family carrier.  Its range is the literal open
subcarrier on which every new `(V.cliffordSpinCandidateAdmissibleExceptionalPlaces T) \ (V.cliffordSpinCandidateAdmissibleExceptionalPlaces S)` coordinate remains integral.

Conjugating by the direct exceptional/tail splittings records the exact
coordinate formula: the old exceptional coordinates and common tail are
unchanged, while each new finite coordinate is included from its integral
subgroup into the full local group.

The cylinder transition uses the shared product pullback lemmas for
measurable embeddings and sigma-finite measures.
-/

open MeasureTheory

namespace MeasureTheory.Measure

variable {α β γ δ : Type*}
  [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace γ] [MeasurableSpace δ]

/-- Comapping a product measure along the product of two measurable embeddings
is the product of the two comapped measures. -/
theorem comap_prodMap_cliffordSpinCandidate
    {f : α → β} {g : γ → δ}
    (hf : MeasurableEmbedding f) (hg : MeasurableEmbedding g)
    (μ : Measure β) (ν : Measure δ)
    [SigmaFinite μ] [SigmaFinite ν]
    [SigmaFinite (μ.comap f)] [SigmaFinite (ν.comap g)] :
    (μ.prod ν).comap (Prod.map f g) =
      (μ.comap f).prod (ν.comap g) := comap_prodMap hf hg μ ν

end MeasureTheory.Measure

namespace RationalQuadraticSpaceMatrix

noncomputable section

variable {n : ℕ}

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 2000000

local instance cliffordSpinCandidateMixedPrincipalBlockEmbeddingDecidableEq :
    DecidableEq (IsDedekindDomain.HeightOneSpectrum ℤ) :=
  Classical.decEq _

local instance cliffordSpinCandidateMixedPrincipalBlockEmbeddingPrimeFact
    (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    Fact (Nat.Prime (Rat.HeightOneSpectrum.primesEquiv v).1) :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩

local instance cliffordSpinCandidateMixedPrincipalBlockEmbeddingGroupMeasurableSpace
    (V : RationalQuadraticSpaceMatrix n)
    (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    MeasurableSpace (V.HeightOnePadicCliffordSpinCandidateGroup v) :=
  borel _

local instance cliffordSpinCandidateMixedPrincipalBlockEmbeddingGroupBorelSpace
    (V : RationalQuadraticSpaceMatrix n)
    (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
  BorelSpace (V.HeightOnePadicCliffordSpinCandidateGroup v) :=
  ⟨rfl⟩

local instance cliffordSpinCandidateMixedPrincipalBlockEmbeddingGroupSecondCountable
    (V : RationalQuadraticSpaceMatrix n)
    (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    SecondCountableTopology
      (V.HeightOnePadicCliffordSpinCandidateGroup v) := by
  infer_instance

local instance cliffordSpinCandidateMixedPrincipalBlockEmbeddingIntegralSecondCountable
    (V : RationalQuadraticSpaceMatrix n)
    (S T : Finset (IsDedekindDomain.HeightOneSpectrum ℤ))
    (v : {v // v ∈
      (V.cliffordSpinCandidateAdmissibleExceptionalPlaces T) \
        (V.cliffordSpinCandidateAdmissibleExceptionalPlaces S)}) :
    SecondCountableTopology
      (V.FiniteAdelicCliffordSpinCandidateAdmissibleIntegralLocalFactor S
        ⟨v.1, (Finset.mem_sdiff.mp v.2).2⟩) :=
  TopologicalSpace.Subtype.secondCountableTopology _

local instance cliffordSpinCandidateMixedPrincipalBlockEmbeddingIntegralBorelSpace
    (V : RationalQuadraticSpaceMatrix n)
    (S T : Finset (IsDedekindDomain.HeightOneSpectrum ℤ))
    (v : {v // v ∈
      (V.cliffordSpinCandidateAdmissibleExceptionalPlaces T) \
        (V.cliffordSpinCandidateAdmissibleExceptionalPlaces S)}) :
    BorelSpace
      (V.FiniteAdelicCliffordSpinCandidateAdmissibleIntegralLocalFactor S
        ⟨v.1, (Finset.mem_sdiff.mp v.2).2⟩) :=
  Subtype.borelSpace _

local instance cliffordSpinCandidateMixedPrincipalBlockEmbeddingLocalFactorSecondCountable
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ))
    (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    SecondCountableTopology
      (V.FiniteAdelicCliffordSpinCandidateAdmissiblePrincipalBlockLocalFactor S v) :=
  TopologicalSpace.Subtype.secondCountableTopology _

local instance cliffordSpinCandidateMixedPrincipalBlockEmbeddingLocalFactorBorelSpace
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ))
    (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    BorelSpace
      (V.FiniteAdelicCliffordSpinCandidateAdmissiblePrincipalBlockLocalFactor S v) :=
  Subtype.borelSpace _

local instance cliffordSpinCandidateMixedPrincipalBlockEmbeddingMixedSecondCountable
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    SecondCountableTopology
      (V.FiniteAdelicCliffordSpinCandidateAdmissibleMixedPrincipalBlock S) :=
  TopologicalSpace.instSecondCountableTopologyForallOfCountable

local instance cliffordSpinCandidateMixedPrincipalBlockEmbeddingMixedBorelSpace
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    BorelSpace
      (V.FiniteAdelicCliffordSpinCandidateAdmissibleMixedPrincipalBlock S) :=
  Pi.borelSpace

/-! ## The direct mixed-block embedding -/

/-- Direct componentwise inclusion of the mixed `S`-block into the mixed
`T`-block for `S ⊆ T`.  The underlying local matrix is unchanged. -/
def finiteAdelicCliffordSpinCandidateAdmissibleMixedPrincipalBlockTransitionEmbeddingHom
    (V : RationalQuadraticSpaceMatrix n)
    (S T : Finset (IsDedekindDomain.HeightOneSpectrum ℤ))
    (hST : S ⊆ T) :
    V.FiniteAdelicCliffordSpinCandidateAdmissibleMixedPrincipalBlock S →*
      V.FiniteAdelicCliffordSpinCandidateAdmissibleMixedPrincipalBlock T where
  toFun g v :=
    ⟨(g v).1, fun hvT => (g v).2 (fun hvS =>
      hvT
        (V.cliffordSpinCandidateAdmissibleExceptionalPlaces_mono hST hvS))⟩
  map_one' := by
    funext v
    apply Subtype.ext
    rfl
  map_mul' := by
    intro g h
    funext v
    apply Subtype.ext
    rfl

/-- The direct transition embedding is literally the identity on every
underlying local Clifford--Spin candidate component. -/
@[simp]
theorem finiteAdelicCliffordSpinCandidateAdmissibleMixedPrincipalBlockTransitionEmbeddingHom_apply
    (V : RationalQuadraticSpaceMatrix n)
    (S T : Finset (IsDedekindDomain.HeightOneSpectrum ℤ))
    (hST : S ⊆ T)
    (g : V.FiniteAdelicCliffordSpinCandidateAdmissibleMixedPrincipalBlock S)
    (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    (V.finiteAdelicCliffordSpinCandidateAdmissibleMixedPrincipalBlockTransitionEmbeddingHom
      S T hST g v).1 = (g v).1 :=
  rfl

/-- The direct mixed-block transition embedding is continuous for the
displayed dependent-product topologies. -/
theorem
    continuous_finiteAdelicCliffordSpinCandidateAdmissibleMixedPrincipalBlockTransitionEmbeddingHom
    (V : RationalQuadraticSpaceMatrix n)
    (S T : Finset (IsDedekindDomain.HeightOneSpectrum ℤ))
    (hST : S ⊆ T) :
    Continuous
      (V.finiteAdelicCliffordSpinCandidateAdmissibleMixedPrincipalBlockTransitionEmbeddingHom
        S T hST) := by
  apply continuous_pi
  intro v
  apply Continuous.subtype_mk
  exact continuous_subtype_val.comp (continuous_apply v)

/-- The literal subcarrier of the `T`-block where every new coordinate in
`(V.cliffordSpinCandidateAdmissibleExceptionalPlaces T) \ (V.cliffordSpinCandidateAdmissibleExceptionalPlaces S)` remains integral. -/
def finiteAdelicCliffordSpinCandidateAdmissibleMixedPrincipalBlockTransitionRange
    (V : RationalQuadraticSpaceMatrix n)
    (S T : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    Set (V.FiniteAdelicCliffordSpinCandidateAdmissibleMixedPrincipalBlock T) :=
  {g | ∀ v : {v // v ∈ (V.cliffordSpinCandidateAdmissibleExceptionalPlaces T) \ (V.cliffordSpinCandidateAdmissibleExceptionalPlaces S)},
    V.HeightOnePadicCliffordSpinCandidateIsIntegral v.1 (g v.1).1}

/-- The transition range is open: it imposes finitely many open integral
local-factor conditions. -/
theorem finiteAdelicCliffordSpinCandidateAdmissibleMixedPrincipalBlockTransitionRange_isOpen
    (V : RationalQuadraticSpaceMatrix n)
    (S T : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    IsOpen
      (V.finiteAdelicCliffordSpinCandidateAdmissibleMixedPrincipalBlockTransitionRange S T) := by
  rw [show
      V.finiteAdelicCliffordSpinCandidateAdmissibleMixedPrincipalBlockTransitionRange S T =
        ⋂ v : {v // v ∈ (V.cliffordSpinCandidateAdmissibleExceptionalPlaces T) \ (V.cliffordSpinCandidateAdmissibleExceptionalPlaces S)},
          {g | V.HeightOnePadicCliffordSpinCandidateIsIntegral v.1 (g v.1).1} by
    ext g
    simp [finiteAdelicCliffordSpinCandidateAdmissibleMixedPrincipalBlockTransitionRange]]
  apply isOpen_iInter_of_finite
  intro v
  change IsOpen
    ((fun g : V.FiniteAdelicCliffordSpinCandidateAdmissibleMixedPrincipalBlock T =>
      (g v.1).1) ⁻¹'
        {g | V.HeightOnePadicCliffordSpinCandidateIsIntegral v.1 g})
  exact
    (V.isOpen_heightOnePadicCliffordSpinCandidateIsIntegral v.1).preimage
      (continuous_subtype_val.comp (continuous_apply v.1))

/-- The `S`-block is directly homeomorphic to the literal integral-coordinate
range inside the `T`-block. -/
def finiteAdelicCliffordSpinCandidateAdmissibleMixedPrincipalBlockTransitionRangeHomeomorph
    (V : RationalQuadraticSpaceMatrix n)
    (S T : Finset (IsDedekindDomain.HeightOneSpectrum ℤ))
    (hST : S ⊆ T) :
    V.FiniteAdelicCliffordSpinCandidateAdmissibleMixedPrincipalBlock S ≃ₜ
      V.finiteAdelicCliffordSpinCandidateAdmissibleMixedPrincipalBlockTransitionRange S T where
  toFun g :=
    ⟨V.finiteAdelicCliffordSpinCandidateAdmissibleMixedPrincipalBlockTransitionEmbeddingHom
        S T hST g, by
      intro v
      exact (g v.1).2 (Finset.mem_sdiff.mp v.2).2⟩
  invFun g v :=
    ⟨(g.1 v).1, by
      intro hvS
      by_cases hvT : v ∈ V.cliffordSpinCandidateAdmissibleExceptionalPlaces T
      · exact g.2 ⟨v, Finset.mem_sdiff.mpr ⟨hvT, hvS⟩⟩
      · exact (g.1 v).2 hvT⟩
  left_inv := by
    intro g
    funext v
    apply Subtype.ext
    rfl
  right_inv := by
    intro g
    apply Subtype.ext
    funext v
    apply Subtype.ext
    rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro v
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (continuous_apply v)
  continuous_invFun := by
    apply continuous_pi
    intro v
    apply Continuous.subtype_mk
    exact
      continuous_subtype_val.comp
        ((continuous_apply v).comp continuous_subtype_val)

/-- The direct block transition is an open embedding, obtained from its
explicit homeomorphism onto the literal open transition range. -/
theorem
    finiteAdelicCliffordSpinCandidateAdmissibleMixedPrincipalBlockTransitionEmbedding_isOpenEmbedding
    (V : RationalQuadraticSpaceMatrix n)
    (S T : Finset (IsDedekindDomain.HeightOneSpectrum ℤ))
    (hST : S ⊆ T) :
    Topology.IsOpenEmbedding
      (V.finiteAdelicCliffordSpinCandidateAdmissibleMixedPrincipalBlockTransitionEmbeddingHom
        S T hST) :=
  (V.finiteAdelicCliffordSpinCandidateAdmissibleMixedPrincipalBlockTransitionRange_isOpen
      S T).isOpenEmbedding_subtypeVal.comp
    (V.finiteAdelicCliffordSpinCandidateAdmissibleMixedPrincipalBlockTransitionRangeHomeomorph
      S T hST).isOpenEmbedding

/-- The direct block transition is a measurable embedding. -/
theorem
    finiteAdelicCliffordSpinCandidateAdmissibleMixedPrincipalBlockTransitionEmbedding_measurableEmbedding
    (V : RationalQuadraticSpaceMatrix n)
    (S T : Finset (IsDedekindDomain.HeightOneSpectrum ℤ))
    (hST : S ⊆ T) :
    MeasurableEmbedding
      (V.finiteAdelicCliffordSpinCandidateAdmissibleMixedPrincipalBlockTransitionEmbeddingHom
        S T hST) :=
  (V.finiteAdelicCliffordSpinCandidateAdmissibleMixedPrincipalBlockTransitionEmbedding_isOpenEmbedding
    S T hST).measurableEmbedding

end

end RationalQuadraticSpaceMatrix
