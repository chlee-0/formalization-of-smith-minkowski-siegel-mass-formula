import SMSFormula.RationalCliffordSpinCandidateFiniteAdelicMixedPrincipalBlockEmbedding
import SMSFormula.RationalCliffordSpinCandidateFiniteAdelicLocalCompactness
import SMSFormula.HaarMeasureEqOfApplyEq
import SMSFormula.InfinitePiSubtypeProdPartition

/-!
# Measure transitions for mixed finite-adelic principal-block cylinders

For finite exceptional sets `S ⊆ T`, comapping the `T` mixed-block cylinder
along the direct block embedding gives the literal transition volume times the
`S` mixed-block cylinder.

Both sides are Haar measures on the `S` block: the raw cylinders are Haar
(local chart-glued Haar factors and the compact normalized tail), and the
transition is a group homomorphism and an open embedding.  Haar uniqueness
(`MeasureTheory.Measure.eq_of_isHaarMeasure_of_apply_eq`) then reduces the
transition to one calibration set: a compact identity neighbourhood at every
exceptional place of `S`.  Its image in the `T` block is integral exactly at
the new exceptional places, so its two masses differ by the literal product
of the new integral volumes.  No global finite-adelic measure, coherence or
Tamagawa statement is used.
-/

noncomputable section

open MeasureTheory
open Topology
open scoped BigOperators ENNReal

namespace MeasureTheory.Measure

variable {ι : Type*} {X : ι → Type*}
  [∀ i, MeasurableSpace (X i)]

/-- Splitting the coordinates of an infinite product of probability measures
by a decidable predicate is measure preserving
(`Measure.measurePreserving_infinitePiEquivPiSubtypeProd` under this module's name). -/
theorem measurePreserving_cliffordSpinCandidateInfinitePiEquivPiSubtypeProd
    (μ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)]
    (p : ι → Prop) [DecidablePred p] :
    MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd X p)
      (Measure.infinitePi μ)
      ((Measure.infinitePi fun i : Subtype p => μ i).prod
        (Measure.infinitePi fun i : {i // ¬ p i} => μ i)) :=
  measurePreserving_infinitePiEquivPiSubtypeProd μ p

end MeasureTheory.Measure

namespace RationalQuadraticSpaceMatrix

variable {n : ℕ}

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 2000000

local instance cliffordSpinCandidateMixedPrincipalBlockCylinderTransitionDecidableEq :
    DecidableEq (IsDedekindDomain.HeightOneSpectrum ℤ) :=
  Classical.decEq _

local instance cliffordSpinCandidateMixedPrincipalBlockCylinderTransitionPrimeFact
    (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    Fact (Nat.Prime (Rat.HeightOneSpectrum.primesEquiv v).1) :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩

local instance cliffordSpinCandidateMixedPrincipalBlockCylinderTransitionGroupMeasurableSpace
    (V : RationalQuadraticSpaceMatrix n)
    (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    MeasurableSpace (V.HeightOnePadicCliffordSpinCandidateGroup v) :=
  borel _

local instance cliffordSpinCandidateMixedPrincipalBlockCylinderTransitionGroupBorelSpace
    (V : RationalQuadraticSpaceMatrix n)
    (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    BorelSpace (V.HeightOnePadicCliffordSpinCandidateGroup v) :=
  ⟨rfl⟩

local instance cliffordSpinCandidateMixedPrincipalBlockCylinderTransitionGroupSecondCountable
    (V : RationalQuadraticSpaceMatrix n)
    (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    SecondCountableTopology
      (V.HeightOnePadicCliffordSpinCandidateGroup v) := by
  infer_instance

local instance cliffordSpinCandidateMixedPrincipalBlockCylinderTransitionIntegralSecondCountable
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ))
    (v : V.CliffordSpinCandidateAdmissibleIntegralPlace S) :
    SecondCountableTopology
      (V.FiniteAdelicCliffordSpinCandidateAdmissibleIntegralLocalFactor S v) :=
  TopologicalSpace.Subtype.secondCountableTopology _

local instance cliffordSpinCandidateMixedPrincipalBlockCylinderTransitionIntegralBorelSpace
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ))
    (v : V.CliffordSpinCandidateAdmissibleIntegralPlace S) :
    BorelSpace
      (V.FiniteAdelicCliffordSpinCandidateAdmissibleIntegralLocalFactor S v) :=
  Subtype.borelSpace _

local instance cliffordSpinCandidateMixedPrincipalBlockCylinderTransitionLocalFactorSecondCountable
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ))
    (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    SecondCountableTopology
      (V.FiniteAdelicCliffordSpinCandidateAdmissiblePrincipalBlockLocalFactor S v) :=
  TopologicalSpace.Subtype.secondCountableTopology _

local instance cliffordSpinCandidateMixedPrincipalBlockCylinderTransitionLocalFactorBorelSpace
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ))
    (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    BorelSpace
      (V.FiniteAdelicCliffordSpinCandidateAdmissiblePrincipalBlockLocalFactor S v) :=
  Subtype.borelSpace _

local instance cliffordSpinCandidateMixedPrincipalBlockCylinderTransitionExceptionalSecondCountable
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    SecondCountableTopology
      (V.FiniteAdelicCliffordSpinCandidateAdmissibleExceptionalProduct S) :=
  TopologicalSpace.instSecondCountableTopologyForallOfCountable

local instance cliffordSpinCandidateMixedPrincipalBlockCylinderTransitionExceptionalBorelSpace
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    BorelSpace
      (V.FiniteAdelicCliffordSpinCandidateAdmissibleExceptionalProduct S) :=
  Pi.borelSpace

local instance cliffordSpinCandidateMixedPrincipalBlockCylinderTransitionTailSecondCountable
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    SecondCountableTopology
      (V.FiniteAdelicCliffordSpinCandidateAdmissibleIntegralTail S) :=
  TopologicalSpace.instSecondCountableTopologyForallOfCountable

local instance cliffordSpinCandidateMixedPrincipalBlockCylinderTransitionTailBorelSpace
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    BorelSpace
      (V.FiniteAdelicCliffordSpinCandidateAdmissibleIntegralTail S) :=
  Pi.borelSpace

local instance cliffordSpinCandidateMixedPrincipalBlockCylinderTransitionMixedSecondCountable
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    SecondCountableTopology
      (V.FiniteAdelicCliffordSpinCandidateAdmissibleMixedPrincipalBlock S) :=
  TopologicalSpace.instSecondCountableTopologyForallOfCountable

local instance cliffordSpinCandidateMixedPrincipalBlockCylinderTransitionMixedBorelSpace
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    BorelSpace
      (V.FiniteAdelicCliffordSpinCandidateAdmissibleMixedPrincipalBlock S) :=
  Pi.borelSpace

/-! ## Raw block Haar measures -/

/-- The finite exceptional product is Haar for the componentwise group law. -/
theorem
    finiteAdelicCliffordSpinCandidateAdmissibleExceptionalProductMeasure_isHaarMeasure
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    Measure.IsHaarMeasure
      (V.finiteAdelicCliffordSpinCandidateAdmissibleExceptionalProductMeasure
        S) := by
  letI (v : {v // v ∈ V.cliffordSpinCandidateAdmissibleExceptionalPlaces S}) :
      Measure.IsHaarMeasure
        (V.heightOnePadicCliffordSpinCandidateChartGluedGroupMeasure v.1) :=
    V.heightOnePadicCliffordSpinCandidateChartGluedGroupMeasure_isHaarMeasure
      v.1
  unfold
    finiteAdelicCliffordSpinCandidateAdmissibleExceptionalProductMeasure
  exact Measure.pi.isHaarMeasure _

/-- The normalized integral tail is Haar on its compact product group. -/
theorem
    finiteAdelicCliffordSpinCandidateAdmissibleNormalizedIntegralTailMeasure_isHaarMeasure
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    Measure.IsHaarMeasure
      (V.finiteAdelicCliffordSpinCandidateAdmissibleNormalizedIntegralTailMeasure
        S) := by
  letI (v : V.CliffordSpinCandidateAdmissibleIntegralPlace S) :
      CompactSpace
        (V.FiniteAdelicCliffordSpinCandidateAdmissibleIntegralLocalFactor S v) :=
    V.finiteAdelicCliffordSpinCandidateAdmissiblePrincipalBlockLocalFactorCompactSpace
      S v.1 v.2
  letI : CompactSpace
      (V.FiniteAdelicCliffordSpinCandidateAdmissibleIntegralTail S) := by
    infer_instance
  letI : Measure.IsMulLeftInvariant
      (V.finiteAdelicCliffordSpinCandidateAdmissibleNormalizedIntegralTailMeasure
        S) :=
    V.finiteAdelicCliffordSpinCandidateAdmissibleNormalizedIntegralTailMeasure_isMulLeftInvariant
      S
  apply Measure.isHaarMeasure_of_isCompact_nonempty_interior
    (V.finiteAdelicCliffordSpinCandidateAdmissibleNormalizedIntegralTailMeasure
      S) Set.univ
  · exact isCompact_univ
  · rw [interior_univ]
    exact Set.univ_nonempty
  · simp
  · simp

/-- The exceptional Haar product times the compact normalized tail is Haar. -/
theorem
    finiteAdelicCliffordSpinCandidateAdmissibleExceptionalTailCylinderSourceMeasure_isHaarMeasure
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    Measure.IsHaarMeasure
      (V.finiteAdelicCliffordSpinCandidateAdmissibleExceptionalTailCylinderSourceMeasure
        S) := by
  letI : Measure.IsHaarMeasure
      (V.finiteAdelicCliffordSpinCandidateAdmissibleExceptionalProductMeasure
        S) :=
    V.finiteAdelicCliffordSpinCandidateAdmissibleExceptionalProductMeasure_isHaarMeasure
      S
  letI : Measure.IsHaarMeasure
      (V.finiteAdelicCliffordSpinCandidateAdmissibleNormalizedIntegralTailMeasure
        S) :=
    V.finiteAdelicCliffordSpinCandidateAdmissibleNormalizedIntegralTailMeasure_isHaarMeasure
      S
  letI : SigmaFinite
      (V.finiteAdelicCliffordSpinCandidateAdmissibleExceptionalProductMeasure
        S) :=
    V.finiteAdelicCliffordSpinCandidateAdmissibleExceptionalProductMeasure_isSigmaFinite
      S
  letI : SFinite
      (V.finiteAdelicCliffordSpinCandidateAdmissibleExceptionalProductMeasure
        S) := by
    infer_instance
  letI : IsProbabilityMeasure
      (V.finiteAdelicCliffordSpinCandidateAdmissibleNormalizedIntegralTailMeasure
        S) :=
    V.finiteAdelicCliffordSpinCandidateAdmissibleNormalizedIntegralTailMeasure_isProbability
      S
  letI : IsFiniteMeasure
      (V.finiteAdelicCliffordSpinCandidateAdmissibleNormalizedIntegralTailMeasure
        S) := by
    infer_instance
  letI : SFinite
      (V.finiteAdelicCliffordSpinCandidateAdmissibleNormalizedIntegralTailMeasure
        S) := by
    infer_instance
  unfold
    finiteAdelicCliffordSpinCandidateAdmissibleExceptionalTailCylinderSourceMeasure
  exact Measure.prod.instIsHaarMeasure
    (V.finiteAdelicCliffordSpinCandidateAdmissibleExceptionalProductMeasure S)
    (V.finiteAdelicCliffordSpinCandidateAdmissibleNormalizedIntegralTailMeasure S)

/-- The raw mixed-block cylinder is Haar after multiplicative homeomorphic
transport. -/
theorem
    finiteAdelicCliffordSpinCandidateAdmissibleMixedPrincipalBlockCylinderMeasure_isHaarMeasure
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    Measure.IsHaarMeasure
      (V.finiteAdelicCliffordSpinCandidateAdmissibleMixedPrincipalBlockCylinderMeasure
        S) := by
  letI : Measure.IsHaarMeasure
      (V.finiteAdelicCliffordSpinCandidateAdmissibleExceptionalTailCylinderSourceMeasure
        S) :=
    V.finiteAdelicCliffordSpinCandidateAdmissibleExceptionalTailCylinderSourceMeasure_isHaarMeasure
      S
  unfold
    finiteAdelicCliffordSpinCandidateAdmissibleMixedPrincipalBlockCylinderMeasure
  change Measure.IsHaarMeasure
    (Measure.map
      (V.finiteAdelicCliffordSpinCandidateAdmissibleExceptionalTailMixedContinuousMulEquiv
        S)
      (V.finiteAdelicCliffordSpinCandidateAdmissibleExceptionalTailCylinderSourceMeasure
        S))
  infer_instance

/-! ## Calibration of the transition by Haar uniqueness -/

/-- A mixed-block cylinder evaluates on a rectangle over the exceptional
places to the literal product of the local chart-glued masses. -/
private theorem mixedCylinderMeasure_exceptionalRectangle
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ))
    (A : ∀ v : IsDedekindDomain.HeightOneSpectrum ℤ,
      Set (V.HeightOnePadicCliffordSpinCandidateGroup v)) :
    V.finiteAdelicCliffordSpinCandidateAdmissibleMixedPrincipalBlockCylinderMeasure S
        {g | ∀ v (_ : v ∈ V.cliffordSpinCandidateAdmissibleExceptionalPlaces S),
          (g v).1 ∈ A v} =
      ∏ v : {v // v ∈ V.cliffordSpinCandidateAdmissibleExceptionalPlaces S},
        V.heightOnePadicCliffordSpinCandidateChartGluedGroupMeasure v.1 (A v.1) := by
  letI : IsProbabilityMeasure
      (V.finiteAdelicCliffordSpinCandidateAdmissibleNormalizedIntegralTailMeasure
        S) :=
    V.finiteAdelicCliffordSpinCandidateAdmissibleNormalizedIntegralTailMeasure_isProbability
      S
  let e := V.finiteAdelicCliffordSpinCandidateAdmissibleExceptionalTailMixedHomeomorph S
  have hpre :
      e ⁻¹' {g | ∀ v (_ : v ∈ V.cliffordSpinCandidateAdmissibleExceptionalPlaces S),
          (g v).1 ∈ A v} =
        Set.pi Set.univ
            (fun v : {v // v ∈ V.cliffordSpinCandidateAdmissibleExceptionalPlaces S} =>
              A v.1) ×ˢ Set.univ := by
    ext x
    have happly :
        ∀ v (hv : v ∈ V.cliffordSpinCandidateAdmissibleExceptionalPlaces S),
          (e x v).1 = x.1 ⟨v, hv⟩ := fun v hv =>
      V.finiteAdelicCliffordSpinCandidateAdmissibleExceptionalTailToMixed_apply_mem
        S x v hv
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_prod, Set.mem_pi,
      Set.mem_univ, true_implies, and_true]
    constructor
    · intro h v
      simpa only [happly v.1 v.2] using h v.1 v.2
    · intro h v hv
      rw [happly v hv]
      exact h ⟨v, hv⟩
  unfold finiteAdelicCliffordSpinCandidateAdmissibleMixedPrincipalBlockCylinderMeasure
  change Measure.map e.toMeasurableEquiv _ _ = _
  rw [MeasurableEquiv.map_apply]
  change
    V.finiteAdelicCliffordSpinCandidateAdmissibleExceptionalTailCylinderSourceMeasure S
      (e ⁻¹' _) = _
  rw [hpre,
    finiteAdelicCliffordSpinCandidateAdmissibleExceptionalTailCylinderSourceMeasure,
    Measure.prod_prod,
    finiteAdelicCliffordSpinCandidateAdmissibleExceptionalProductMeasure_pi,
    measure_univ, mul_one]

/-! ## Exact mixed-cylinder transition -/

/-- Comapping the `T` direct mixed-block cylinder along the literal
componentwise block embedding gives the literal transition volume times the
`S` cylinder. -/
theorem
    finiteAdelicCliffordSpinCandidateAdmissibleMixedPrincipalBlockCylinderMeasure_comap_transition
    (V : RationalQuadraticSpaceMatrix n)
    (S T : Finset (IsDedekindDomain.HeightOneSpectrum ℤ))
    (hST : S ⊆ T) :
    (V.finiteAdelicCliffordSpinCandidateAdmissibleMixedPrincipalBlockCylinderMeasure T).comap
        (V.finiteAdelicCliffordSpinCandidateAdmissibleMixedPrincipalBlockTransitionEmbeddingHom
          S T hST) =
      V.finiteAdelicCliffordSpinCandidateAdmissibleTransitionVolume S T •
        V.finiteAdelicCliffordSpinCandidateAdmissibleMixedPrincipalBlockCylinderMeasure S := by
  classical
  letI := V.finiteAdelicCliffordSpinCandidateAdmissibleMixedPrincipalBlockLocallyCompactSpace S
  letI (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
      Measure.IsHaarMeasure (V.heightOnePadicCliffordSpinCandidateChartGluedGroupMeasure v) :=
    V.heightOnePadicCliffordSpinCandidateChartGluedGroupMeasure_isHaarMeasure v
  letI := V.finiteAdelicCliffordSpinCandidateAdmissibleMixedPrincipalBlockCylinderMeasure_isHaarMeasure T
  letI := V.finiteAdelicCliffordSpinCandidateAdmissibleMixedPrincipalBlockCylinderMeasure_isHaarMeasure S
  have hE :
      V.cliffordSpinCandidateAdmissibleExceptionalPlaces S ⊆
        V.cliffordSpinCandidateAdmissibleExceptionalPlaces T :=
    V.cliffordSpinCandidateAdmissibleExceptionalPlaces_mono hST
  have hOpen :
      IsOpenEmbedding
        (V.finiteAdelicCliffordSpinCandidateAdmissibleMixedPrincipalBlockTransitionEmbeddingHom
          S T hST) :=
    V.finiteAdelicCliffordSpinCandidateAdmissibleMixedPrincipalBlockTransitionEmbedding_isOpenEmbedding
      S T hST
  -- The transition scalar is a nonzero finite product of good-place volumes.
  have hc0 : V.finiteAdelicCliffordSpinCandidateAdmissibleTransitionVolume S T ≠ 0 := by
    unfold finiteAdelicCliffordSpinCandidateAdmissibleTransitionVolume
    exact Finset.prod_ne_zero_iff.mpr fun v _ =>
      V.heightOnePadicCliffordSpinCandidateChartGluedIntegralVolume_ne_zero S
        ⟨v.1, (Finset.mem_sdiff.mp v.2).2⟩
  have hctop : V.finiteAdelicCliffordSpinCandidateAdmissibleTransitionVolume S T ≠ ⊤ := by
    unfold finiteAdelicCliffordSpinCandidateAdmissibleTransitionVolume
    exact ENNReal.prod_ne_top fun v _ =>
      V.heightOnePadicCliffordSpinCandidateChartGluedIntegralVolume_ne_top v.1
  letI : ((V.finiteAdelicCliffordSpinCandidateAdmissibleMixedPrincipalBlockCylinderMeasure
      T).comap
        (V.finiteAdelicCliffordSpinCandidateAdmissibleMixedPrincipalBlockTransitionEmbeddingHom
          S T hST)).IsHaarMeasure :=
    Measure.IsHaarMeasure.comap (mH := inferInstance) _ hOpen
  letI : (V.finiteAdelicCliffordSpinCandidateAdmissibleTransitionVolume S T •
      V.finiteAdelicCliffordSpinCandidateAdmissibleMixedPrincipalBlockCylinderMeasure
        S).IsHaarMeasure :=
    Measure.IsHaarMeasure.smul _ hc0 hctop
  -- Calibration: compact identity neighbourhoods at the exceptional places.
  choose C hCc hCn using fun v : IsDedekindDomain.HeightOneSpectrum ℤ =>
    exists_compact_mem_nhds (1 : V.HeightOnePadicCliffordSpinCandidateGroup v)
  let D : ∀ v : IsDedekindDomain.HeightOneSpectrum ℤ,
      Set (V.HeightOnePadicCliffordSpinCandidateGroup v) := fun v =>
    if v ∈ V.cliffordSpinCandidateAdmissibleExceptionalPlaces S then C v
    else {g | V.HeightOnePadicCliffordSpinCandidateIsIntegral v g}
  have himage :
      (V.finiteAdelicCliffordSpinCandidateAdmissibleMixedPrincipalBlockTransitionEmbeddingHom
          S T hST) ''
          {g | ∀ v (_ : v ∈ V.cliffordSpinCandidateAdmissibleExceptionalPlaces S),
            (g v).1 ∈ C v} =
        {g | ∀ v (_ : v ∈ V.cliffordSpinCandidateAdmissibleExceptionalPlaces T),
          (g v).1 ∈ D v} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp only [Set.mem_setOf_eq] at hx ⊢
      intro v _
      by_cases hvS : v ∈ V.cliffordSpinCandidateAdmissibleExceptionalPlaces S
      · simp only [D, if_pos hvS]
        exact hx v hvS
      · simp only [D, if_neg hvS]
        exact (x v).2 hvS
    · intro hy
      simp only [Set.mem_setOf_eq] at hy
      refine ⟨fun v => ⟨(y v).1, fun hvS => ?_⟩, fun v hv => ?_, ?_⟩
      · by_cases hvT : v ∈ V.cliffordSpinCandidateAdmissibleExceptionalPlaces T
        · have h := hy v hvT
          simp only [D, if_neg hvS] at h
          exact h
        · exact (y v).2 hvT
      · show (y v).1 ∈ C v
        have h := hy v (hE hv)
        simp only [D, if_pos hv] at h
        exact h
      · funext v
        apply Subtype.ext
        rfl
  have hK :
      V.finiteAdelicCliffordSpinCandidateAdmissibleMixedPrincipalBlockCylinderMeasure S
          {g | ∀ v (_ : v ∈ V.cliffordSpinCandidateAdmissibleExceptionalPlaces S),
            (g v).1 ∈ C v} =
        ∏ v : {v // v ∈ V.cliffordSpinCandidateAdmissibleExceptionalPlaces S},
          V.heightOnePadicCliffordSpinCandidateChartGluedGroupMeasure v.1 (C v.1) :=
    mixedCylinderMeasure_exceptionalRectangle V S C
  have hK0 :
      (∏ v : {v // v ∈ V.cliffordSpinCandidateAdmissibleExceptionalPlaces S},
        V.heightOnePadicCliffordSpinCandidateChartGluedGroupMeasure v.1 (C v.1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ =>
      (Measure.measure_pos_of_mem_nhds
        (μ := V.heightOnePadicCliffordSpinCandidateChartGluedGroupMeasure v.1) (hCn v.1)).ne'
  have hKtop :
      (∏ v : {v // v ∈ V.cliffordSpinCandidateAdmissibleExceptionalPlaces S},
        V.heightOnePadicCliffordSpinCandidateChartGluedGroupMeasure v.1 (C v.1)) ≠ ⊤ :=
    ENNReal.prod_ne_top fun v _ => (hCc v.1).measure_lt_top.ne
  refine Measure.eq_of_isHaarMeasure_of_apply_eq _ _
    (E := {g | ∀ v (_ : v ∈ V.cliffordSpinCandidateAdmissibleExceptionalPlaces S),
      (g v).1 ∈ C v}) ?_ ?_ ?_
  · rw [Measure.smul_apply, smul_eq_mul, hK]
    exact mul_ne_zero hc0 hK0
  · rw [Measure.smul_apply, smul_eq_mul, hK]
    exact ENNReal.mul_ne_top hctop hKtop
  · rw [hOpen.measurableEmbedding.comap_apply, himage,
      mixedCylinderMeasure_exceptionalRectangle V T D, Measure.smul_apply,
      smul_eq_mul, hK,
      finiteAdelicCliffordSpinCandidateAdmissibleTransitionVolume_eq_prod_sdiff]
    rw [Finset.prod_coe_sort (s := V.cliffordSpinCandidateAdmissibleExceptionalPlaces T)
        (f := fun v => V.heightOnePadicCliffordSpinCandidateChartGluedGroupMeasure v (D v)),
      Finset.prod_coe_sort (s := V.cliffordSpinCandidateAdmissibleExceptionalPlaces S)
        (f := fun v => V.heightOnePadicCliffordSpinCandidateChartGluedGroupMeasure v (C v)),
      ← Finset.prod_sdiff hE]
    congr 1
    · refine Finset.prod_congr rfl fun v hv => ?_
      simp only [D, if_neg (Finset.mem_sdiff.mp hv).2]
      rfl
    · refine Finset.prod_congr rfl fun v hv => ?_
      simp only [D, if_pos hv]

end RationalQuadraticSpaceMatrix
