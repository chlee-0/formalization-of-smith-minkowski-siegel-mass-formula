import SMSFormula.MeasureDirectedSup
import SMSFormula.RationalIdeleDifferentialGenuinePrincipalBlockOpen

/-!
# Directed differential measure on rational finite ideles

Push every coherent genuine principal-block cylinder into the common finite-
idele carrier.  Literal unchanged-point transitions make the ambient cylinders
monotone, so their directed supremum is a genuine measure.  It recovers every
block measure exactly by comap and restriction.

Identification with compact-normalized finite-idele Haar is downstream.
-/

noncomputable section

open PositiveDefiniteIntegralLattice MeasureTheory

namespace RationalQuadraticSpaceMatrix

local instance rationalIdeleFiniteMeasureDecidableEq :
    DecidableEq (IsDedekindDomain.HeightOneSpectrum ℤ) :=
  Classical.decEq _

local instance rationalIdeleFiniteMeasureAmbientMeasurableSpace :
    MeasurableSpace RationalFiniteAdeleˣ :=
  borel _

local instance rationalIdeleFiniteMeasureAmbientBorelSpace :
    BorelSpace RationalFiniteAdeleˣ :=
  ⟨rfl⟩

local instance rationalIdeleFiniteMeasureBlockBorelSpace
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    BorelSpace (RationalIdeleDifferentialGenuinePrincipalBlock S) :=
  Subtype.borelSpace _

/-- Inclusion of a genuine differential block into the common finite-idele
carrier. -/
def rationalIdeleDifferentialGenuinePrincipalBlockAmbientInclusion
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    RationalIdeleDifferentialGenuinePrincipalBlock S → RationalFiniteAdeleˣ :=
  fun x ↦ x.1

theorem continuous_rationalIdeleDifferentialGenuinePrincipalBlockAmbientInclusion
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    Continuous (rationalIdeleDifferentialGenuinePrincipalBlockAmbientInclusion S) :=
  continuous_subtype_val

/-- Ambient inclusion of a genuine differential block is a measurable
embedding. -/
theorem
    rationalIdeleDifferentialGenuinePrincipalBlockAmbientInclusion_measurableEmbedding
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    MeasurableEmbedding
      (rationalIdeleDifferentialGenuinePrincipalBlockAmbientInclusion S) :=
  (isOpen_isRationalIdeleDifferentialGenuinePrincipalBlock S)
    |>.isOpenEmbedding_subtypeVal.measurableEmbedding

/-- A block transition followed by ambient inclusion is the smaller ambient
inclusion literally. -/
@[simp]
theorem rationalIdeleDifferentialGenuinePrincipalBlockAmbientInclusion_comp_transition
    (S T : Finset (IsDedekindDomain.HeightOneSpectrum ℤ))
    (hST : S ⊆ T)
    (x : RationalIdeleDifferentialGenuinePrincipalBlock S) :
    rationalIdeleDifferentialGenuinePrincipalBlockAmbientInclusion T
        (rationalIdeleDifferentialGenuinePrincipalBlockTransition S T hST x) =
      rationalIdeleDifferentialGenuinePrincipalBlockAmbientInclusion S x :=
  rationalIdeleDifferentialGenuinePrincipalBlockTransition_val S T hST x

/-- Mapping a smaller block measure through its transition gives the larger
block measure restricted to the transition range. -/
theorem map_rationalIdeleDifferentialGenuinePrincipalBlockMeasure_transition
    (S T : Finset (IsDedekindDomain.HeightOneSpectrum ℤ))
    (hST : S ⊆ T) :
    Measure.map
        (rationalIdeleDifferentialGenuinePrincipalBlockTransition S T hST)
        (rationalIdeleDifferentialGenuinePrincipalBlockMeasure S) =
      (rationalIdeleDifferentialGenuinePrincipalBlockMeasure T).restrict
        (Set.range
          (rationalIdeleDifferentialGenuinePrincipalBlockTransition S T hST)) := by
  let j := rationalIdeleDifferentialGenuinePrincipalBlockTransition S T hST
  have hj : MeasurableEmbedding j :=
    rationalIdeleDifferentialGenuinePrincipalBlockTransition_measurableEmbedding
      S T hST
  rw [←
    rationalIdeleDifferentialGenuinePrincipalBlockMeasure_comap_transition
      S T hST]
  exact hj.map_comap _

/-- A coherent genuine block cylinder pushed into the common finite-idele
carrier. -/
def rationalIdeleDifferentialGenuinePrincipalBlockAmbientMeasure
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    Measure RationalFiniteAdeleˣ :=
  Measure.map
    (rationalIdeleDifferentialGenuinePrincipalBlockAmbientInclusion S)
    (rationalIdeleDifferentialGenuinePrincipalBlockMeasure S)

/-- Ambient differential block cylinders are monotone under enlargement of
the exceptional set. -/
theorem rationalIdeleDifferentialGenuinePrincipalBlockAmbientMeasure_mono
    {S T : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)}
    (hST : S ⊆ T) :
    rationalIdeleDifferentialGenuinePrincipalBlockAmbientMeasure S ≤
      rationalIdeleDifferentialGenuinePrincipalBlockAmbientMeasure T := by
  exact (Measure.map_le_and_comap_eq_of_transition
    (rationalIdeleDifferentialGenuinePrincipalBlockAmbientInclusion_measurableEmbedding T)
    (rationalIdeleDifferentialGenuinePrincipalBlockTransition_measurableEmbedding S T hST)
    (funext (rationalIdeleDifferentialGenuinePrincipalBlockAmbientInclusion_comp_transition S T hST))
    (rationalIdeleDifferentialGenuinePrincipalBlockMeasure_comap_transition S T hST)).1

/-- The directed differential measure assembled from all finite-exceptional
principal blocks. -/
def rationalFiniteIdeleDifferentialDirectedMeasure :
    Measure RationalFiniteAdeleˣ :=
  Measure.directedSup
    rationalIdeleDifferentialGenuinePrincipalBlockAmbientMeasure
    (fun _ _ hST ↦
      rationalIdeleDifferentialGenuinePrincipalBlockAmbientMeasure_mono hST)

/-- On measurable sets the directed measure is the literal supremum of its
finite-exceptional ambient cylinders. -/
theorem rationalFiniteIdeleDifferentialDirectedMeasure_apply
    {s : Set RationalFiniteAdeleˣ} (hs : MeasurableSet s) :
    rationalFiniteIdeleDifferentialDirectedMeasure s =
      ⨆ S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ),
        rationalIdeleDifferentialGenuinePrincipalBlockAmbientMeasure S s :=
  Measure.directedSup_apply _ _ hs

/-! ## Exact block recovery -/

/-- Every larger ambient cylinder has the same value on an image from a
smaller block. -/
theorem
    rationalIdeleDifferentialGenuinePrincipalBlockAmbientMeasure_apply_image_of_subset
    {S T : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)}
    (hST : S ⊆ T)
    (s : Set (RationalIdeleDifferentialGenuinePrincipalBlock S)) :
    rationalIdeleDifferentialGenuinePrincipalBlockAmbientMeasure T
        (rationalIdeleDifferentialGenuinePrincipalBlockAmbientInclusion S '' s) =
      rationalIdeleDifferentialGenuinePrincipalBlockMeasure S s := by
  unfold rationalIdeleDifferentialGenuinePrincipalBlockAmbientMeasure
  rw [← (rationalIdeleDifferentialGenuinePrincipalBlockAmbientInclusion_measurableEmbedding S).comap_apply,
    (Measure.map_le_and_comap_eq_of_transition
    (rationalIdeleDifferentialGenuinePrincipalBlockAmbientInclusion_measurableEmbedding T)
    (rationalIdeleDifferentialGenuinePrincipalBlockTransition_measurableEmbedding S T hST)
    (funext (rationalIdeleDifferentialGenuinePrincipalBlockAmbientInclusion_comp_transition S T hST))
    (rationalIdeleDifferentialGenuinePrincipalBlockMeasure_comap_transition S T hST)).2]

/-- Comapping the directed finite-idele measure to any principal block recovers
its coherent block measure exactly. -/
theorem rationalFiniteIdeleDifferentialDirectedMeasure_comap_genuineBlock
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    rationalFiniteIdeleDifferentialDirectedMeasure.comap
        (rationalIdeleDifferentialGenuinePrincipalBlockAmbientInclusion S) =
      rationalIdeleDifferentialGenuinePrincipalBlockMeasure S := by
  unfold rationalFiniteIdeleDifferentialDirectedMeasure
  exact Measure.comap_directedSup_eq_of_apply_image _ _ (rationalIdeleDifferentialGenuinePrincipalBlockAmbientInclusion_measurableEmbedding S) S _
    fun _ hT s => rationalIdeleDifferentialGenuinePrincipalBlockAmbientMeasure_apply_image_of_subset hT s

/-- Restricting the directed measure to a block image recovers the ambient
pushforward of that block's coherent measure. -/
theorem rationalFiniteIdeleDifferentialDirectedMeasure_restrict_genuineBlock
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    rationalFiniteIdeleDifferentialDirectedMeasure.restrict
        (Set.range
          (rationalIdeleDifferentialGenuinePrincipalBlockAmbientInclusion S)) =
      rationalIdeleDifferentialGenuinePrincipalBlockAmbientMeasure S := by
  let iS := rationalIdeleDifferentialGenuinePrincipalBlockAmbientInclusion S
  have hiS : MeasurableEmbedding iS :=
    rationalIdeleDifferentialGenuinePrincipalBlockAmbientInclusion_measurableEmbedding
      S
  calc
    rationalFiniteIdeleDifferentialDirectedMeasure.restrict (Set.range iS) =
      Measure.map iS
        (rationalFiniteIdeleDifferentialDirectedMeasure.comap iS) :=
      (hiS.map_comap _).symm
    _ = Measure.map iS
        (rationalIdeleDifferentialGenuinePrincipalBlockMeasure S) := by
      rw [rationalFiniteIdeleDifferentialDirectedMeasure_comap_genuineBlock]
    _ = rationalIdeleDifferentialGenuinePrincipalBlockAmbientMeasure S :=
      rfl

end RationalQuadraticSpaceMatrix
