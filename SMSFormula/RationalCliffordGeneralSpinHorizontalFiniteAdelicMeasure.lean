import SMSFormula.MeasureDirectedSup
import SMSFormula.RationalCliffordGeneralSpinHorizontalGenuinePrincipalBlockOpen

/-!
# Directed horizontal measure on finite-adelic GSpin

The literal-inclusion theorem permits each coherent genuine block cylinder to
be pushed into the common intrinsic finite-adelic `GSpin` carrier.  These
ambient cylinders are monotone under enlargement of the exceptional set, so
their directed supremum is a genuine measure on that carrier.

The directed measure recovers every block measure exactly by comap and
restriction.  Global Haar invariance, the real factor, and identification of
the common quotient scale are handled downstream.
-/

noncomputable section

open MeasureTheory

namespace RationalQuadraticSpaceMatrix

variable {n : ℕ}

local instance horizontalFiniteAdelicMeasureDecidableEq :
    DecidableEq (IsDedekindDomain.HeightOneSpectrum ℤ) :=
  Classical.decEq _

local instance horizontalFiniteAdelicMeasureFiniteGroupMeasurableSpace
    (V : RationalQuadraticSpaceMatrix n) :
    MeasurableSpace V.FiniteAdelicCliffordGeneralSpinGroup :=
  borel _

local instance horizontalFiniteAdelicMeasureFiniteGroupBorelSpace
    (V : RationalQuadraticSpaceMatrix n) :
    BorelSpace V.FiniteAdelicCliffordGeneralSpinGroup :=
  ⟨rfl⟩

local instance horizontalFiniteAdelicMeasureBlockBorelSpace
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    BorelSpace (V.CliffordGeneralSpinHorizontalGenuinePrincipalBlock S) :=
  Subtype.borelSpace _

/-- Inclusion of a genuine horizontal block into the common intrinsic
finite-adelic `GSpin` carrier. -/
def cliffordGeneralSpinHorizontalGenuinePrincipalBlockAmbientInclusion
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    V.CliffordGeneralSpinHorizontalGenuinePrincipalBlock S →
      V.FiniteAdelicCliffordGeneralSpinGroup :=
  fun x ↦ x.1

theorem continuous_cliffordGeneralSpinHorizontalGenuinePrincipalBlockAmbientInclusion
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    Continuous
      (V.cliffordGeneralSpinHorizontalGenuinePrincipalBlockAmbientInclusion S) :=
  continuous_subtype_val

/-- Ambient inclusion of every genuine horizontal principal block is a
measurable embedding. -/
theorem
    cliffordGeneralSpinHorizontalGenuinePrincipalBlockAmbientInclusion_measurableEmbedding
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    MeasurableEmbedding
      (V.cliffordGeneralSpinHorizontalGenuinePrincipalBlockAmbientInclusion S) :=
  (V.isOpen_cliffordGeneralSpinHorizontalGenuinePrincipalBlock S)
    |>.isOpenEmbedding_subtypeVal.measurableEmbedding

/-- The block transition followed by ambient inclusion is literally the
smaller ambient inclusion. -/
@[simp]
theorem cliffordGeneralSpinHorizontalGenuinePrincipalBlockAmbientInclusion_comp_transition
    (V : RationalQuadraticSpaceMatrix n)
    (S T : Finset (IsDedekindDomain.HeightOneSpectrum ℤ))
    (hST : S ⊆ T)
    (x : V.CliffordGeneralSpinHorizontalGenuinePrincipalBlock S) :
    V.cliffordGeneralSpinHorizontalGenuinePrincipalBlockAmbientInclusion T
        (V.cliffordGeneralSpinHorizontalGenuinePrincipalBlockTransition
          S T hST x) =
      V.cliffordGeneralSpinHorizontalGenuinePrincipalBlockAmbientInclusion S x :=
  V.cliffordGeneralSpinHorizontalGenuinePrincipalBlockTransition_val S T hST x

/-- Pushing the smaller block measure through the literal transition gives
the restriction of the larger block measure to the transition range. -/
theorem map_cliffordGeneralSpinHorizontalCoherentGenuinePrincipalBlockMeasure_transition
    (V : RationalQuadraticSpaceMatrix n)
    (S T : Finset (IsDedekindDomain.HeightOneSpectrum ℤ))
    (hST : S ⊆ T) :
    Measure.map
        (V.cliffordGeneralSpinHorizontalGenuinePrincipalBlockTransition S T hST)
        (V.cliffordGeneralSpinHorizontalCoherentGenuinePrincipalBlockMeasure S) =
      (V.cliffordGeneralSpinHorizontalCoherentGenuinePrincipalBlockMeasure T).restrict
        (Set.range
          (V.cliffordGeneralSpinHorizontalGenuinePrincipalBlockTransition
            S T hST)) := by
  let j := V.cliffordGeneralSpinHorizontalGenuinePrincipalBlockTransition S T hST
  have hj : MeasurableEmbedding j :=
    V.cliffordGeneralSpinHorizontalGenuinePrincipalBlockTransition_measurableEmbedding
      S T hST
  rw [←
    V.cliffordGeneralSpinHorizontalCoherentGenuinePrincipalBlockMeasure_comap_transition
      S T hST]
  exact hj.map_comap _

/-- A coherent genuine block cylinder pushed into the common finite-adelic
carrier. -/
def cliffordGeneralSpinHorizontalCoherentGenuinePrincipalBlockAmbientMeasure
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    Measure V.FiniteAdelicCliffordGeneralSpinGroup :=
  Measure.map
    (V.cliffordGeneralSpinHorizontalGenuinePrincipalBlockAmbientInclusion S)
    (V.cliffordGeneralSpinHorizontalCoherentGenuinePrincipalBlockMeasure S)

/-- The supported ambient cylinders are monotone under enlargement of the
exceptional set. -/
theorem cliffordGeneralSpinHorizontalCoherentGenuinePrincipalBlockAmbientMeasure_mono
    (V : RationalQuadraticSpaceMatrix n)
    {S T : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)}
    (hST : S ⊆ T) :
    V.cliffordGeneralSpinHorizontalCoherentGenuinePrincipalBlockAmbientMeasure S ≤
      V.cliffordGeneralSpinHorizontalCoherentGenuinePrincipalBlockAmbientMeasure T := by
  exact (Measure.map_le_and_comap_eq_of_transition
    (V.cliffordGeneralSpinHorizontalGenuinePrincipalBlockAmbientInclusion_measurableEmbedding T)
    (V.cliffordGeneralSpinHorizontalGenuinePrincipalBlockTransition_measurableEmbedding S T hST)
    (funext (V.cliffordGeneralSpinHorizontalGenuinePrincipalBlockAmbientInclusion_comp_transition S T hST))
    (V.cliffordGeneralSpinHorizontalCoherentGenuinePrincipalBlockMeasure_comap_transition S T hST)).1

/-- The horizontal finite-adelic measure obtained as the directed supremum of
the coherent supported block cylinders. -/
def finiteAdelicCliffordGeneralSpinHorizontalGroupMeasure
    (V : RationalQuadraticSpaceMatrix n) :
    Measure V.FiniteAdelicCliffordGeneralSpinGroup :=
  Measure.directedSup
    V.cliffordGeneralSpinHorizontalCoherentGenuinePrincipalBlockAmbientMeasure
    (fun _ _ hST ↦
      V.cliffordGeneralSpinHorizontalCoherentGenuinePrincipalBlockAmbientMeasure_mono
        hST)

/-- On measurable sets the horizontal group measure is the literal supremum
of its finite-exceptional ambient cylinders. -/
theorem finiteAdelicCliffordGeneralSpinHorizontalGroupMeasure_apply
    (V : RationalQuadraticSpaceMatrix n)
    {s : Set V.FiniteAdelicCliffordGeneralSpinGroup}
    (hs : MeasurableSet s) :
    V.finiteAdelicCliffordGeneralSpinHorizontalGroupMeasure s =
      ⨆ S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ),
        V.cliffordGeneralSpinHorizontalCoherentGenuinePrincipalBlockAmbientMeasure S s :=
  Measure.directedSup_apply _ _ hs

/-! ## Exact recovery on every genuine block -/

/-- An ambient block cylinder evaluates on the image of a block set as the
original coherent block measure. -/
theorem
    cliffordGeneralSpinHorizontalCoherentGenuinePrincipalBlockAmbientMeasure_apply_image
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ))
    (s : Set (V.CliffordGeneralSpinHorizontalGenuinePrincipalBlock S)) :
    V.cliffordGeneralSpinHorizontalCoherentGenuinePrincipalBlockAmbientMeasure S
        (V.cliffordGeneralSpinHorizontalGenuinePrincipalBlockAmbientInclusion S '' s) =
      V.cliffordGeneralSpinHorizontalCoherentGenuinePrincipalBlockMeasure S s := by
  unfold cliffordGeneralSpinHorizontalCoherentGenuinePrincipalBlockAmbientMeasure
  rw [
    (V.cliffordGeneralSpinHorizontalGenuinePrincipalBlockAmbientInclusion_measurableEmbedding
      S).map_apply,
    Set.preimage_image_eq _
      (V.cliffordGeneralSpinHorizontalGenuinePrincipalBlockAmbientInclusion_measurableEmbedding
        S).injective]

/-- Every larger ambient cylinder gives the same value on an image from a
smaller genuine block. -/
theorem
    cliffordGeneralSpinHorizontalCoherentGenuinePrincipalBlockAmbientMeasure_apply_image_of_subset
    (V : RationalQuadraticSpaceMatrix n)
    {S T : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)}
    (hST : S ⊆ T)
    (s : Set (V.CliffordGeneralSpinHorizontalGenuinePrincipalBlock S)) :
    V.cliffordGeneralSpinHorizontalCoherentGenuinePrincipalBlockAmbientMeasure T
        (V.cliffordGeneralSpinHorizontalGenuinePrincipalBlockAmbientInclusion S '' s) =
      V.cliffordGeneralSpinHorizontalCoherentGenuinePrincipalBlockMeasure S s := by
  unfold cliffordGeneralSpinHorizontalCoherentGenuinePrincipalBlockAmbientMeasure
  rw [← (V.cliffordGeneralSpinHorizontalGenuinePrincipalBlockAmbientInclusion_measurableEmbedding S).comap_apply,
    (Measure.map_le_and_comap_eq_of_transition
    (V.cliffordGeneralSpinHorizontalGenuinePrincipalBlockAmbientInclusion_measurableEmbedding T)
    (V.cliffordGeneralSpinHorizontalGenuinePrincipalBlockTransition_measurableEmbedding S T hST)
    (funext (V.cliffordGeneralSpinHorizontalGenuinePrincipalBlockAmbientInclusion_comp_transition S T hST))
    (V.cliffordGeneralSpinHorizontalCoherentGenuinePrincipalBlockMeasure_comap_transition S T hST)).2]

/-- Comapping the directed finite-adelic horizontal measure to any genuine
principal block recovers its coherent block measure exactly. -/
theorem finiteAdelicCliffordGeneralSpinHorizontalGroupMeasure_comap_genuineBlock
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    V.finiteAdelicCliffordGeneralSpinHorizontalGroupMeasure.comap
        (V.cliffordGeneralSpinHorizontalGenuinePrincipalBlockAmbientInclusion S) =
      V.cliffordGeneralSpinHorizontalCoherentGenuinePrincipalBlockMeasure S := by
  unfold finiteAdelicCliffordGeneralSpinHorizontalGroupMeasure
  exact Measure.comap_directedSup_eq_of_apply_image _ _ (V.cliffordGeneralSpinHorizontalGenuinePrincipalBlockAmbientInclusion_measurableEmbedding S) S _
    fun _ hT s => V.cliffordGeneralSpinHorizontalCoherentGenuinePrincipalBlockAmbientMeasure_apply_image_of_subset hT s

/-- Restricting the directed measure to a genuine block image recovers the
ambient pushforward of that block's coherent measure. -/
theorem finiteAdelicCliffordGeneralSpinHorizontalGroupMeasure_restrict_genuineBlock
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    V.finiteAdelicCliffordGeneralSpinHorizontalGroupMeasure.restrict
        (Set.range
          (V.cliffordGeneralSpinHorizontalGenuinePrincipalBlockAmbientInclusion S)) =
      V.cliffordGeneralSpinHorizontalCoherentGenuinePrincipalBlockAmbientMeasure S := by
  let iS := V.cliffordGeneralSpinHorizontalGenuinePrincipalBlockAmbientInclusion S
  have hiS : MeasurableEmbedding iS :=
    V.cliffordGeneralSpinHorizontalGenuinePrincipalBlockAmbientInclusion_measurableEmbedding
      S
  calc
    V.finiteAdelicCliffordGeneralSpinHorizontalGroupMeasure.restrict
        (Set.range iS) =
      Measure.map iS
        (V.finiteAdelicCliffordGeneralSpinHorizontalGroupMeasure.comap iS) :=
      (hiS.map_comap _).symm
    _ = Measure.map iS
        (V.cliffordGeneralSpinHorizontalCoherentGenuinePrincipalBlockMeasure S) := by
      rw [V.finiteAdelicCliffordGeneralSpinHorizontalGroupMeasure_comap_genuineBlock]
    _ = V.cliffordGeneralSpinHorizontalCoherentGenuinePrincipalBlockAmbientMeasure S :=
      rfl

end RationalQuadraticSpaceMatrix
