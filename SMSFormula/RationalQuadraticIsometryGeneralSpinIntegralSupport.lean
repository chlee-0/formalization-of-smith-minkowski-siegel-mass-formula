import SMSFormula.RationalQuadraticIsometryGeneralSpinFiniteExceptionalOverlapMeasure
import SMSFormula.RationalCliffordGeneralSpinHorizontalIntegralTailAmbient

/-!
# Finite integral support for rational GSpin presentation transport

The horizontal finite-adelic measure is assembled from finite exceptional
coordinates and a normalized product of integral local factors.  This file
isolates the finite support needed to compare those integral tails across a
supplied rational quadratic presentation.

No new local chart is selected.  The support is obtained from compactness of
the already fixed integral tails and the cofinal family of existing genuine
horizontal principal blocks.
-/

noncomputable section

open MeasureTheory

namespace RationalQuadraticSpaceMatrix

variable {n : ℕ}

attribute [local instance] presentationIntegralSupportDecidableEq
  presentationIntegralSupportPrimeFact

namespace AnisotropicComplementPresentation

variable {m : ℕ}
variable {V : RationalQuadraticSpaceMatrix n} {x : Fin n → ℚ}
variable (P : V.AnisotropicComplementPresentation x m)

/-- Presentation transport over the finite adeles commutes with evaluation
at every height-one place. -/
theorem blockToAmbientFiniteAdelicGeneralSpin_heightOneComponent_commutes
    (hx : V.nativeRationalQuadraticForm x ≠ 0)
    (v : IsDedekindDomain.HeightOneSpectrum ℤ)
    (z : (P.blockSpace hx).FiniteAdelicCliffordGeneralSpinGroup) :
    V.finiteAdelicCliffordGeneralSpinHeightOneComponentHom v
        (P.blockToAmbientFiniteAdelicGeneralSpinContinuousMulEquiv hx z) =
      P.blockToAmbientGeneralSpinIntrinsicPoint
        ℚ_[(Rat.HeightOneSpectrum.primesEquiv v).1] hx
        ((P.blockSpace hx).finiteAdelicCliffordGeneralSpinHeightOneComponentHom
          v z) := by
  exact (P.blockToAmbientGeneralSpinIntrinsicPoint_naturality hx
    (finiteAdelicCliffordGeneralSpinHeightOneAlgHom v) z).symm

/-- The inverse finite-adelic presentation map also commutes with evaluation
at every height-one place. -/
theorem ambientToBlockFiniteAdelicGeneralSpin_heightOneComponent_commutes
    (hx : V.nativeRationalQuadraticForm x ≠ 0)
    (v : IsDedekindDomain.HeightOneSpectrum ℤ)
    (z : V.FiniteAdelicCliffordGeneralSpinGroup) :
    (P.blockSpace hx).finiteAdelicCliffordGeneralSpinHeightOneComponentHom v
        ((P.blockToAmbientFiniteAdelicGeneralSpinContinuousMulEquiv hx).symm z) =
      P.ambientToBlockGeneralSpinIntrinsicPoint
        ℚ_[(Rat.HeightOneSpectrum.primesEquiv v).1] hx
        (V.finiteAdelicCliffordGeneralSpinHeightOneComponentHom v z) := by
  apply (P.blockToAmbientGeneralSpinMulEquiv
    ℚ_[(Rat.HeightOneSpectrum.primesEquiv v).1] hx).injective
  change P.blockToAmbientGeneralSpinIntrinsicPoint
      ℚ_[(Rat.HeightOneSpectrum.primesEquiv v).1] hx
        ((P.blockSpace hx).finiteAdelicCliffordGeneralSpinHeightOneComponentHom v
          ((P.blockToAmbientFiniteAdelicGeneralSpinContinuousMulEquiv hx).symm z)) =
    P.blockToAmbientGeneralSpinIntrinsicPoint
      ℚ_[(Rat.HeightOneSpectrum.primesEquiv v).1] hx
        (P.ambientToBlockGeneralSpinIntrinsicPoint
          ℚ_[(Rat.HeightOneSpectrum.primesEquiv v).1] hx
          (V.finiteAdelicCliffordGeneralSpinHeightOneComponentHom v z))
  rw [P.blockToAmbientGeneralSpinIntrinsicPoint_ambientToBlock]
  rw [← P.blockToAmbientFiniteAdelicGeneralSpin_heightOneComponent_commutes]
  simp

/-- A finite set supports presentation transport of both fixed compact
integral tails when it also contains both spaces' fixed bad places and every
place where the rational presentation modulus has nontrivial norm. -/
def IsHorizontalIntegralTailPresentationSupport
    (hx : V.nativeRationalQuadraticForm x ≠ 0)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) : Prop :=
  (P.blockSpace hx).cliffordGeneralSpinHorizontalIntegralBadPlaces ⊆ S ∧
  V.cliffordGeneralSpinHorizontalIntegralBadPlaces ⊆ S ∧
  rationalPadicNormSupportPlaces
      (P.blockToAmbientSkewAdjointDetScalar hx) ⊆ S ∧
  (∀ g : (P.blockSpace hx).CliffordGeneralSpinHorizontalIntegralTail ∅,
    V.IsCliffordGeneralSpinHorizontalPrincipalRestrictedFamily S
      (V.finiteAdelicCliffordGeneralSpinRestrictedFamilyMap
        (P.blockToAmbientFiniteAdelicGeneralSpinContinuousMulEquiv hx
          ((P.blockSpace hx)
            |>.cliffordGeneralSpinHorizontalIntegralTailAmbientMap ∅ g)))) ∧
  ∀ g : V.CliffordGeneralSpinHorizontalIntegralTail ∅,
    (P.blockSpace hx).IsCliffordGeneralSpinHorizontalPrincipalRestrictedFamily S
      ((P.blockSpace hx).finiteAdelicCliffordGeneralSpinRestrictedFamilyMap
        ((P.blockToAmbientFiniteAdelicGeneralSpinContinuousMulEquiv hx).symm
          (V.cliffordGeneralSpinHorizontalIntegralTailAmbientMap ∅ g)))

/-- A finite support simultaneously controls the forward and reverse images
of the two fixed compact integral tails. -/
theorem exists_horizontalIntegralTailPresentationSupport
    (hx : V.nativeRationalQuadraticForm x ≠ 0) :
    ∃ S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ),
      P.IsHorizontalIntegralTailPresentationSupport hx S := by
  obtain ⟨Sf, hSf⟩ :=
    exists_integralTail_image_mem_cliffordGeneralSpinHorizontalPrincipalBlock
      (P.blockSpace hx) V ∅
      (P.blockToAmbientFiniteAdelicGeneralSpinContinuousMulEquiv hx)
      (P.blockToAmbientFiniteAdelicGeneralSpinContinuousMulEquiv hx).continuous
  obtain ⟨Sr, hSr⟩ :=
    exists_integralTail_image_mem_cliffordGeneralSpinHorizontalPrincipalBlock
      V (P.blockSpace hx) ∅
      (P.blockToAmbientFiniteAdelicGeneralSpinContinuousMulEquiv hx).symm
      (P.blockToAmbientFiniteAdelicGeneralSpinContinuousMulEquiv hx).symm.continuous
  let S := Sf ∪ Sr ∪
    (P.blockSpace hx).cliffordGeneralSpinHorizontalIntegralBadPlaces ∪
      V.cliffordGeneralSpinHorizontalIntegralBadPlaces ∪
        rationalPadicNormSupportPlaces
          (P.blockToAmbientSkewAdjointDetScalar hx)
  refine ⟨S, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    simp only [S, Finset.mem_union] at hv ⊢
    tauto
  · intro v hv
    simp only [S, Finset.mem_union] at hv ⊢
    tauto
  · intro v hv
    simp only [S, Finset.mem_union] at hv ⊢
    tauto
  · intro g v hv
    exact hSf g v fun hvSf => by
      apply hv
      simp only [S, Finset.mem_union] at hvSf ⊢
      tauto
  · intro g v hv
    exact hSr g v fun hvSr => by
      apply hv
      simp only [S, Finset.mem_union] at hvSr ⊢
      tauto

/-- Outside any certified presentation support, the local presentation map
carries the fixed block integral subgroup into the fixed ambient integral
subgroup.  The proof inserts one local point into the already normalized
integral tail and reads back that component after global transport. -/
theorem IsHorizontalIntegralTailPresentationSupport.forward_integral
    (hx : V.nativeRationalQuadraticForm x ≠ 0)
    {S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)}
    (hS : P.IsHorizontalIntegralTailPresentationSupport hx S)
    (v : (P.blockSpace hx).CliffordGeneralSpinHorizontalIntegralPlace ∅)
    (hv : v.1 ∉ S)
    (g : (P.blockSpace hx).HeightOnePadicCliffordGeneralSpinGroup v.1)
    (hg : (P.blockSpace hx).PadicCliffordGeneralSpinIsIntegral
      (Rat.HeightOneSpectrum.primesEquiv v.1).1 g) :
    V.PadicCliffordGeneralSpinIsIntegral
      (Rat.HeightOneSpectrum.primesEquiv v.1).1
      (P.blockToAmbientGeneralSpinIntrinsicPoint
        ℚ_[(Rat.HeightOneSpectrum.primesEquiv v.1).1] hx g) := by
  let z : (P.blockSpace hx).CliffordGeneralSpinHorizontalIntegralTail ∅ :=
    Function.update (fun _ => 1) v ⟨g, hg⟩
  have himg := hS.2.2.2.1 z v.1 (by
    intro hvbad
    rcases Finset.mem_union.mp hvbad with hvS | hvbad
    · exact hv hvS
    · exact hv (hS.2.1 hvbad))
  change V.PadicCliffordGeneralSpinIsIntegral
      (Rat.HeightOneSpectrum.primesEquiv v.1).1
      (V.finiteAdelicCliffordGeneralSpinHeightOneComponentHom v.1
        (P.blockToAmbientFiniteAdelicGeneralSpinContinuousMulEquiv hx
          ((P.blockSpace hx)
            |>.cliffordGeneralSpinHorizontalIntegralTailAmbientMap ∅ z))) at himg
  rw [P.blockToAmbientFiniteAdelicGeneralSpin_heightOneComponent_commutes,
    (P.blockSpace hx)
      |>.cliffordGeneralSpinHorizontalIntegralTailAmbientMap_component] at himg
  simpa [z] using himg

/-- Outside any certified presentation support, the inverse local
presentation map carries the fixed ambient integral subgroup into the fixed
block integral subgroup. -/
theorem IsHorizontalIntegralTailPresentationSupport.reverse_integral
    (hx : V.nativeRationalQuadraticForm x ≠ 0)
    {S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)}
    (hS : P.IsHorizontalIntegralTailPresentationSupport hx S)
    (v : V.CliffordGeneralSpinHorizontalIntegralPlace ∅)
    (hv : v.1 ∉ S)
    (g : V.HeightOnePadicCliffordGeneralSpinGroup v.1)
    (hg : V.PadicCliffordGeneralSpinIsIntegral
      (Rat.HeightOneSpectrum.primesEquiv v.1).1 g) :
    (P.blockSpace hx).PadicCliffordGeneralSpinIsIntegral
      (Rat.HeightOneSpectrum.primesEquiv v.1).1
      (P.ambientToBlockGeneralSpinIntrinsicPoint
        ℚ_[(Rat.HeightOneSpectrum.primesEquiv v.1).1] hx g) := by
  let z : V.CliffordGeneralSpinHorizontalIntegralTail ∅ :=
    Function.update (fun _ => 1) v ⟨g, hg⟩
  have himg := hS.2.2.2.2 z v.1 (by
    intro hvbad
    rcases Finset.mem_union.mp hvbad with hvS | hvbad
    · exact hv hvS
    · exact hv (hS.1 hvbad))
  change (P.blockSpace hx).PadicCliffordGeneralSpinIsIntegral
      (Rat.HeightOneSpectrum.primesEquiv v.1).1
      ((P.blockSpace hx).finiteAdelicCliffordGeneralSpinHeightOneComponentHom
        v.1
        ((P.blockToAmbientFiniteAdelicGeneralSpinContinuousMulEquiv hx).symm
          (V.cliffordGeneralSpinHorizontalIntegralTailAmbientMap ∅ z))) at himg
  rw [P.ambientToBlockFiniteAdelicGeneralSpin_heightOneComponent_commutes,
    V.cliffordGeneralSpinHorizontalIntegralTailAmbientMap_component] at himg
  simpa [z] using himg

/-- A certified horizontal presentation support remains certified after
enlarging its finite set of places. -/
theorem IsHorizontalIntegralTailPresentationSupport.mono
    (hx : V.nativeRationalQuadraticForm x ≠ 0)
    {S T : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)}
    (hS : P.IsHorizontalIntegralTailPresentationSupport hx S)
    (hST : S ⊆ T) :
    P.IsHorizontalIntegralTailPresentationSupport hx T := by
  rcases hS with ⟨hB, hA, hd, hf, hr⟩
  refine ⟨hB.trans hST, hA.trans hST, hd.trans hST, ?_, ?_⟩
  · intro g v hvT
    apply hf g v
    intro hvS
    apply hvT
    rcases Finset.mem_union.mp hvS with hv | hv
    · exact Finset.mem_union_left _ (hST hv)
    · exact Finset.mem_union_right _ hv
  · intro g v hvT
    apply hr g v
    intro hvS
    apply hvT
    rcases Finset.mem_union.mp hvS with hv | hv
    · exact Finset.mem_union_left _ (hST hv)
    · exact Finset.mem_union_right _ hv

end AnisotropicComplementPresentation
end RationalQuadraticSpaceMatrix

end
