import SMSFormula.RationalCliffordGeneralSpinHorizontalFiniteAdelicHaar

/-!
# Integral tails inside finite-adelic intrinsic GSpin

The horizontal finite-adelic measure is assembled from finite exceptional
coordinates and a normalized product of integral local factors.  This file
embeds the fixed compact integral tail into the intrinsic finite-adelic group
and shows that compact sets, in particular continuous images of that tail,
lie in one existing genuine horizontal principal block.

No rational presentation is used.  Presentation transport of the integral
tails is in `RationalQuadraticIsometryGeneralSpinIntegralSupport`.
-/

noncomputable section

open MeasureTheory

namespace RationalQuadraticSpaceMatrix

variable {n : ℕ}

local instance presentationIntegralSupportDecidableEq :
    DecidableEq (IsDedekindDomain.HeightOneSpectrum ℤ) :=
  Classical.decEq _

local instance presentationIntegralSupportPrimeFact
    (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    Fact (Nat.Prime (Rat.HeightOneSpectrum.primesEquiv v).1) :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩

/-- Every compact subset of finite-adelic intrinsic `GSpin` lies in one of
the existing genuine horizontal principal blocks. -/
theorem isCompact_subset_cliffordGeneralSpinHorizontalGenuinePrincipalBlock
    (V : RationalQuadraticSpaceMatrix n)
    {K : Set V.FiniteAdelicCliffordGeneralSpinGroup}
    (hK : IsCompact K) :
    ∃ S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ),
      K ⊆ {g |
        V.IsCliffordGeneralSpinHorizontalPrincipalRestrictedFamily S
          (V.finiteAdelicCliffordGeneralSpinRestrictedFamilyMap g)} := by
  let U := fun S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ) =>
    {g : V.FiniteAdelicCliffordGeneralSpinGroup |
      V.IsCliffordGeneralSpinHorizontalPrincipalRestrictedFamily S
        (V.finiteAdelicCliffordGeneralSpinRestrictedFamilyMap g)}
  have hUopen : ∀ S, IsOpen (U S) := fun S =>
    V.isOpen_cliffordGeneralSpinHorizontalGenuinePrincipalBlock S
  have hcover : K ⊆ ⋃ S, U S := by
    intro g hg
    obtain ⟨S, hS⟩ :=
      V.exists_mem_cliffordGeneralSpinHorizontalGenuinePrincipalBlock g
    exact Set.mem_iUnion.2 ⟨S, hS⟩
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover U hUopen hcover
  let S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ) := T.biUnion id
  refine ⟨S, ?_⟩
  intro g hg
  have hgT := hT hg
  rw [Set.mem_iUnion] at hgT
  obtain ⟨R, hgT⟩ := hgT
  rw [Set.mem_iUnion] at hgT
  obtain ⟨hRT, hgR⟩ := hgT
  intro v hvS
  exact hgR v fun hvR => by
    have hvR' : v ∈ R ∨
        v ∈ V.cliffordGeneralSpinHorizontalIntegralBadPlaces :=
      Finset.mem_union.mp hvR
    apply hvS
    apply Finset.mem_union.mpr
    exact hvR'.elim
      (fun hvR => Or.inl (Finset.mem_biUnion.2 ⟨R, hRT, hvR⟩))
      Or.inr

/-- Embed the already fixed normalized integral tail into the intrinsic
finite-adelic group by putting the identity in every exceptional coordinate.
-/
def cliffordGeneralSpinHorizontalIntegralTailAmbientMap
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    V.CliffordGeneralSpinHorizontalIntegralTail S →
      V.FiniteAdelicCliffordGeneralSpinGroup :=
  fun g ↦
    ((V.cliffordGeneralSpinHorizontalGenuineRestrictedPrincipalBlockHomeomorph
          S).symm
      (V.cliffordGeneralSpinHorizontalExceptionalTailRestrictedPrincipalBlockHomeomorph
          S (1, g))).1

theorem continuous_cliffordGeneralSpinHorizontalIntegralTailAmbientMap
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    Continuous (V.cliffordGeneralSpinHorizontalIntegralTailAmbientMap S) := by
  exact continuous_subtype_val.comp
    ((V.cliffordGeneralSpinHorizontalGenuineRestrictedPrincipalBlockHomeomorph
        S).symm.continuous.comp
      ((V.cliffordGeneralSpinHorizontalExceptionalTailRestrictedPrincipalBlockHomeomorph
          S).continuous.comp
        (continuous_const.prodMk continuous_id)))

/-- At every good place, the global integral-tail embedding has the original
local integral point as its exact component. -/
theorem cliffordGeneralSpinHorizontalIntegralTailAmbientMap_component
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ))
    (g : V.CliffordGeneralSpinHorizontalIntegralTail S)
    (v : V.CliffordGeneralSpinHorizontalIntegralPlace S) :
    V.finiteAdelicCliffordGeneralSpinHeightOneComponentHom v.1
        (V.cliffordGeneralSpinHorizontalIntegralTailAmbientMap S g) =
      (g v).1 := by
  let h := V.finiteAdelicCliffordGeneralSpinHeightOneComponents_assembly
    ((V.cliffordGeneralSpinHorizontalExceptionalTailRestrictedPrincipalBlockHomeomorph
      S (1, g)).1)
  have hv := congrFun h v.1
  change V.finiteAdelicCliffordGeneralSpinHeightOneComponentsHom
      (V.finiteAdelicCliffordGeneralSpinRestrictedFamilyAssembly
        ((V.cliffordGeneralSpinHorizontalExceptionalTailRestrictedPrincipalBlockHomeomorph
          S (1, g)).1)) v.1 = (g v).1
  rw [hv]
  exact
    V.cliffordGeneralSpinHorizontalExceptionalTailToRestrictedPrincipalBlock_apply_notMem
      S (1, g) v.1 v.2

/-- A continuous map out of a finite-adelic intrinsic `GSpin` group sends the
entire fixed compact integral tail into one target principal block. -/
theorem exists_integralTail_image_mem_cliffordGeneralSpinHorizontalPrincipalBlock
    {r s : ℕ}
    (U : RationalQuadraticSpaceMatrix r)
    (V : RationalQuadraticSpaceMatrix s)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ))
    (f : U.FiniteAdelicCliffordGeneralSpinGroup →
      V.FiniteAdelicCliffordGeneralSpinGroup)
    (hf : Continuous f) :
    ∃ T : Finset (IsDedekindDomain.HeightOneSpectrum ℤ),
      ∀ g : U.CliffordGeneralSpinHorizontalIntegralTail S,
        V.IsCliffordGeneralSpinHorizontalPrincipalRestrictedFamily T
          (V.finiteAdelicCliffordGeneralSpinRestrictedFamilyMap
            (f (U.cliffordGeneralSpinHorizontalIntegralTailAmbientMap S g))) := by
  letI (v : U.CliffordGeneralSpinHorizontalIntegralPlace S) :
      CompactSpace
        (U.padicCliffordGeneralSpinHorizontalIntegralSubgroup S v) :=
    isCompact_iff_compactSpace.mp
      (U.isCompact_padicCliffordGeneralSpinHorizontalIntegralSubgroup S v)
  letI : CompactSpace (U.CliffordGeneralSpinHorizontalIntegralTail S) := by
    infer_instance
  let F := f ∘ U.cliffordGeneralSpinHorizontalIntegralTailAmbientMap S
  have hF : Continuous F :=
    hf.comp (U.continuous_cliffordGeneralSpinHorizontalIntegralTailAmbientMap S)
  have hK : IsCompact (F '' Set.univ) := isCompact_univ.image hF
  obtain ⟨T, hT⟩ :=
    V.isCompact_subset_cliffordGeneralSpinHorizontalGenuinePrincipalBlock hK
  refine ⟨T, fun g => ?_⟩
  exact hT ⟨g, Set.mem_univ g, rfl⟩

end RationalQuadraticSpaceMatrix
