import SMSFormula.RationalCliffordSpinCandidateFiniteAdelicMixedPrincipalBlockCylinderMeasure
import SMSFormula.MeasurePiScale

/-!
# Transition scalars for mixed finite-adelic principal blocks

For finite exceptional sets `S ⊆ T`, the normalized exceptional sets are
monotone, and the transition scalar is the literal product of the chart-glued
integral volumes on the new exceptional places
`(V.cliffordSpinCandidateAdmissibleExceptionalPlaces T) \ (V.cliffordSpinCandidateAdmissibleExceptionalPlaces S)`.

No topology or measure is transported through the restricted-family block
equivalence, and no global finite-adelic measure is constructed.
-/

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace RationalQuadraticSpaceMatrix

variable {n : ℕ}

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

local instance cliffordSpinCandidateMixedPrincipalBlockTransitionDecidableEq :
    DecidableEq (IsDedekindDomain.HeightOneSpectrum ℤ) :=
  Classical.decEq _

local instance cliffordSpinCandidateMixedPrincipalBlockTransitionPrimeFact
    (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    Fact (Nat.Prime (Rat.HeightOneSpectrum.primesEquiv v).1) :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩

local instance cliffordSpinCandidateMixedPrincipalBlockTransitionGroupMeasurableSpace
    (V : RationalQuadraticSpaceMatrix n)
    (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    MeasurableSpace (V.HeightOnePadicCliffordSpinCandidateGroup v) :=
  borel _

local instance cliffordSpinCandidateMixedPrincipalBlockTransitionGroupBorelSpace
    (V : RationalQuadraticSpaceMatrix n)
    (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    BorelSpace (V.HeightOnePadicCliffordSpinCandidateGroup v) :=
  ⟨rfl⟩

/-- Normalizing the exceptional set is monotone in the user-supplied finite
set.  The fixed multiplication and identity-coordinate bad places are present
on both sides. -/
theorem cliffordSpinCandidateAdmissibleExceptionalPlaces_mono
    (V : RationalQuadraticSpaceMatrix n)
    {S T : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)}
    (hST : S ⊆ T) :
    V.cliffordSpinCandidateAdmissibleExceptionalPlaces S ⊆
      V.cliffordSpinCandidateAdmissibleExceptionalPlaces T := by
  intro v hv
  simp only [cliffordSpinCandidateAdmissibleExceptionalPlaces,
    Finset.mem_union] at hv ⊢
  exact hv.elim (fun h => Or.inl (hST h)) Or.inr

/-! ## The exact new-coordinate transition scalar -/

/-- The literal product of integral-factor volumes on the new coordinates
`(V.cliffordSpinCandidateAdmissibleExceptionalPlaces T) \ (V.cliffordSpinCandidateAdmissibleExceptionalPlaces S)`. -/
def finiteAdelicCliffordSpinCandidateAdmissibleTransitionVolume
    (V : RationalQuadraticSpaceMatrix n)
    (S T : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) : ℝ≥0∞ :=
  ∏ v : {v // v ∈ (V.cliffordSpinCandidateAdmissibleExceptionalPlaces T) \ (V.cliffordSpinCandidateAdmissibleExceptionalPlaces S)},
    V.heightOnePadicCliffordSpinCandidateChartGluedIntegralVolume v.1

/-- The transition volume is also the literal double finite-set product
displayed in the block-transition formula. -/
theorem finiteAdelicCliffordSpinCandidateAdmissibleTransitionVolume_eq_prod_sdiff
    (V : RationalQuadraticSpaceMatrix n)
    (S T : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    V.finiteAdelicCliffordSpinCandidateAdmissibleTransitionVolume S T =
      ∏ v ∈ (V.cliffordSpinCandidateAdmissibleExceptionalPlaces T) \ (V.cliffordSpinCandidateAdmissibleExceptionalPlaces S),
        V.heightOnePadicCliffordSpinCandidateChartGluedIntegralVolume v := by
  unfold finiteAdelicCliffordSpinCandidateAdmissibleTransitionVolume
  exact
    (Finset.prod_subtype ((V.cliffordSpinCandidateAdmissibleExceptionalPlaces T) \ (V.cliffordSpinCandidateAdmissibleExceptionalPlaces S)) (fun _ => Iff.rfl)
      (fun v =>
        V.heightOnePadicCliffordSpinCandidateChartGluedIntegralVolume v)).symm

end RationalQuadraticSpaceMatrix
