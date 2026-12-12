import SMSFormula.RationalQuadraticSpaceAnisotropicPresentationTopology
import SMSFormula.RationalQuadraticIsometryCliffordBaseChange

/-!
# Clifford transport along anisotropic presentations

The coordinate Clifford base-change equivalence of an arbitrary rational
quadratic isometry is constructed in
`SMSFormula.RationalQuadraticIsometryCliffordBaseChange`, which this module
imports.  This module specializes it to a supplied anisotropic-complement
presentation.
-/

noncomputable section

open CliffordAlgebra
open scoped TensorProduct

namespace RationalQuadraticSpaceMatrix

variable {r s : ℕ}
variable (U : RationalQuadraticSpaceMatrix r)
variable (V : RationalQuadraticSpaceMatrix s)
variable (e : U.quadraticForm.IsometryEquiv V.quadraticForm)

namespace AnisotropicComplementPresentation

variable {n m : ℕ}
variable {V : RationalQuadraticSpaceMatrix n} {x : Fin n → ℚ}
variable (P : V.AnisotropicComplementPresentation x m)

/-- The Clifford coordinate equivalence attached to a supplied anisotropic
block presentation. -/
abbrev blockToAmbientCliffordBaseChangeAlgEquiv
    (hx : V.nativeRationalQuadraticForm x ≠ 0)
    (A : Type*) [CommRing A] [Algebra ℚ A] :=
  rationalIsometryCliffordBaseChangeAlgEquiv (P.blockSpace hx) V
    (P.blockToAmbientIsometryEquiv hx) A

/-- The pure Clifford generator of the block last-coordinate line maps
literally to the pure generator of the ambient rational vector `x`. -/
@[simp]
theorem blockToAmbientCliffordBaseChangeAlgEquiv_lastCoordinate
    (hx : V.nativeRationalQuadraticForm x ≠ 0)
    (A : Type*) [CommRing A] [Algebra ℚ A] :
    P.blockToAmbientCliffordBaseChangeAlgEquiv hx A
        ((1 : A) ⊗ₜ[ℚ] CliffordAlgebra.ι
          (P.blockSpace hx).quadraticForm
          (lastCoordinateVector : Fin (m + 1) → ℚ)) =
      (1 : A) ⊗ₜ[ℚ] CliffordAlgebra.ι
        V.quadraticForm x := by
  rw [rationalIsometryCliffordBaseChangeAlgEquiv_tmul_ι,
    P.blockToAmbientIsometryEquiv_lastCoordinateVector hx]

end AnisotropicComplementPresentation

end RationalQuadraticSpaceMatrix
