import SMSFormula.AffinePointGroupHopf
import SMSFormula.RationalCliffordSpinCandidateCoordinateHopfPrecursor
import SMSFormula.RationalSpecialOrthogonalReduced
import Mathlib.RingTheory.Bialgebra.Hom

noncomputable section

namespace RationalQuadraticSpaceMatrix

variable {n : ℕ} (V : RationalQuadraticSpaceMatrix n)

/-- The natural group law on special-orthogonal algebra points, packaged as
the data needed to recover the representing Hopf algebra. -/
def specialOrthogonalAffinePointGroupData :
    AffinePointGroupData ℚ V.specialOrthogonalCoordinateRing where
  pointGroup B := V.specialOrthogonalCoordinateAlgHomGroup B
  map f := V.specialOrthogonalCoordinateAlgHomMap f
  map_apply f F := V.specialOrthogonalCoordinateAlgHomMap_apply f F

/-- The natural group law on Spin-candidate algebra points, packaged as the
data needed to recover the representing Hopf algebra. -/
def cliffordSpinCandidateAffinePointGroupData :
    AffinePointGroupData ℚ V.cliffordSpinCandidateCoordinateRing where
  pointGroup B := V.cliffordSpinCandidateCoordinateAlgHomGroup B
  map f := V.cliffordSpinCandidateCoordinateAlgHomMap _ f
  map_apply f F := by
    change (V.cliffordSpinCandidateCoordinateAlgHomMap _ f) F = f.comp F
    rfl

/-- The Hopf-algebra structure on the completed special-orthogonal coordinate
ring induced by its natural group-valued functor of points. -/
noncomputable instance specialOrthogonalCoordinateHopfAlgebra :
    HopfAlgebra ℚ V.specialOrthogonalCoordinateRing :=
  V.specialOrthogonalAffinePointGroupData.hopfAlgebra

/-- The Hopf-algebra structure on the completed Spin-candidate coordinate ring
induced by its natural group-valued functor of points. -/
noncomputable instance cliffordSpinCandidateCoordinateHopfAlgebra :
    HopfAlgebra ℚ V.cliffordSpinCandidateCoordinateRing :=
  V.cliffordSpinCandidateAffinePointGroupData.hopfAlgebra

/-- The injective coordinate map of the Spin-candidate cover, bundled as a
homomorphism of bialgebras. -/
def specialOrthogonalToCliffordSpinCandidateCoordinateBialgHom :
    V.specialOrthogonalCoordinateRing →ₐc[ℚ]
      V.cliffordSpinCandidateCoordinateRing :=
  BialgHom.ofAlgHom
    V.specialOrthogonalToCliffordSpinCandidateCoordinateAlgHom
    V.cliffordSpinCandidateCoordinateCounit_comp
    V.cliffordSpinCandidateCoordinateComul_comp.symm

/-- The coordinate bialgebra homomorphism of the Spin-candidate cover is
injective. -/
theorem specialOrthogonalToCliffordSpinCandidateCoordinateBialgHom_injective :
    Function.Injective
      V.specialOrthogonalToCliffordSpinCandidateCoordinateBialgHom :=
  V.specialOrthogonalToCliffordSpinCandidateCoordinateRingHom_injective

end RationalQuadraticSpaceMatrix
