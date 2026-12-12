import SMSFormula.RationalSpecialOrthogonalTamagawa
import SMSFormula.PadicCayleyTranslatedChartTopology

/-!
# Identity-centered p-adic Cayley chart of a rational quadratic space

For a rational quadratic space `W`, the exact p-adic Cayley source of the
scalar-extended skew-adjoint carrier is homeomorphic to the units-valued
special-orthogonal identity target.  The construction uses only `W`; both the
arbitrary-isometry and the anisotropic-presentation Cayley transports import it
from here, so the generic owner does not depend on the presentation owner.
The declaration keeps its name in the `AnisotropicComplementPresentation`
namespace, and the `open` lines match its previous owner, so it elaborates with
the same instances (in particular the scoped operator-norm instances on
matrices).
-/

noncomputable section

open MeasureTheory PositiveDefiniteIntegralLattice Matrix
open scoped Matrix Matrix.Norms.Operator ENNReal TensorProduct

namespace RationalQuadraticSpaceMatrix
namespace AnisotropicComplementPresentation

variable {m : ℕ}

/-- The canonical identity-centered Cayley homeomorphism on the native
units-valued special-orthogonal target. -/
def padicCayleySpecialOrthogonalIdentityHomeomorph
    (W : RationalQuadraticSpaceMatrix (m + 1))
    (p : ℕ) [Fact (Nat.Prime p)] :
    Matrix.skewAdjointPadicCayleySource W.pairingMatrix p ≃ₜ
      padicCayleySpecialOrthogonalSubgroupInverseDomain W.pairingMatrix p :=
  (Matrix.skewAdjointPadicCayleyHomeomorphSpecialOrthogonal
      W.pairingMatrix p W.form_det_ne_zero).trans
    (padicCayleySpecialOrthogonalSubgroupInverseDomainHomeomorph
      W.pairingMatrix p)

end AnisotropicComplementPresentation
end RationalQuadraticSpaceMatrix
