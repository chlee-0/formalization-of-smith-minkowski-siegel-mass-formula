import SMSFormula.RationalQuadraticSpaceAnisotropicDecomposition
import SMSFormula.RationalSpecialOrthogonalTamagawa

/-! # Gram-matrix expression of the rational lattice quadratic form -/

noncomputable section

namespace PositiveDefiniteIntegralLattice

variable {n : ℕ}

theorem nativeRationalQuadraticForm_eq_gramQuadraticValue (L : PositiveDefiniteIntegralLattice n)
    (x : Fin n → ℚ) :
    L.rationalQuadraticSpaceMatrix.nativeRationalQuadraticForm x =
      gramQuadraticValue L.rationalQuadraticSpaceMatrix.pairingMatrix x := by
  simp [RationalQuadraticSpaceMatrix.nativeRationalQuadraticForm,
    RationalQuadraticSpaceMatrix.quadraticForm, Matrix.toQuadraticMap', Matrix.toQuadraticForm',
    LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply', gramQuadraticValue, Matrix.mulVec, dotProduct, Finset.mul_sum,
    mul_comm]

end PositiveDefiniteIntegralLattice
