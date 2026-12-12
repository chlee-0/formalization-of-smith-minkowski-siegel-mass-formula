import SMSFormula.RationalCliffordSpinMatrixAction
import SMSFormula.SkewAdjointRectangularConjugation
import SMSFormula.SkewAdjointAlgebraicBaseChange
import SMSFormula.RationalPadicNormProductFormula

/-!
# Tangent modulus under an arbitrary rational quadratic isometry

A supplied rational quadratic isometry conjugates the two native
skew-adjoint tangent spaces even when their coordinate index types are not
definitionally equal.  This file records that linear equivalence and its
determinant in the repository's independently fixed rational tangent bases.

The determinant is nonzero and satisfies the rational product formula.  No
rank identification, local chart, Haar measure, integral structure, raw
normalization certificate, quotient measure, or Tamagawa value is selected.
-/

noncomputable section

open PositiveDefiniteIntegralLattice
open scoped BigOperators Matrix ENNReal

namespace RationalQuadraticSpaceMatrix

variable {r s : ℕ}
variable (U : RationalQuadraticSpaceMatrix r)
variable (V : RationalQuadraticSpaceMatrix s)
variable (e : U.quadraticForm.IsometryEquiv V.quadraticForm)

/-- A rational quadratic isometry forces equality of the two native
coordinate ranks.  The tangent modulus below does not use this equality to
identify its carriers; it is exposed only for same-rank local chart theorems. -/
theorem rationalIsometry_dimension_eq
    (e : U.quadraticForm.IsometryEquiv V.quadraticForm) : r = s := by
  simpa using LinearEquiv.finrank_eq
    (e : (Fin r → ℚ) ≃ₗ[ℚ] (Fin s → ℚ))

/-- Matrix of a supplied rational quadratic isometry in the native
coordinate bases. -/
abbrev rationalIsometryMatrix : Matrix (Fin s) (Fin r) ℚ :=
  LinearMap.toMatrix' e.toLinearEquiv.toLinearMap

/-- Matrix of the inverse supplied rational quadratic isometry. -/
abbrev rationalIsometryInverseMatrix : Matrix (Fin r) (Fin s) ℚ :=
  LinearMap.toMatrix' e.symm.toLinearEquiv.toLinearMap

theorem rationalIsometryMatrix_mul_inverseMatrix :
    rationalIsometryMatrix U V e * rationalIsometryInverseMatrix U V e = 1 := by
  rw [← LinearMap.toMatrix'_comp]
  have hcomp :
      e.toLinearEquiv.toLinearMap.comp e.symm.toLinearEquiv.toLinearMap =
        LinearMap.id := by
    apply LinearMap.ext
    intro y
    exact e.apply_symm_apply y
  rw [hcomp, LinearMap.toMatrix'_id]

theorem rationalIsometryInverseMatrix_mul_matrix :
    rationalIsometryInverseMatrix U V e * rationalIsometryMatrix U V e = 1 := by
  rw [← LinearMap.toMatrix'_comp]
  have hcomp :
      e.symm.toLinearEquiv.toLinearMap.comp e.toLinearEquiv.toLinearMap =
        LinearMap.id := by
    apply LinearMap.ext
    intro y
    exact e.symm_apply_apply y
  rw [hcomp, LinearMap.toMatrix'_id]

/-- Exact rectangular form congruence attached to the supplied isometry. -/
theorem rationalIsometryMatrix_form_congruence :
    (rationalIsometryMatrix U V e)ᵀ * V.pairingMatrix *
        rationalIsometryMatrix U V e = U.pairingMatrix := by
  have hcomp :
      V.quadraticForm.comp e.toLinearEquiv.toLinearMap =
        U.quadraticForm := by
    apply QuadraticMap.ext
    intro y
    exact e.map_app y
  have hmatrix := congrArg QuadraticForm.toMatrix' hcomp
  rw [QuadraticForm.toMatrix'_comp, V.quadraticForm_toMatrix',
    U.quadraticForm_toMatrix'] at hmatrix
  exact hmatrix

/-- Conjugation through an arbitrary supplied rational quadratic isometry
transports the full skew-adjoint tangent space across the native coordinate
types. -/
def rationalIsometrySkewAdjointLinearEquiv :
    skewAdjointMatricesLieSubalgebra U.pairingMatrix ≃ₗ[ℚ]
      skewAdjointMatricesLieSubalgebra V.pairingMatrix :=
  Matrix.skewAdjointRectangularConjugation U.pairingMatrix V.pairingMatrix
    (rationalIsometryMatrix U V e) (rationalIsometryInverseMatrix U V e)
    (rationalIsometryMatrix_mul_inverseMatrix U V e) (rationalIsometryInverseMatrix_mul_matrix U V e)
    (rationalIsometryMatrix_form_congruence U V e)

@[simp]
theorem coe_rationalIsometrySkewAdjointLinearEquiv_apply
    (X : skewAdjointMatricesLieSubalgebra U.pairingMatrix) :
    (rationalIsometrySkewAdjointLinearEquiv U V e X :
        Matrix (Fin s) (Fin s) ℚ) =
      rationalIsometryMatrix U V e * X.1 *
        rationalIsometryInverseMatrix U V e := by
  rfl

/-- The source fixed tangent basis, transported through the isometry and
reindexed by the forced equality of tangent dimensions. -/
def rationalIsometrySkewAdjointTransportedFinBasis :
    Module.Basis
      (Fin (Module.finrank ℚ
        (skewAdjointMatricesLieSubalgebra V.pairingMatrix)))
      ℚ (skewAdjointMatricesLieSubalgebra V.pairingMatrix) :=
  ((Matrix.skewAdjointFinBasis U.pairingMatrix).map
      (rationalIsometrySkewAdjointLinearEquiv U V e)).reindex
    (Fin.castOrderIso
      (rationalIsometrySkewAdjointLinearEquiv U V e).finrank_eq)

/-- Rational differential modulus of an arbitrary supplied isometry in the
two independently fixed native tangent bases. -/
def rationalIsometrySkewAdjointDetScalar : ℚ :=
  (Matrix.skewAdjointFinBasis V.pairingMatrix).det
    (rationalIsometrySkewAdjointTransportedFinBasis U V e)

theorem rationalIsometrySkewAdjointDetScalar_ne_zero :
    rationalIsometrySkewAdjointDetScalar U V e ≠ 0 := by
  rw [rationalIsometrySkewAdjointDetScalar,
    ← Module.Basis.det_basis
      (rationalIsometrySkewAdjointTransportedFinBasis U V e)
      (Matrix.skewAdjointFinBasis V.pairingMatrix),
    ← LinearEquiv.coe_det]
  exact Units.ne_zero _

/-- Archimedean absolute value and all nontrivial p-adic norms of the
arbitrary-isometry tangent modulus multiply to one. -/
theorem rationalIsometrySkewAdjointDetScalar_product_formula :
    ENNReal.ofReal
          |((rationalIsometrySkewAdjointDetScalar U V e : ℚ) : ℝ)| *
        (∏ q ∈ Rat.padicNormPrimeSupport
            (rationalIsometrySkewAdjointDetScalar U V e),
          Rat.padicNormENNRealAtPrime
            (rationalIsometrySkewAdjointDetScalar U V e) q) = 1 := by
  exact Rat.ofReal_abs_mul_prod_padicNormENNRealAtPrime_eq_one
    (rationalIsometrySkewAdjointDetScalar U V e)
    (rationalIsometrySkewAdjointDetScalar_ne_zero U V e)

end RationalQuadraticSpaceMatrix

end
