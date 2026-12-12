import SMSFormula.PadicCayleyLeftTrivializedDetNonzero

/-!
# Inverse determinant identities for the p-adic Cayley differential

At every point of the explicit Cayley source for a nonsingular rational
form, the determinants of the intrinsic left-trivialized derivative and its
explicit inverse are mutual inverses and multiply to one.

This file does not evaluate either determinant, compute a determinant norm,
pull back a determinant form, transport a measure, or glue charts.
-/

noncomputable section

open scoped Matrix Matrix.Norms.Operator Topology

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The determinant of the explicit inverse is the inverse determinant of
the intrinsic left-trivialized derivative. -/
theorem det_skewAdjointPadicCayleyLeftTrivializedInverse_eq_inv
    (F : Matrix ι ι ℚ) (p : ℕ) [Fact (Nat.Prime p)]
    (hF : F.det ≠ 0)
    (X : (skewAdjointMatricesLieSubalgebra
      (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule)
    (hX : X ∈ skewAdjointPadicCayleySource F p) :
    LinearMap.det
        (skewAdjointPadicCayleyLeftTrivializedInverse F p X).toLinearMap =
      (LinearMap.det
        (skewAdjointPadicCayleyLeftTrivializedEndomorphism
          F p X hX).toLinearMap)⁻¹ := by
  change LinearMap.det
      (skewAdjointPadicCayleyLeftTrivializedContinuousLinearEquiv
        F p hF X hX).toLinearEquiv.symm.toLinearMap =
    (LinearMap.det
      (skewAdjointPadicCayleyLeftTrivializedContinuousLinearEquiv
        F p hF X hX).toLinearEquiv.toLinearMap)⁻¹
  exact LinearEquiv.det_coe_symm _

end Matrix
