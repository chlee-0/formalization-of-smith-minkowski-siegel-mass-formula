import SMSFormula.PadicCayleyAlgebra

/-!
# Form preservation of the p-adic Cayley map

For a matrix skew-adjoint with respect to the scalar extension of a rational
form, the two Cayley numerators `1 + X` and `1 - X` induce the same form.
Cancelling the invertible source denominator proves that the Cayley forward
matrix preserves the form.

This file does not prove determinant one, package an `SO`-valued map, add
topology, or transport a measure.
-/

noncomputable section

open scoped Matrix

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- On the explicit unit source, the transported skew-adjoint Cayley forward
matrix preserves the scalar-extended rational form. -/
theorem skewAdjointPadicCayleyForwardMatrix_formPreserving
    (F : Matrix ι ι ℚ) (p : ℕ) [Fact (Nat.Prime p)]
    (X : (skewAdjointMatricesLieSubalgebra
      (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule)
    (hX : (X : Matrix ι ι ℚ_[p]) ∈ padicCayleySource p) :
    (skewAdjointPadicCayleyForwardMatrix F p X)ᵀ *
          F.map (algebraMap ℚ ℚ_[p]) *
          skewAdjointPadicCayleyForwardMatrix F p X =
      F.map (algebraMap ℚ ℚ_[p]) :=
  skewAdjointCayleyRingForwardMatrix_formPreserving (F.map (algebraMap ℚ ℚ_[p])) X hX

end Matrix
