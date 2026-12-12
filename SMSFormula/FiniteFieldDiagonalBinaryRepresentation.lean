import SMSFormula.QuadraticReflection
import Mathlib.FieldTheory.Finite.Basic

/-!
# Binary diagonal representations over odd finite fields

Over a finite field of odd characteristic, every binary diagonal form
`a x² + b y²` with `a, b ≠ 0` represents every scalar.  The two value sets
`{a x²}` and `{c - b y²}` each have `(q + 1) / 2` elements, so they meet; this
is Mathlib's `FiniteField.exists_root_sum_quadratic`.  No finite orthogonal
group order is used.
-/

noncomputable section

namespace PositiveDefiniteIntegralLattice

/-- A binary diagonal form with nonzero coefficients over an odd finite field
represents every scalar. -/
theorem exists_diagonalBinaryVector_gramQuadraticValue_eq
    {K : Type*} [Field K] [Fintype K] (hchar : ringChar K ≠ 2)
    (a b c : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ v : Fin 2 → K, gramQuadraticValue (Matrix.diagonal ![a, b]) v = c := by
  open Polynomial in
  obtain ⟨x, y, hxy⟩ := FiniteField.exists_root_sum_quadratic
    (f := C a * X ^ 2) (g := C b * X ^ 2 - C c)
    (by rw [degree_C_mul_X_pow 2 ha]; rfl)
    (by rw [degree_sub_C (by rw [degree_C_mul_X_pow 2 hb]; decide),
      degree_C_mul_X_pow 2 hb]; rfl)
    (FiniteField.odd_card_of_char_ne_two hchar)
  refine ⟨![x, y], ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_sub] at hxy
  simp only [gramQuadraticValue, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination hxy

end PositiveDefiniteIntegralLattice
