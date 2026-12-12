import SMSFormula.RationalAdeleVectorComplexGaussianTheta

/-!
# Finite-dimensional shifted Gaussian theta transformation

The finite-dimensional real-scale theta theorem follows from the complex
theorem at a positive real scale. The normalization uses the positive real
square root of the scaled determinant.
-/

noncomputable section

open Matrix

namespace PositiveDefiniteIntegralLattice

/-- The centered full inverse Gaussian is pointwise the head dual Gaussian
times the centered inverse-Schur Gaussian. -/
theorem centeredMatrixGaussianSummand_inv_eq_head_mul_schur
    {n : ℕ} (S : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
    (hS : S.PosDef) {a : ℝ} (ha : 0 < a)
    (r : Unit ⊕ Fin n → ℝ) (l : ℤ) (v : Fin n → ℤ) :
    centeredMatrixGaussianSummand S⁻¹ (1 / a) r
        (Sum.elim (fun _ => l) v) =
      Complex.exp
          (-Real.pi / ((a : ℂ) *
              (S (Sum.inl ()) (Sum.inl ()) : ℂ)) *
            ((l : ℂ) - (r (Sum.inl ()) : ℂ)) ^ 2) *
        centeredMatrixGaussianSummand
          (sumInrSchurComplement S)⁻¹ (1 / a)
          (sumInrTransformedRealLinear S r l) v := by
  have hs : S (Sum.inl ()) (Sum.inl ()) ≠ 0 :=
    (posDef_sumInl_entry_pos S hS).ne'
  have hquad := shiftedInverseQuadratic_eq_sumInrSchur S hS r l v
  rw [centeredMatrixGaussianSummand, centeredMatrixGaussianSummand]
  have hy :
      (fun i => ((Sum.elim (fun _ : Unit => l) v i : ℤ) : ℝ) - r i) =
        Sum.elim (fun _ => (l : ℝ) - r (Sum.inl ()))
          (fun j => (v j : ℝ) - r (Sum.inr j)) := by
    funext i
    rcases i with i | i
    · cases i
      rfl
    · rfl
  rw [hy]
  rw [hquad]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  field_simp [ha.ne', hs]
  ring

private theorem complex_normalization_of_pos_real
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}
    {a : ℝ} (ha : 0 < a) :
    complexShiftedMatrixThetaNormalization S (a : ℂ) =
      shiftedMatrixThetaNormalization S a := by
  have hhalf : (a : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt a : ℂ) := by
    simpa using cpow_half_ofReal_mul_eq_sqrt ha (s := 1) one_pos
  have hsqrt (n : ℕ) : Real.sqrt (a ^ n) = Real.sqrt a ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg ha.le n), ih]
  rw [complexShiftedMatrixThetaNormalization, shiftedMatrixThetaNormalization,
    hhalf, Real.sqrt_mul (pow_nonneg ha.le _), hsqrt, Complex.ofReal_mul,
    Complex.ofReal_pow]

/-- Finite-dimensional shifted Gaussian theta transformation.  A positive-
real matrix Gaussian with purely imaginary linear term transforms to the
determinant-normalized centered Gaussian for the inverse matrix. -/
theorem tsum_shiftedMatrixGaussianSummand_pureImaginaryLinear_eq_centered_inv
    (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef)
    {a : ℝ} (ha : 0 < a) (r : Fin n → ℝ) :
    (∑' z : Fin n → ℤ,
        shiftedMatrixGaussianSummand S (a : ℂ)
          (pureImaginaryLinear r) z) =
      shiftedMatrixThetaNormalization S a *
        ∑' y : Fin n → ℤ,
          centeredMatrixGaussianSummand S⁻¹ (1 / a) r y := by
  have h := tsum_shiftedMatrixGaussianSummand_complex_pureImaginaryLinear_eq_centered_inv
    n S hS (b := (a : ℂ)) (by simpa using ha) r
  rw [complex_normalization_of_pos_real ha] at h
  simpa only [complexCenteredMatrixGaussianSummand, centeredMatrixGaussianSummand,
    one_div, Complex.ofReal_inv] using h

/-- Zero-shift specialization of the finite-dimensional matrix theta
transformation. -/
theorem tsum_shiftedMatrixGaussianSummand_zero_eq_centered_inv
    (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef)
    {a : ℝ} (ha : 0 < a) :
    (∑' z : Fin n → ℤ,
        shiftedMatrixGaussianSummand S (a : ℂ) 0 z) =
      shiftedMatrixThetaNormalization S a *
        ∑' y : Fin n → ℤ,
          centeredMatrixGaussianSummand S⁻¹ (1 / a) 0 y := by
  have hzero : pureImaginaryLinear (0 : Fin n → ℝ) = 0 := by
    funext i
    simp [pureImaginaryLinear]
  rw [← hzero]
  exact tsum_shiftedMatrixGaussianSummand_pureImaginaryLinear_eq_centered_inv
    n S hS ha (0 : Fin n → ℝ)

end PositiveDefiniteIntegralLattice
