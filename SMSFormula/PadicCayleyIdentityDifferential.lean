import SMSFormula.PadicCayleyHomeomorph
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Identity and differential of the p-adic Cayley map

The explicit transported skew-adjoint source contains zero, and the
special-orthogonal inverse domain contains the matrix identity. The ambient
p-adic Cayley forward map has a two-sided inverse denominator derivative.
At zero, this derivative is `H ↦ 2 • H`.

No top-form or measure transport, chart gluing, or stabilizer-volume
calculation is introduced.
-/

noncomputable section

open scoped Matrix Matrix.Norms.Operator Topology

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Zero lies in the ambient p-adic Cayley source. -/
@[simp]
theorem zero_mem_padicCayleySource
    (p : ℕ) [Fact (Nat.Prime p)] :
    (0 : Matrix ι ι ℚ_[p]) ∈ padicCayleySource p := by
  change IsUnit (1 - (0 : Matrix ι ι ℚ_[p]))
  simp

/-- Zero lies in the explicit transported skew-adjoint Cayley source. -/
@[simp]
theorem zero_mem_skewAdjointPadicCayleySource
    (F : Matrix ι ι ℚ) (p : ℕ) [Fact (Nat.Prime p)] :
    (0 : (skewAdjointMatricesLieSubalgebra
      (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule) ∈
        skewAdjointPadicCayleySource F p := by
  exact zero_mem_padicCayleySource p

/-- The explicit ambient derivative of the p-adic Cayley map at `X`. -/
def padicCayleyForwardDerivative
    (p : ℕ) [Fact (Nat.Prime p)] (X : Matrix ι ι ℚ_[p]) :
    Matrix ι ι ℚ_[p] →L[ℚ_[p]] Matrix ι ι ℚ_[p] :=
  (2 : ℚ_[p]) •
    ContinuousLinearMap.mulLeftRight ℚ_[p] (Matrix ι ι ℚ_[p])
      (1 - X)⁻¹ (1 - X)⁻¹

@[simp]
theorem padicCayleyForwardDerivative_apply
    (p : ℕ) [Fact (Nat.Prime p)] (X H : Matrix ι ι ℚ_[p]) :
    padicCayleyForwardDerivative p X H =
      2 • ((1 - X)⁻¹ * H * (1 - X)⁻¹) := by
  rfl

/-- The derivative of nonsingular inversion at a p-adic matrix unit. -/
theorem hasFDerivAt_padicMatrixInv
    (p : ℕ) [Fact (Nat.Prime p)] (A : Matrix ι ι ℚ_[p]) (hA : IsUnit A) :
    HasFDerivAt
      (fun B : Matrix ι ι ℚ_[p] ↦ B⁻¹)
      (-ContinuousLinearMap.mulLeftRight ℚ_[p] (Matrix ι ι ℚ_[p]) A⁻¹ A⁻¹)
      A := by
  letI : CompleteSpace (Matrix ι ι ℚ_[p]) := FiniteDimensional.complete ℚ_[p] _
  rw [show (fun B : Matrix ι ι ℚ_[p] ↦ B⁻¹) = Ring.inverse from
    funext fun B ↦ Matrix.nonsing_inv_eq_ringInverse B]
  have hInv : (↑hA.unit⁻¹ : Matrix ι ι ℚ_[p]) = A⁻¹ := by
    rw [Matrix.coe_units_inv, hA.unit_spec]
  simpa only [hA.unit_spec, hInv] using
    (hasFDerivAt_ringInverse (𝕜 := ℚ_[p]) hA.unit)

set_option backward.isDefEq.respectTransparency false in
/-- The ambient p-adic Cayley map has the explicit two-sided inverse
denominator derivative at every point of its source. -/
theorem hasFDerivAt_padicCayleyForwardMatrix
    (p : ℕ) [Fact (Nat.Prime p)] (X : Matrix ι ι ℚ_[p])
    (hX : X ∈ padicCayleySource p) :
    HasFDerivAt
      (padicCayleyForwardMatrix (ι := ι) p)
      (padicCayleyForwardDerivative p X)
      X := by
  have hden := (hasFDerivAt_id (𝕜 := ℚ_[p]) X).const_sub
    (1 : Matrix ι ι ℚ_[p])
  have hinv := (hasFDerivAt_padicMatrixInv p (1 - X) hX).comp X hden
  have hscaled := (hinv.const_smul (2 : ℚ_[p])).sub_const (1 : Matrix ι ι ℚ_[p])
  refine (hscaled.congr_fderiv ?_).congr_of_eventuallyEq ?_
  · ext H i j
    simp [padicCayleyForwardDerivative, ContinuousLinearMap.mulLeftRight_apply]
  · filter_upwards [(isOpen_padicCayleySource p).mem_nhds hX] with Y hY
    apply eq_sub_of_add_eq
    rw [padicCayleyForwardMatrix_add_one p Y hY, padicCayleyTwoMatrix,
      Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- The derivative of the ambient p-adic Cayley forward map at zero is
scalar multiplication by `2`. -/
theorem hasFDerivAt_padicCayleyForwardMatrix_zero
    (p : ℕ) [Fact (Nat.Prime p)] :
    HasFDerivAt
      (padicCayleyForwardMatrix (ι := ι) p)
      ((2 : ℚ_[p]) •
        ContinuousLinearMap.id ℚ_[p] (Matrix ι ι ℚ_[p]))
      0 := by
  convert hasFDerivAt_padicCayleyForwardMatrix p (0 : Matrix ι ι ℚ_[p])
    (zero_mem_padicCayleySource p) using 1
  ext H i j
  simp [padicCayleyForwardDerivative, ContinuousLinearMap.mulLeftRight_apply]

end Matrix
