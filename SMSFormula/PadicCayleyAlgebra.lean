import SMSFormula.CayleyRingAlgebra
import Mathlib.NumberTheory.Padics.PadicNumbers

/-!
# Algebraic p-adic Cayley coordinates

This file defines the ambient p-adic Cayley transform

`X ↦ (1 + X) * (1 - X)⁻¹`

and its inverse formula

`g ↦ (g + 1)⁻¹ * (g - 1)`.

The source and inverse domains explicitly require `1 - X` and `g + 1` to be
matrix units. Characteristic zero makes the scalar matrix `2` a unit, which
gives both domain transfers and the exact forward/inverse identities. The
forward formula is also exposed on the rationally transported skew-adjoint
model.

No claim is made here that the forward image is orthogonal or determinant
one, and no p-adic group chart or group measure is constructed.
-/

noncomputable section

open scoped Matrix

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The ambient source on which `1 - X` is invertible. -/
def padicCayleySource (p : ℕ) [Fact (Nat.Prime p)] :
    Set (Matrix ι ι ℚ_[p]) :=
  {X | IsUnit (1 - X)}

/-- The source condition restricted to the transported skew-adjoint model. -/
def skewAdjointPadicCayleySource
    (F : Matrix ι ι ℚ) (p : ℕ) [Fact (Nat.Prime p)] :
    Set ((skewAdjointMatricesLieSubalgebra
      (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule) :=
  {X | (X : Matrix ι ι ℚ_[p]) ∈ padicCayleySource p}

/-- The ambient inverse domain on which `g + 1` is invertible. -/
def padicCayleyInverseDomain (p : ℕ) [Fact (Nat.Prime p)] :
    Set (Matrix ι ι ℚ_[p]) :=
  {g | IsUnit (g + 1)}

/-- The ambient p-adic Cayley forward formula. -/
def padicCayleyForwardMatrix (p : ℕ) [Fact (Nat.Prime p)]
    (X : Matrix ι ι ℚ_[p]) : Matrix ι ι ℚ_[p] :=
  (1 + X) * (1 - X)⁻¹

/-- The Cayley forward formula on the transported skew-adjoint model. -/
def skewAdjointPadicCayleyForwardMatrix
    (F : Matrix ι ι ℚ) (p : ℕ) [Fact (Nat.Prime p)]
    (X : (skewAdjointMatricesLieSubalgebra
      (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule) :
    Matrix ι ι ℚ_[p] :=
  padicCayleyForwardMatrix p X

/-- The ambient p-adic Cayley inverse formula. -/
def padicCayleyInverseMatrix (p : ℕ) [Fact (Nat.Prime p)]
    (g : Matrix ι ι ℚ_[p]) : Matrix ι ι ℚ_[p] :=
  (g + 1)⁻¹ * (g - 1)

/-- The central scalar matrix `2`, retained explicitly in the domain
identities. -/
def padicCayleyTwoMatrix (p : ℕ) [Fact (Nat.Prime p)] :
    Matrix ι ι ℚ_[p] :=
  Matrix.scalar ι 2

private theorem padicCayley_two_isUnit (p : ℕ) [Fact (Nat.Prime p)] :
    IsUnit (2 : ℚ_[p]) :=
  isUnit_iff_ne_zero.mpr (by norm_num)

/-- The forward inverse-domain matrix is twice the inverse source matrix. -/
theorem padicCayleyForwardMatrix_add_one
    (p : ℕ) [Fact (Nat.Prime p)] (X : Matrix ι ι ℚ_[p])
    (hX : X ∈ padicCayleySource p) :
    padicCayleyForwardMatrix p X + 1 =
      padicCayleyTwoMatrix (ι := ι) p * (1 - X)⁻¹ :=
  cayleyRingForwardMatrix_add_one X hX

/-- The forward map carries its source into the inverse domain. -/
theorem padicCayleyForwardMatrix_mem_inverseDomain
    (p : ℕ) [Fact (Nat.Prime p)] (X : Matrix ι ι ℚ_[p])
    (hX : X ∈ padicCayleySource p) :
    padicCayleyForwardMatrix p X ∈ padicCayleyInverseDomain p :=
  cayleyRingForwardMatrix_mem_inverseDomain (padicCayley_two_isUnit p) X hX

/-- Applying the inverse formula after the forward formula recovers `X`. -/
theorem padicCayleyInverseMatrix_forward
    (p : ℕ) [Fact (Nat.Prime p)] (X : Matrix ι ι ℚ_[p])
    (hX : X ∈ padicCayleySource p) :
    padicCayleyInverseMatrix p (padicCayleyForwardMatrix p X) = X :=
  cayleyRingInverseMatrix_forward (padicCayley_two_isUnit p) X hX

/-- The inverse formula's source matrix is the inverse target matrix times
the scalar matrix `2`. -/
theorem one_sub_padicCayleyInverseMatrix
    (p : ℕ) [Fact (Nat.Prime p)] (g : Matrix ι ι ℚ_[p])
    (hg : g ∈ padicCayleyInverseDomain p) :
    1 - padicCayleyInverseMatrix p g =
      (g + 1)⁻¹ * padicCayleyTwoMatrix (ι := ι) p := by
  rw [padicCayleyInverseMatrix]
  exact one_sub_cayleyRingInverseMatrix g hg

/-- The inverse formula carries the inverse domain back into the source. -/
theorem padicCayleyInverseMatrix_mem_source
    (p : ℕ) [Fact (Nat.Prime p)] (g : Matrix ι ι ℚ_[p])
    (hg : g ∈ padicCayleyInverseDomain p) :
    padicCayleyInverseMatrix p g ∈ padicCayleySource p :=
  cayleyRingInverseMatrix_mem_source (padicCayley_two_isUnit p) g hg

/-- Applying the forward formula after the inverse formula recovers `g`. -/
theorem padicCayleyForwardMatrix_inverse
    (p : ℕ) [Fact (Nat.Prime p)] (g : Matrix ι ι ℚ_[p])
    (hg : g ∈ padicCayleyInverseDomain p) :
    padicCayleyForwardMatrix p (padicCayleyInverseMatrix p g) = g :=
  cayleyRingForwardMatrix_inverse (padicCayley_two_isUnit p) g hg

@[simp]
theorem skewAdjointPadicCayleyForwardMatrix_apply
    (F : Matrix ι ι ℚ) (p : ℕ) [Fact (Nat.Prime p)]
    (X : (skewAdjointMatricesLieSubalgebra
      (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule) :
    skewAdjointPadicCayleyForwardMatrix F p X =
      padicCayleyForwardMatrix p (X : Matrix ι ι ℚ_[p]) :=
  rfl

theorem isUnit_one_sub_cayleyConjugate_iff
    {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M N X : Matrix ι ι R) (hMN : M * N = 1) (hNM : N * M = 1) :
    IsUnit (1 - M * X * N) ↔ IsUnit (1 - X) := by
  have hM : IsUnit M := isUnit_iff_exists_inv.mpr ⟨N, hMN⟩
  have hN : IsUnit N := isUnit_iff_exists_inv.mpr ⟨M, hNM⟩
  constructor
  · intro h
    have hprod : IsUnit (N * (1 - M * X * N) * M) :=
      by simpa only [Matrix.mul_assoc] using hN.mul (h.mul hM)
    have heq : N * (1 - M * X * N) * M = 1 - X := by
      calc
        N * (1 - M * X * N) * M =
            N * M - N * M * X * N * M := by noncomm_ring
        _ = 1 - X := by
          rw [hNM, Matrix.one_mul, Matrix.mul_assoc X N M, hNM,
            Matrix.mul_one]
    rw [heq] at hprod
    exact hprod
  · intro h
    have hprod : IsUnit (M * (1 - X) * N) :=
      by simpa only [Matrix.mul_assoc] using hM.mul (h.mul hN)
    have heq : M * (1 - X) * N = 1 - M * X * N := by
      calc
        M * (1 - X) * N = M * N - M * X * N := by noncomm_ring
        _ = 1 - M * X * N := by rw [hMN]
    rw [heq] at hprod
    exact hprod

private theorem nonsing_inv_one_sub_cayleyConjugate
    {R : Type*} [Field R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M N X : Matrix ι ι R) (hMN : M * N = 1) (hNM : N * M = 1)
    (hX : IsUnit (1 - X)) :
    (1 - M * X * N)⁻¹ = M * (1 - X)⁻¹ * N := by
  let B := 1 - M * X * N
  have hB : IsUnit B :=
    (isUnit_one_sub_cayleyConjugate_iff M N X hMN hNM).2 hX
  have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have hXdet : IsUnit (1 - X).det :=
    (Matrix.isUnit_iff_isUnit_det (1 - X)).mp hX
  apply hB.mul_left_cancel
  change B * B⁻¹ = B * (M * (1 - X)⁻¹ * N)
  rw [Matrix.mul_nonsing_inv B hBdet]
  change 1 = (1 - M * X * N) * (M * (1 - X)⁻¹ * N)
  symm
  calc
    (1 - M * X * N) * (M * (1 - X)⁻¹ * N) =
        M * (1 - X)⁻¹ * N - M * X * N * M * (1 - X)⁻¹ * N := by
      noncomm_ring
    _ = M * (1 - X)⁻¹ * N - M * X * (1 - X)⁻¹ * N := by
      rw [show M * X * N * M * (1 - X)⁻¹ * N =
          M * X * (N * M) * (1 - X)⁻¹ * N by
        simp only [Matrix.mul_assoc]]
      rw [hNM, Matrix.mul_one]
    _ = M * ((1 - X) * (1 - X)⁻¹) * N := by noncomm_ring
    _ = M * N := by rw [Matrix.mul_nonsing_inv (1 - X) hXdet]; simp
    _ = 1 := hMN

theorem padicCayleyForwardMatrix_cayleyConjugate
    (p : ℕ) [Fact (Nat.Prime p)]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M N X : Matrix ι ι ℚ_[p]) (hMN : M * N = 1) (hNM : N * M = 1)
    (hX : X ∈ Matrix.padicCayleySource p) :
    Matrix.padicCayleyForwardMatrix p (M * X * N) =
      M * Matrix.padicCayleyForwardMatrix p X * N := by
  rw [Matrix.padicCayleyForwardMatrix, Matrix.padicCayleyForwardMatrix]
  rw [nonsing_inv_one_sub_cayleyConjugate M N X hMN hNM hX]
  calc
    (1 + M * X * N) * (M * (1 - X)⁻¹ * N) =
        M * (1 - X)⁻¹ * N + M * X * N * M * (1 - X)⁻¹ * N := by
      noncomm_ring
    _ = M * (1 - X)⁻¹ * N + M * X * (1 - X)⁻¹ * N := by
      rw [show M * X * N * M * (1 - X)⁻¹ * N =
          M * X * (N * M) * (1 - X)⁻¹ * N by
        simp only [Matrix.mul_assoc]]
      rw [hNM, Matrix.mul_one]
    _ = M * ((1 + X) * (1 - X)⁻¹) * N := by noncomm_ring

theorem isUnit_one_add_cayleyConjugate_iff
    {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M N X : Matrix ι ι R) (hMN : M * N = 1) (hNM : N * M = 1) :
    IsUnit (M * X * N + 1) ↔ IsUnit (X + 1) := by
  simpa [sub_eq_add_neg, add_comm] using
    (isUnit_one_sub_cayleyConjugate_iff M N (-X) hMN hNM)

end Matrix
