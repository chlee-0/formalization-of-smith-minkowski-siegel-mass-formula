import SMSFormula.SkewAdjointOperator

noncomputable section
open scoped Matrix

namespace Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private theorem isSkewAdjoint_rectangularConj
    {F : Matrix ι ι ℚ} {G : Matrix κ κ ℚ}
    (M : Matrix κ ι ℚ) (N : Matrix ι κ ℚ)
    (hleft : Mᵀ * G = F * N) (hright : Nᵀ * F = G * M)
    {X : Matrix ι ι ℚ} (hX : X ∈ skewAdjointMatricesLieSubalgebra F) :
    M * X * N ∈ skewAdjointMatricesLieSubalgebra G := by
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule] at hX ⊢
  simp only [Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.mul_neg] at hX ⊢
  calc
    (M * X * N)ᵀ * G = Nᵀ * (Xᵀ * (Mᵀ * G)) := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Nᵀ * (Xᵀ * F) * N := by rw [hleft]; simp only [Matrix.mul_assoc]
    _ = -(G * (M * X * N)) := by
      rw [hX]
      simp only [Matrix.mul_neg, Matrix.neg_mul]
      rw [← Matrix.mul_assoc (Nᵀ), hright]
      simp only [Matrix.mul_assoc]

/-- Rectangular matrix conjugation along inverse Gram congruences. -/
def skewAdjointRectangularConjugation
    (F : Matrix ι ι ℚ) (G : Matrix κ κ ℚ)
    (M : Matrix κ ι ℚ) (N : Matrix ι κ ℚ)
    (hMN : M * N = 1) (hNM : N * M = 1) (hform : Mᵀ * G * M = F) :
    skewAdjointMatricesLieSubalgebra F ≃ₗ[ℚ] skewAdjointMatricesLieSubalgebra G := by
  have hleft : Mᵀ * G = F * N := by
    rw [← hform, Matrix.mul_assoc, hMN, Matrix.mul_one]
  have hright : Nᵀ * F = G * M := by
    rw [← hform, ← Matrix.mul_assoc (Nᵀ), ← Matrix.mul_assoc (Nᵀ),
      ← Matrix.transpose_mul, hMN, Matrix.transpose_one, Matrix.one_mul]
  exact
    { toFun := fun X ↦ ⟨M * X.1 * N, isSkewAdjoint_rectangularConj M N hleft hright X.2⟩
      invFun := fun Y ↦ ⟨N * Y.1 * M, isSkewAdjoint_rectangularConj N M hright hleft Y.2⟩
      left_inv := by
        intro X
        apply Subtype.ext
        change N * (M * X.1 * N) * M = X.1
        calc
          _ = (N * M) * X.1 * (N * M) := by simp only [Matrix.mul_assoc]
          _ = _ := by simp [hNM]
      right_inv := by
        intro Y
        apply Subtype.ext
        change M * (N * Y.1 * M) * N = Y.1
        calc
          _ = (M * N) * Y.1 * (M * N) := by simp only [Matrix.mul_assoc]
          _ = _ := by simp [hMN]
      map_add' := by
        intro X Y
        apply Subtype.ext
        change M * (X.1 + Y.1) * N = M * X.1 * N + M * Y.1 * N
        rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := by
        intro a X
        apply Subtype.ext
        change M * (a • X.1) * N = a • (M * X.1 * N)
        simp }

end Matrix

end
