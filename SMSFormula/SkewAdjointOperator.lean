import Mathlib.Algebra.Lie.SkewAdjoint
import Mathlib.Tactic.Abel

/-! # The defining kernel of skew-adjoint matrices -/

noncomputable section

open scoped Matrix

namespace Matrix

-- Keep the universe parameter names from the original declarations.
universe u_1 u_4

variable {R : Type u_1} {ι : Type u_4} [Fintype ι] [DecidableEq ι]

/-- The linear operator whose kernel consists of the matrices skew-adjoint
with respect to `F`. -/
def skewAdjointOperator [CommRing R] (F : Matrix ι ι R) :
    Matrix ι ι R →ₗ[R] Matrix ι ι R where
  toFun X := Xᵀ * F + F * X
  map_add' X Y := by
    simp [Matrix.add_mul, Matrix.mul_add]
    abel
  map_smul' a X := by simp

@[simp]
theorem skewAdjointOperator_apply [CommRing R] (F X : Matrix ι ι R) :
    skewAdjointOperator F X = Xᵀ * F + F * X :=
  rfl

theorem mem_ker_skewAdjointOperator_iff [CommRing R] (F X : Matrix ι ι R) :
    X ∈ LinearMap.ker (skewAdjointOperator F) ↔
      X ∈ skewAdjointMatricesLieSubalgebra F := by
  rw [LinearMap.mem_ker, skewAdjointOperator_apply,
    mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  simp only [Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.mul_neg]
  constructor
  · exact fun h ↦ eq_neg_of_add_eq_zero_left h
  · intro h
    rw [h, neg_add_cancel]

/-- The defining-kernel model of the skew-adjoint matrix Lie subalgebra. -/
def skewAdjointOperatorKerEquiv [CommRing R] (F : Matrix ι ι R) :
    LinearMap.ker (skewAdjointOperator F) ≃ₗ[R]
      skewAdjointMatricesLieSubalgebra F where
  toFun X := ⟨X, (mem_ker_skewAdjointOperator_iff F X).mp X.property⟩
  invFun X := ⟨X, (mem_ker_skewAdjointOperator_iff F X).mpr X.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem coe_skewAdjointOperatorKerEquiv_apply [CommRing R] (F : Matrix ι ι R)
    (X : LinearMap.ker (skewAdjointOperator F)) :
    (skewAdjointOperatorKerEquiv F X : Matrix ι ι R) = X :=
  rfl

@[simp]
theorem coe_skewAdjointOperatorKerEquiv_symm_apply [CommRing R]
    (F : Matrix ι ι R) (X : skewAdjointMatricesLieSubalgebra F) :
    ((skewAdjointOperatorKerEquiv F).symm X : Matrix ι ι R) = X :=
  rfl

end Matrix
