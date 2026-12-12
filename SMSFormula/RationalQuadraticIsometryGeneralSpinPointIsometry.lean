import SMSFormula.RationalQuadraticIsometryCliffordBaseChange
import SMSFormula.RationalCliffordGeneralSpinNaturality

/-!
# Intrinsic general-Spin points as quadratic self-isometries

A native special-orthogonal matrix point over an arbitrary commutative rational
algebra acts as a quadratic self-isometry, and the stored basis graph of an
intrinsic general-Spin point extends to the whole native vector module.  These
facts, and the coefficient-extension naturality of the arbitrary-isometry
Clifford transport, use no anisotropic presentation; the presentation transport is in
`SMSFormula.RationalQuadraticIsometryGeneralSpinTransport`.
-/

noncomputable section

open scoped Matrix TensorProduct

namespace RationalQuadraticSpaceMatrix

variable {r : ℕ} (U : RationalQuadraticSpaceMatrix r)
variable (A : Type*) [CommRing A] [Algebra ℚ A]

/-- A native special-orthogonal matrix point over an arbitrary commutative
rational algebra acts as a quadratic self-isometry. -/
def specialOrthogonalMatrixPointIsometryEquiv
    (g : U.specialOrthogonalMatrixPoint A) :
    (U.commutativeScalarExtensionQuadraticForm A).IsometryEquiv
      (U.commutativeScalarExtensionQuadraticForm A) := by
  letI : Invertible (2 : A) := rationalAlgebraInvertibleTwo A
  let G := U.specialOrthogonalMatrixPointToGroup A g
  let e : (Fin r → A) ≃ₗ[A] (Fin r → A) :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv A (Fin r → A))
      (Matrix.GeneralLinearGroup.toLin G.1.1)
  have he : LinearMap.toMatrix' e.toLinearMap = g.1 := by
    change LinearMap.toMatrix' (Matrix.toLin' G.1.1.1) = g.1
    rw [LinearMap.toMatrix'_toLin']
    exact U.specialOrthogonalMatrixPointEquivGroup A |>.left_inv g |>
      congrArg Subtype.val
  have hmatrix :
      QuadraticForm.toMatrix' ((U.commutativeScalarExtensionQuadraticForm A).comp
        e.toLinearMap) =
      QuadraticForm.toMatrix' (U.commutativeScalarExtensionQuadraticForm A) := by
    rw [QuadraticForm.toMatrix'_comp, he,
      U.commutativeScalarExtensionQuadraticForm_toMatrix' A]
    simpa [commutativeScalarExtensionFormMatrix,
      specialOrthogonalMappedFormMatrix] using g.2.1
  have hassoc :
      ((U.commutativeScalarExtensionQuadraticForm A).comp
        e.toLinearMap).associated =
      (U.commutativeScalarExtensionQuadraticForm A).associated :=
    (LinearMap.toMatrix₂' A).injective hmatrix
  exact
    { toLinearEquiv := e
      map_app' := fun x ↦ by
        calc
          U.commutativeScalarExtensionQuadraticForm A (e x) =
              ((U.commutativeScalarExtensionQuadraticForm A).comp
                e.toLinearMap) x := rfl
          _ = ((U.commutativeScalarExtensionQuadraticForm A).comp
                e.toLinearMap).associated x x :=
              (((U.commutativeScalarExtensionQuadraticForm A).comp
                e.toLinearMap).associated_eq_self_apply ℕ x).symm
          _ = (U.commutativeScalarExtensionQuadraticForm A).associated x x :=
              congrArg (fun B ↦ B x x) hassoc
          _ = U.commutativeScalarExtensionQuadraticForm A x :=
              (U.commutativeScalarExtensionQuadraticForm A).associated_eq_self_apply ℕ x }

@[simp]
theorem specialOrthogonalMatrixPointIsometryEquiv_toMatrix'
    (g : U.specialOrthogonalMatrixPoint A) :
    LinearMap.toMatrix'
        (U.specialOrthogonalMatrixPointIsometryEquiv A g).toLinearEquiv.toLinearMap =
      g.1 := by
  letI : Invertible (2 : A) := rationalAlgebraInvertibleTwo A
  simp only [specialOrthogonalMatrixPointIsometryEquiv]
  change LinearMap.toMatrix' (Matrix.toLin'
      (U.specialOrthogonalMatrixPointToGroup A g).1.1.1) = g.1
  rw [LinearMap.toMatrix'_toLin']
  exact U.specialOrthogonalMatrixPointEquivGroup A |>.left_inv g |>
    congrArg Subtype.val

@[simp]
theorem specialOrthogonalMatrixPointIsometryEquiv_apply
    (g : U.specialOrthogonalMatrixPoint A) (y : Fin r → A) :
    U.specialOrthogonalMatrixPointIsometryEquiv A g y =
      Matrix.mulVec g.1 y := by
  rw [← U.specialOrthogonalMatrixPointIsometryEquiv_toMatrix' A g]
  change _ = Matrix.toLin'
    (LinearMap.toMatrix'
      (U.specialOrthogonalMatrixPointIsometryEquiv A g).toLinearEquiv.toLinearMap) y
  rw [Matrix.toLin'_toMatrix']
  rfl

namespace CliffordGeneralSpinIntrinsicPoint

/-- The stored basis graph of an intrinsic general-Spin point extends to the
whole native vector module. -/
theorem vectorGraph_coordinates
    (z : U.CliffordGeneralSpinIntrinsicPoint A) (v : Fin r → A) :
    (z.cliffordUnit : U.cliffordCoordinateBaseChangeAlgebra A) *
        U.cliffordCoordinateBaseChangeVectorOfCoordinates A v *
        ((z.cliffordUnit⁻¹ :
          (U.cliffordCoordinateBaseChangeAlgebra A)ˣ) :
            U.cliffordCoordinateBaseChangeAlgebra A) =
      U.cliffordCoordinateBaseChangeVectorOfCoordinates A
        (Matrix.mulVec z.matrixPoint.1 v) := by
  rw [cliffordCoordinateBaseChangeVectorOfCoordinates,
    U.cliffordCoordinateBaseChange_mul_sum_mul]
  simp_rw [z.vectorGraph, Finset.smul_sum, smul_smul]
  rw [cliffordCoordinateBaseChangeVectorOfCoordinates, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mulVec, dotProduct, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]

end CliffordGeneralSpinIntrinsicPoint

end RationalQuadraticSpaceMatrix

namespace RationalQuadraticSpaceMatrix

variable {r s : ℕ}
variable (U : RationalQuadraticSpaceMatrix r)
variable (V : RationalQuadraticSpaceMatrix s)
variable (e : U.quadraticForm.IsometryEquiv V.quadraticForm)
variable {A B : Type*}
variable [CommRing A] [Algebra ℚ A]
variable [CommRing B] [Algebra ℚ B]

open PositiveDefiniteIntegralLattice in
/-- Rational-isometry Clifford transport commutes literally with extension of
the coefficient algebra. -/
theorem rationalIsometryCliffordBaseChangeAlgEquiv_naturality
    (f : A →ₐ[ℚ] B) (z : U.cliffordCoordinateBaseChangeAlgebra A) :
    rationalIsometryCliffordBaseChangeAlgEquiv U V e B
        (U.cliffordCoordinateBaseChangeMap f z) =
      V.cliffordCoordinateBaseChangeMap f
        (rationalIsometryCliffordBaseChangeAlgEquiv U V e A z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a z =>
      rw [U.cliffordCoordinateBaseChangeMap_tmul,
        rationalIsometryCliffordBaseChangeAlgEquiv_tmul,
        rationalIsometryCliffordBaseChangeAlgEquiv_tmul,
        V.cliffordCoordinateBaseChangeMap_tmul]

end RationalQuadraticSpaceMatrix
