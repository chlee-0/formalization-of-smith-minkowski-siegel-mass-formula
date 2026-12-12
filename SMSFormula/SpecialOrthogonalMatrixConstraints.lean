import SMSFormula.SkewAdjointOperator
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # Algebraic constraints for form preservation and determinant one -/

open scoped Matrix

namespace Matrix

variable {R ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The polynomial constraint cutting out matrices that preserve `F`. -/
def formPreservingConstraint [CommRing R] (F : Matrix ι ι R) :
    Matrix ι ι R → Matrix ι ι R :=
  fun g ↦ gᵀ * F * g - F

omit [DecidableEq ι] in
@[simp]
theorem formPreservingConstraint_apply [CommRing R]
    (F g : Matrix ι ι R) :
    formPreservingConstraint F g = gᵀ * F * g - F :=
  rfl

omit [DecidableEq ι] in
theorem formPreservingConstraint_eq_zero_iff [CommRing R]
    (F g : Matrix ι ι R) :
    formPreservingConstraint F g = 0 ↔ gᵀ * F * g = F := by
  rw [formPreservingConstraint_apply, sub_eq_zero]

@[simp]
theorem formPreservingConstraint_one [CommRing R] (F : Matrix ι ι R) :
    formPreservingConstraint F 1 = 0 := by
  simp [formPreservingConstraint]

/-- The subspace of symmetric square matrices. -/
def symmetricMatricesSubmodule [Semiring R] : Submodule R (Matrix ι ι R) where
  carrier := {X | X.IsSymm}
  zero_mem' := isSymm_zero
  add_mem' := fun hX hY ↦ hX.add hY
  smul_mem' := fun c _ hX ↦ hX.smul c

omit [Fintype ι] [DecidableEq ι] in
@[simp]
theorem mem_symmetricMatricesSubmodule [Semiring R] (X : Matrix ι ι R) :
    X ∈ symmetricMatricesSubmodule (R := R) (ι := ι) ↔ X.IsSymm :=
  Iff.rfl

omit [DecidableEq ι] in
/-- For a symmetric form, the form-preserving constraint is symmetric. -/
theorem formPreservingConstraint_isSymm [CommRing R]
    (F : Matrix ι ι R) (hF : F.IsSymm) (g : Matrix ι ι R) :
    (formPreservingConstraint F g).IsSymm := by
  simp [formPreservingConstraint, IsSymm, Matrix.transpose_mul, hF.eq, Matrix.mul_assoc]

/-- For a symmetric form, the skew-adjoint operator takes symmetric values. -/
theorem skewAdjointOperator_isSymm [CommRing R]
    (F : Matrix ι ι R) (hF : F.IsSymm) (X : Matrix ι ι R) :
    (skewAdjointOperator F X).IsSymm := by
  simp [skewAdjointOperator_apply, IsSymm, Matrix.transpose_mul, hF.eq, add_comm]

/-- The form-preserving constraint with codomain restricted to symmetric
matrices. -/
def symmetricFormPreservingConstraint [CommRing R]
    (F : Matrix ι ι R) (hF : F.IsSymm) :
    Matrix ι ι R → symmetricMatricesSubmodule (R := R) (ι := ι) :=
  fun g ↦ ⟨formPreservingConstraint F g, formPreservingConstraint_isSymm F hF g⟩

omit [DecidableEq ι] in
@[simp]
theorem coe_symmetricFormPreservingConstraint_apply [CommRing R]
    (F : Matrix ι ι R) (hF : F.IsSymm) (g : Matrix ι ι R) :
    (symmetricFormPreservingConstraint F hF g : Matrix ι ι R) =
      formPreservingConstraint F g :=
  rfl

/-- The polynomial constraint cutting out determinant-one matrices. -/
def determinantOneConstraint [CommRing R] (g : Matrix ι ι R) : R :=
  g.det - 1

@[simp]
theorem determinantOneConstraint_apply [CommRing R] (g : Matrix ι ι R) :
    determinantOneConstraint g = g.det - 1 :=
  rfl

/-- For a nonsingular form in characteristic different from two, every
skew-adjoint matrix has trace zero. Thus the determinant-one first-order
condition adds no new restriction to the form-preserving linearization. -/
theorem trace_eq_zero_of_mem_skewAdjoint [Field R]
    (F : Matrix ι ι R) (hF : F.det ≠ 0) (hchar : ringChar R ≠ 2)
    (X : skewAdjointMatricesLieSubalgebra F) :
    (X : Matrix ι ι R).trace = 0 := by
  have hFdet : IsUnit F.det := isUnit_iff_ne_zero.mpr hF
  have hFunit : IsUnit F := F.isUnit_iff_isUnit_det.mpr hFdet
  have hker : skewAdjointOperator F (X : Matrix ι ι R) = 0 :=
    LinearMap.mem_ker.mp
      ((mem_ker_skewAdjointOperator_iff F X).mpr X.property)
  have hEq : (X : Matrix ι ι R)ᵀ * F = -(F * X) :=
    eq_neg_of_add_eq_zero_left hker
  have hconj : F⁻¹ * (X : Matrix ι ι R)ᵀ * F = -(X : Matrix ι ι R) := by
    rw [Matrix.mul_assoc, hEq, Matrix.mul_neg, ← Matrix.mul_assoc,
      F.nonsing_inv_mul hFdet, one_mul]
  have htrace : (X : Matrix ι ι R).trace = -(X : Matrix ι ι R).trace := by
    calc
      (X : Matrix ι ι R).trace = (X : Matrix ι ι R)ᵀ.trace :=
        (Matrix.trace_transpose (X : Matrix ι ι R)).symm
      _ = (F⁻¹ * (X : Matrix ι ι R)ᵀ * F).trace :=
        (Matrix.trace_conj' hFunit (X : Matrix ι ι R)ᵀ).symm
      _ = (-(X : Matrix ι ι R)).trace := congrArg Matrix.trace hconj
      _ = -(X : Matrix ι ι R).trace := by simp
  have htwo_trace : (2 : R) * (X : Matrix ι ι R).trace = 0 := by
    calc
      (2 : R) * (X : Matrix ι ι R).trace =
          (X : Matrix ι ι R).trace + (X : Matrix ι ι R).trace := by ring
      _ = -(X : Matrix ι ι R).trace + (X : Matrix ι ι R).trace :=
        congrArg (fun z ↦ z + (X : Matrix ι ι R).trace) htrace
      _ = 0 := neg_add_cancel _
  exact (mul_eq_zero.mp htwo_trace).resolve_left (Ring.two_ne_zero hchar)

/-- A matrix preserving a nonsingular form has determinant squared equal to
one. No symmetry hypothesis is needed. -/
theorem det_sq_eq_one_of_formPreservingConstraint_eq_zero [Field R]
    (F g : Matrix ι ι R) (hF : F.det ≠ 0)
    (hg : formPreservingConstraint F g = 0) : g.det ^ 2 = 1 := by
  have hdet := congrArg Matrix.det
    ((formPreservingConstraint_eq_zero_iff F g).mp hg)
  simp only [Matrix.det_mul, Matrix.det_transpose] at hdet
  apply mul_right_cancel₀ hF
  calc
    g.det ^ 2 * F.det = g.det * F.det * g.det := by ring
    _ = F.det := hdet
    _ = 1 * F.det := (one_mul F.det).symm

/-- The matrix-valued carrier of the determinant-one form-preserving group. -/
def specialOrthogonalMatrixSet [CommRing R] (F : Matrix ι ι R) :
    Set (Matrix ι ι R) :=
  {g | formPreservingConstraint F g = 0 ∧ g.det = 1}

@[simp]
theorem mem_specialOrthogonalMatrixSet [CommRing R]
    (F g : Matrix ι ι R) :
    g ∈ specialOrthogonalMatrixSet F ↔
      formPreservingConstraint F g = 0 ∧ g.det = 1 :=
  Iff.rfl

/-- The matrix identity as a point of the special-orthogonal carrier. -/
def specialOrthogonalMatrixIdentity [CommRing R] (F : Matrix ι ι R) :
    specialOrthogonalMatrixSet F :=
  ⟨1, formPreservingConstraint_one F, det_one⟩

end Matrix
