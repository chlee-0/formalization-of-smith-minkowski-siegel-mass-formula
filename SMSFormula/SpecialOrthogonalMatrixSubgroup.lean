import SMSFormula.FormPreservingMatrixSubgroup
import SMSFormula.SpecialOrthogonalMatrixConstraints
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.Algebra.Group.Matrix

/-! # Matrix and units-valued carriers for special orthogonal groups -/

noncomputable section

open scoped Matrix

namespace PositiveDefiniteIntegralLattice

variable {n : ℕ}

/-- The determinant-one subgroup of a form-preserving matrix group. -/
def specialFormPreservingMatrixSubgroup {R : Type*} [CommRing R]
    (F : Matrix (Fin n) (Fin n) R) :
    Subgroup (formPreservingMatrixSubgroup F) :=
  ((Matrix.GeneralLinearGroup.det (n := Fin n)).comp
    (formPreservingMatrixSubgroup F).subtype).ker

@[simp]
theorem mem_specialFormPreservingMatrixSubgroup_iff
    {R : Type*} [CommRing R] (F : Matrix (Fin n) (Fin n) R)
    (g : formPreservingMatrixSubgroup F) :
    g ∈ specialFormPreservingMatrixSubgroup F ↔ g.1.1.det = 1 := by
  change Matrix.GeneralLinearGroup.det g.1 = 1 ↔ g.1.1.det = 1
  constructor
  · intro h
    exact congrArg Units.val h
  · intro h
    exact Units.ext h

/-- A determinant-one form-preserving matrix as an element of the existing
units-valued special subgroup. -/
def specialOrthogonalMatrixSetToSpecialSubgroup
    {R : Type*} [CommRing R] (F : Matrix (Fin n) (Fin n) R)
    (g : Matrix.specialOrthogonalMatrixSet F) :
    specialFormPreservingMatrixSubgroup F := by
  let A : Matrix.GeneralLinearGroup (Fin n) R :=
    Matrix.SpecialLinearGroup.toGL ⟨g, g.property.2⟩
  let hA : A ∈ formPreservingMatrixSubgroup F := by
    rw [mem_formPreservingMatrixSubgroup_iff]
    exact (Matrix.formPreservingConstraint_eq_zero_iff F g).mp g.property.1
  let og : formPreservingMatrixSubgroup F := ⟨A, hA⟩
  exact ⟨og, (mem_specialFormPreservingMatrixSubgroup_iff F og).mpr g.property.2⟩

/-- The matrix-valued special-orthogonal carrier and the existing
units-valued special subgroup have the same elements. -/
def specialOrthogonalMatrixSetEquivSpecialSubgroup
    {R : Type*} [CommRing R] (F : Matrix (Fin n) (Fin n) R) :
    Matrix.specialOrthogonalMatrixSet F ≃
      specialFormPreservingMatrixSubgroup F where
  toFun := specialOrthogonalMatrixSetToSpecialSubgroup F
  invFun g := ⟨g.1.1.1,
    (Matrix.formPreservingConstraint_eq_zero_iff F g.1.1.1).mpr g.1.2,
    (mem_specialFormPreservingMatrixSubgroup_iff F g.1).mp g.2⟩
  left_inv _ := rfl
  right_inv _ := by
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    rfl

@[simp]
theorem coe_specialOrthogonalMatrixSetEquivSpecialSubgroup_apply
    {R : Type*} [CommRing R] (F : Matrix (Fin n) (Fin n) R)
    (g : Matrix.specialOrthogonalMatrixSet F) :
    (specialOrthogonalMatrixSetEquivSpecialSubgroup F g).1.1.1 = g :=
  rfl

@[simp]
theorem coe_specialOrthogonalMatrixSetEquivSpecialSubgroup_symm_apply
    {R : Type*} [CommRing R] (F : Matrix (Fin n) (Fin n) R)
    (g : specialFormPreservingMatrixSubgroup F) :
    ((specialOrthogonalMatrixSetEquivSpecialSubgroup F).symm g :
      Matrix (Fin n) (Fin n) R) = g.1.1.1 :=
  rfl

variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K]

/-- The carrier-to-subgroup map is continuous for every topological
commutative ring. -/
theorem continuous_specialOrthogonalMatrixSetToSpecialSubgroup
    {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    (F : Matrix (Fin n) (Fin n) R) :
    Continuous (specialOrthogonalMatrixSetToSpecialSubgroup F) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact Matrix.SpecialLinearGroup.continuous_toGL.comp
    (Continuous.subtype_mk continuous_subtype_val (fun g => g.property.2))

/-- The matrix-valued carrier and units-valued special subgroup are
homeomorphic over every topological commutative ring. -/
def specialOrthogonalMatrixSetHomeomorphSpecialSubgroup
    {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    (F : Matrix (Fin n) (Fin n) R) :
    Matrix.specialOrthogonalMatrixSet F ≃ₜ
      specialFormPreservingMatrixSubgroup F where
  toEquiv := specialOrthogonalMatrixSetEquivSpecialSubgroup F
  continuous_toFun :=
    continuous_specialOrthogonalMatrixSetToSpecialSubgroup F
  continuous_invFun := by fun_prop

omit [CompleteSpace K] in
@[simp]
theorem specialOrthogonalMatrixSetToSpecialSubgroup_identity
    (F : Matrix (Fin n) (Fin n) K) :
    specialOrthogonalMatrixSetToSpecialSubgroup F
      (Matrix.specialOrthogonalMatrixIdentity F) = 1 := by
  apply Subtype.ext
  apply Subtype.ext
  apply Units.ext
  rfl

end PositiveDefiniteIntegralLattice

end
