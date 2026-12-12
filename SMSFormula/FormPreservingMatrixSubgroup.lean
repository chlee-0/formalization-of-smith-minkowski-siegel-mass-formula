import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! # Invertible matrices preserving a bilinear form -/

open scoped Matrix

namespace PositiveDefiniteIntegralLattice

variable {n : ℕ}

/-- The subgroup of invertible matrices preserving a fixed bilinear-form
matrix. -/
def formPreservingMatrixSubgroup {R : Type*} [CommRing R]
    (F : Matrix (Fin n) (Fin n) R) :
    Subgroup (Matrix (Fin n) (Fin n) R)ˣ where
  carrier := {g | g.1ᵀ * F * g.1 = F}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    simp only [Set.mem_setOf_eq, Units.val_mul, Matrix.transpose_mul]
    calc
      (h.1ᵀ * g.1ᵀ) * F * (g.1 * h.1) =
          h.1ᵀ * (g.1ᵀ * F * g.1) * h.1 := by
            simp only [Matrix.mul_assoc]
      _ = F := by rw [hg, hh]
  inv_mem' := by
    intro g hg
    simp only [Set.mem_setOf_eq]
    calc
      (g⁻¹).1ᵀ * F * (g⁻¹).1 =
          (g⁻¹).1ᵀ * (g.1ᵀ * F * g.1) * (g⁻¹).1 := by
            rw [hg]
      _ = F := by
        have hval : g.1 * (g⁻¹).1 = 1 := by
          change (g * g⁻¹).1 = 1
          simp
        calc
          (g⁻¹).1ᵀ * (g.1ᵀ * F * g.1) * (g⁻¹).1 =
              (g.1 * (g⁻¹).1)ᵀ * F * (g.1 * (g⁻¹).1) := by
                simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = F := by rw [hval]; simp

@[simp]
theorem mem_formPreservingMatrixSubgroup_iff {R : Type*} [CommRing R]
    (F : Matrix (Fin n) (Fin n) R)
    (g : (Matrix (Fin n) (Fin n) R)ˣ) :
    g ∈ formPreservingMatrixSubgroup F ↔ g.1ᵀ * F * g.1 = F :=
  Iff.rfl

end PositiveDefiniteIntegralLattice
