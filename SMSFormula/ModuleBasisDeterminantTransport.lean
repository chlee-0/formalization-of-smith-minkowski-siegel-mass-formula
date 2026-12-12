import Mathlib.LinearAlgebra.Determinant
import Mathlib.Data.Real.Basic

/-!
# Determinants of transported bases

These identities compare two bases after the same reindexing or the same
linear equivalence, and give the inverse and the absolute value of a basis
determinant. The real special-orthogonal and skew-adjoint determinant owners
share them.
-/

namespace Module.Basis

variable {K ι ι' M M' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

/-- Reindexing both bases by the same equivalence keeps their determinant. -/
theorem det_reindex_reindex [CommRing K] [AddCommGroup M] [Module K M]
    (b b' : Basis ι K M) (e : ι ≃ ι') :
    (b.reindex e).det (b'.reindex e) = b.det b' := by
  rw [det_reindex]
  congr 1
  ext i
  simp

/-- Mapping both bases by the same linear equivalence keeps their
determinant. -/
theorem det_map_map [CommRing K] [AddCommGroup M] [Module K M]
    [AddCommGroup M'] [Module K M'] (b b' : Basis ι K M) (e : M ≃ₗ[K] M') :
    (b.map e).det (b'.map e) = b.det b' := by
  rw [det_map]
  congr 1
  ext i
  simp

/-- Exchanging two bases inverts their determinant. -/
theorem det_eq_inv_det [Field K] [AddCommGroup M] [Module K M]
    (b b' : Basis ι K M) :
    b'.det b = (b.det b')⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [det_mul_det, det_self])

/-- Two reindexings of one real basis differ by a permutation, so their
determinant has absolute value one. -/
theorem abs_det_reindex_reindex [AddCommGroup M] [Module ℝ M]
    (b : Basis ι ℝ M) (e e' : ι ≃ ι') :
    |(b.reindex e).det (b.reindex e')| = 1 := by
  have h : ⇑(b.reindex e') ∘ ⇑e = ⇑b ∘ ⇑(e.trans e'.symm) := by
    ext
    simp
  rw [det_reindex, h, AlternatingMap.map_perm, det_self]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (e.trans e'.symm)) with hs | hs <;> simp [hs]

end Module.Basis
