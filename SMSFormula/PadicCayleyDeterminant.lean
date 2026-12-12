import SMSFormula.PadicCayleyFormPreservation

/-!
# Determinant of the p-adic Cayley map

For a nonsingular rational form, transported skew-adjointness identifies the
determinants of the two Cayley numerators. On the explicit Cayley source, the
forward matrix therefore has determinant one.

This file does not package an `SO`-valued map, add topology, transport a
measure, or compute a stabilizer volume.
-/

noncomputable section

open scoped Matrix

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem padic_det_map_algebraMap_ne_zero
    (F : Matrix ι ι ℚ) (p : ℕ) [Fact (Nat.Prime p)]
    (hF : F.det ≠ 0) :
    (F.map (algebraMap ℚ ℚ_[p])).det ≠ 0 := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact (map_ne_zero _).2 hF

/-- For a nonsingular rational form, the plus and minus Cayley numerators
have equal determinants. -/
theorem skewAdjointPadicCayley_det_one_add_eq_det_one_sub
    (F : Matrix ι ι ℚ) (p : ℕ) [Fact (Nat.Prime p)]
    (hF : F.det ≠ 0)
    (X : (skewAdjointMatricesLieSubalgebra
      (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule) :
    (1 + (X : Matrix ι ι ℚ_[p])).det =
      (1 - (X : Matrix ι ι ℚ_[p])).det :=
  skewAdjointCayleyRing_det_one_add_eq_det_one_sub (F.map (algebraMap ℚ ℚ_[p]))
    (isUnit_iff_ne_zero.mpr (padic_det_map_algebraMap_ne_zero F p hF)) X

/-- On the explicit source, the transported skew-adjoint p-adic Cayley
forward matrix has determinant one. -/
theorem skewAdjointPadicCayleyForwardMatrix_det_one
    (F : Matrix ι ι ℚ) (p : ℕ) [Fact (Nat.Prime p)]
    (hF : F.det ≠ 0)
    (X : (skewAdjointMatricesLieSubalgebra
      (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule)
    (hX : (X : Matrix ι ι ℚ_[p]) ∈ padicCayleySource p) :
    (skewAdjointPadicCayleyForwardMatrix F p X).det = 1 :=
  skewAdjointCayleyRingForwardMatrix_det_one (F.map (algebraMap ℚ ℚ_[p]))
    (isUnit_iff_ne_zero.mpr (padic_det_map_algebraMap_ne_zero F p hF)) X hX

end Matrix
