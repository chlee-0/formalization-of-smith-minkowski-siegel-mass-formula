import SMSFormula.PadicCayleySpecialOrthogonal

/-!
# Skew-adjointness of the inverse p-adic Cayley formula

For a special-orthogonal matrix in the explicit inverse domain, the ambient
Cayley inverse matrix is skew-adjoint for the scalar-extended rational form.
This file packages that matrix in the transported skew-adjoint model.

No forward/inverse equivalence, topology, local equivalence, measure
transport, chart gluing, or stabilizer-volume calculation is introduced.
-/

noncomputable section

open scoped Matrix

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The explicit inverse domain restricted to the special-orthogonal matrix
carrier. -/
def padicCayleySpecialOrthogonalInverseDomain
    (F : Matrix ι ι ℚ) (p : ℕ) [Fact (Nat.Prime p)] :
    Set (specialOrthogonalMatrixSet (F.map (algebraMap ℚ ℚ_[p]))) :=
  {g | (g : Matrix ι ι ℚ_[p]) ∈ padicCayleyInverseDomain p}

/-- The special-orthogonal matrix identity lies in the explicit p-adic
Cayley inverse domain. -/
@[simp]
theorem specialOrthogonalMatrixIdentity_mem_padicCayleyInverseDomain
    (F : Matrix ι ι ℚ) (p : ℕ) [Fact (Nat.Prime p)] :
    specialOrthogonalMatrixIdentity (F.map (algebraMap ℚ ℚ_[p])) ∈
      padicCayleySpecialOrthogonalInverseDomain F p := by
  change IsUnit ((1 : Matrix ι ι ℚ_[p]) + 1)
  rw [← two_smul ℚ_[p] (1 : Matrix ι ι ℚ_[p]),
    smul_eq_diagonal_mul, Matrix.mul_one]
  exact (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℚ_[p]) ≠ 0)).map
    (Matrix.scalar ι)

/-- The inverse Cayley matrix of a special-orthogonal inverse-domain point
lies in the kernel of the skew-adjoint operator. -/
theorem skewAdjointOperator_padicCayleyInverseMatrix_eq_zero
    (F : Matrix ι ι ℚ) (p : ℕ) [Fact (Nat.Prime p)]
    (g : specialOrthogonalMatrixSet (F.map (algebraMap ℚ ℚ_[p])))
    (hg : (g : Matrix ι ι ℚ_[p]) ∈ padicCayleyInverseDomain p) :
    skewAdjointOperator (F.map (algebraMap ℚ ℚ_[p]))
        (padicCayleyInverseMatrix p g) = 0 :=
  skewAdjointOperator_cayleyRingInverseMatrix_eq_zero (F.map (algebraMap ℚ ℚ_[p])) g hg

/-- The inverse Cayley formula, packaged in the transported skew-adjoint
model on the explicit special-orthogonal inverse domain. -/
def padicCayleySpecialOrthogonalInverseSkewAdjoint
    (F : Matrix ι ι ℚ) (p : ℕ) [Fact (Nat.Prime p)] :
    padicCayleySpecialOrthogonalInverseDomain F p →
      (skewAdjointMatricesLieSubalgebra
        (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule :=
  fun g ↦
    ⟨padicCayleyInverseMatrix p g.1,
      (mem_ker_skewAdjointOperator_iff _ _).mp
        (skewAdjointOperator_padicCayleyInverseMatrix_eq_zero
          F p g.1 g.2)⟩

@[simp]
theorem coe_padicCayleySpecialOrthogonalInverseSkewAdjoint
    (F : Matrix ι ι ℚ) (p : ℕ) [Fact (Nat.Prime p)]
    (g : padicCayleySpecialOrthogonalInverseDomain F p) :
    (padicCayleySpecialOrthogonalInverseSkewAdjoint F p g :
        Matrix ι ι ℚ_[p]) =
      (((g.1 : specialOrthogonalMatrixSet
          (F.map (algebraMap ℚ ℚ_[p]))) : Matrix ι ι ℚ_[p]) + 1)⁻¹ *
        (((g.1 : specialOrthogonalMatrixSet
          (F.map (algebraMap ℚ ℚ_[p]))) : Matrix ι ι ℚ_[p]) - 1) :=
  rfl

end Matrix
