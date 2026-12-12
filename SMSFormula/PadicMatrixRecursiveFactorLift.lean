import SMSFormula.PadicMatrixLowerBlockUnit

/-!
# Recursive p-adic matrix factor lifts

A general-linear factor on the lower-right block lifts integrally to the
block-diagonal factor with identity on the distinguished first coordinate.
Scalar extension preserves this block form, and multiplication on either side
leaves the distinguished pivot block unchanged.

No dimension induction or full matrix decomposition is constructed here.
-/

noncomputable section

open Matrix

namespace Matrix.GeneralLinearGroup

variable {n : Type*} [DecidableEq n] [Fintype n]
  {R S : Type*} [CommRing R] [CommRing S]

/-- Embed a general-linear matrix as the lower-right block, fixing one
distinguished coordinate. -/
def inrBlock (U : GL n R) : GL (Unit ⊕ n) R where
  val := Matrix.fromBlocks 1 0 0 (U : Matrix n n R)
  inv := Matrix.fromBlocks 1 0 0 (↑(U⁻¹) : Matrix n n R)
  val_inv := by
    rw [Matrix.fromBlocks_multiply]
    simp
  inv_val := by
    rw [Matrix.fromBlocks_multiply]
    simp

@[simp]
theorem coe_inrBlock (U : GL n R) :
    (inrBlock U : Matrix (Unit ⊕ n) (Unit ⊕ n) R) =
      Matrix.fromBlocks 1 0 0 (U : Matrix n n R) :=
  rfl

/-- Ring-homomorphism transport commutes with the lower-right block lift. -/
@[simp]
theorem map_inrBlock (f : R →+* S) (U : GL n R) :
    map f (inrBlock U) = inrBlock (map f U) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · cases i
    cases j
    simp [inrBlock, Matrix.fromBlocks]
  · cases i
    simp [inrBlock, Matrix.fromBlocks]
  · cases j
    simp [inrBlock, Matrix.fromBlocks]
  · simp [map_apply, inrBlock, Matrix.fromBlocks]

/-- Left multiplication by a lower-block lift preserves the upper-left
pivot block. -/
theorem coe_inrBlock_mul_fromBlocks
    (U : GL n R) (P : Matrix Unit Unit R) (D : Matrix n n R) :
    (inrBlock U : Matrix (Unit ⊕ n) (Unit ⊕ n) R) *
        Matrix.fromBlocks P 0 0 D =
      Matrix.fromBlocks P 0 0 ((U : Matrix n n R) * D) := by
  rw [coe_inrBlock, Matrix.fromBlocks_multiply]
  simp

/-- Right multiplication by a lower-block lift preserves the upper-left
pivot block. -/
theorem fromBlocks_mul_coe_inrBlock
    (U : GL n R) (P : Matrix Unit Unit R) (D : Matrix n n R) :
    Matrix.fromBlocks P 0 0 D *
        (inrBlock U : Matrix (Unit ⊕ n) (Unit ⊕ n) R) =
      Matrix.fromBlocks P 0 0 (D * (U : Matrix n n R)) := by
  rw [coe_inrBlock, Matrix.fromBlocks_multiply]
  simp

end Matrix.GeneralLinearGroup

namespace Matrix.PadicPivot

variable {d p : ℕ} [Fact p.Prime]
  {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ_[p]}

end Matrix.PadicPivot
