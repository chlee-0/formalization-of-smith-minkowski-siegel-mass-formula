import SMSFormula.Lattice
import SMSFormula.ArchimedeanMassFactor
import Mathlib.Data.ENNReal.Real

/-!
# The product side of the mass formula

`massFormulaProductSide L P` is the archimedean factor `archimedeanMassFactor n` times a limit
`P` of the inverse local density products, in Schulze--Pillot's normalization.  The definition
needs only the lattice structure and the archimedean factor, so consumers of the interface do
not have to import the local-factor proofs of `SMSFormula.Product`, which re-exports this module.
-/

noncomputable section

namespace PositiveDefiniteIntegralLattice

variable {n : ℕ}

/-- The product side of the ordinary mass formula in Schulze--Pillot's
normalization: the archimedean factor times a limit `P` of the inverse local
density products. -/
def massFormulaProductSide
    (_L : PositiveDefiniteIntegralLattice n) (P : ℝ) : ℝ :=
  archimedeanMassFactor n * P

lemma massFormulaProductSide_pos
    (L : PositiveDefiniteIntegralLattice n) {P : ℝ} (hP : 0 < P) :
    0 < massFormulaProductSide L P := by
  exact mul_pos (archimedeanMassFactor_pos n) hP

#assert_standard_axioms massFormulaProductSide_pos

open scoped ENNReal in
/-- The real Schulze--Pillot product side maps to the literal product of its
positive archimedean factor and cutoff limit. -/
theorem ENNReal_ofReal_massFormulaProductSide
    (L : PositiveDefiniteIntegralLattice n) (P : ℝ) :
    ENNReal.ofReal (massFormulaProductSide L P) =
      ENNReal.ofReal (archimedeanMassFactor n) *
        ENNReal.ofReal P := by
  unfold massFormulaProductSide
  rw [ENNReal.ofReal_mul (archimedeanMassFactor_pos n).le]

end PositiveDefiniteIntegralLattice

end
