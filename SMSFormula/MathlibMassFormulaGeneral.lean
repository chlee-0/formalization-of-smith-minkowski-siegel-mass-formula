import SMSFormula.MathlibQuadraticForm
import SMSFormula.IntegralQuadraticFormPositiveRank
import SMSFormula.IntegralQuadraticFormFinal
import SMSFormula.IntegralQuadraticFormExplicitFinal
import SMSFormula.IntegralQuadraticFormGenusScaling
import SMSFormula.MassProductConvergence
import SMSFormula.StandardAxiomsGuard

/-!
# The general mass theorems for Mathlib quadratic forms

The main theorems restated for `Q : QuadraticForm ℤ (Fin n → ℤ)` with `Q.PosDef`, through the
identifications of `SMSFormula.MathlibQuadraticForm`:

* the positive-rank mass formula, unconditionally: One positive increasing-prime limit P
  satisfies `mass = positiveRankMassCorrection n * (archimedeanMassFactor n * P)`;
  the correction is one half in rank one and one in every rank at least two;
* the classical uncorrected theorem for rank at least two, the old rank-at-least-three
  signatures, and the explicit odd/even formulas at their existing verified ranks;
* the agreement of the two conventions: for an integral lattice `L`, the mass of `Q_L` as an
  integral quadratic form is `L.ordinaryGenusMass`.

The genus, the mass, the local densities and the archimedean factor are the formalization's own
definitions; this file changes only how the input form is given. The mass of Q is its direct genus class sum. Equality with the mass of the
lattice of its polar form is a proved comparison, used within the proof.

This is the general entry: it does not import the unimodular applications.
`SMSFormula.MathlibMassFormula` adds the unimodular genus classification and the total Type I
and Type II masses on top of it.
-/

noncomputable section

namespace PositiveDefiniteIntegralQuadraticForm

variable {n : ℕ}

/-- The direct ordinary full-O genus class sum of a positive-definite Mathlib
quadratic form Q on the based module `ℤ^n`. -/
def massOfQuadraticForm (Q : QuadraticForm ℤ (Fin n → ℤ)) (hQ : Q.PosDef) : ℚ :=
  (ofQuadraticForm Q hQ).ordinaryGenusMass

/-- Comparison with the transported ordinary genus mass.  `massOfQuadraticForm`
is defined independently as the direct Q-class sum; this theorem proves that
the two agree. -/
theorem massOfQuadraticForm_eq_transportedOrdinaryGenusMass
    (Q : QuadraticForm ℤ (Fin n → ℤ)) (hQ : Q.PosDef) :
    massOfQuadraticForm Q hQ = (ofQuadraticForm Q hQ).transportedOrdinaryGenusMass :=
  (ofQuadraticForm Q hQ).ordinaryGenusMass_eq_transportedOrdinaryGenusMass

/-- **Positive-rank mass formula** for Mathlib Q. The mass is the direct
Q-class sum; the same P is used by the direct local-product bridge. -/
theorem exists_massOfQuadraticForm_eq_positiveRank (hn : 1 ≤ n)
    (Q : QuadraticForm ℤ (Fin n → ℤ)) (hQ : Q.PosDef) :
    ∃ P : ℝ, 0 < P ∧ (ofQuadraticForm Q hQ).massLocalInverseProductTendsTo P ∧
      ((massOfQuadraticForm Q hQ : ℚ) : ℝ) =
        PositiveDefiniteIntegralLattice.positiveRankMassCorrection n *
          (PositiveDefiniteIntegralLattice.archimedeanMassFactor n * P) :=
  (ofQuadraticForm Q hQ).exists_massFormula_positiveRank hn

/-- Classical uncorrected Mathlib-form mass in every rank at least two. -/
theorem exists_massOfQuadraticForm_eq_of_two_le (hn : 2 ≤ n)
    (Q : QuadraticForm ℤ (Fin n → ℤ)) (hQ : Q.PosDef) :
    ∃ P : ℝ, 0 < P ∧ (ofQuadraticForm Q hQ).massLocalInverseProductTendsTo P ∧
      ((massOfQuadraticForm Q hQ : ℚ) : ℝ) = PositiveDefiniteIntegralLattice.archimedeanMassFactor n * P :=
  (ofQuadraticForm Q hQ).exists_massFormula_of_two_le hn

/-- The corrected Mathlib-form formula for any supplied actual ordered limit. -/
theorem massOfQuadraticForm_eq_positiveRank (hn : 1 ≤ n)
    (Q : QuadraticForm ℤ (Fin n → ℤ)) (hQ : Q.PosDef) {P : ℝ}
    (hconv : (ofQuadraticForm Q hQ).massLocalInverseProductTendsTo P) :
    ((massOfQuadraticForm Q hQ : ℚ) : ℝ) =
      PositiveDefiniteIntegralLattice.positiveRankMassCorrection n *
        (PositiveDefiniteIntegralLattice.archimedeanMassFactor n * P) :=
  (ofQuadraticForm Q hQ).ordinaryGenusMass_eq_positiveRankMassFormula hn hconv

/-- The classical Mathlib-form formula for any actual limit in rank at least two. -/
theorem massOfQuadraticForm_eq_of_two_le (hn : 2 ≤ n)
    (Q : QuadraticForm ℤ (Fin n → ℤ)) (hQ : Q.PosDef) {P : ℝ}
    (hconv : (ofQuadraticForm Q hQ).massLocalInverseProductTendsTo P) :
    ((massOfQuadraticForm Q hQ : ℚ) : ℝ) = PositiveDefiniteIntegralLattice.archimedeanMassFactor n * P :=
  (ofQuadraticForm Q hQ).ordinaryGenusMass_eq_massFormula_of_two_le hn hconv

/-- Every positive unary Mathlib form has direct ordinary mass one half. -/
theorem massOfQuadraticForm_eq_one_half_rank_one
    (Q : QuadraticForm ℤ (Fin 1 → ℤ)) (hQ : Q.PosDef) :
    massOfQuadraticForm Q hQ = (1 / 2 : ℚ) := by
  rw [massOfQuadraticForm, ordinaryGenusMass_eq_latticeOfPolarForm]
  exact PositiveDefiniteIntegralLattice.ordinaryGenusMass_eq_one_half_rank_one _

/-- **Mass formula** for a positive-definite integral quadratic form of rank `n ≥ 3`: the inverse
local products converge to some `P > 0`, and the mass is `archimedeanMassFactor n * P`. -/
theorem exists_massOfQuadraticForm_eq (hn : 3 ≤ n) (Q : QuadraticForm ℤ (Fin n → ℤ))
    (hQ : Q.PosDef) :
    ∃ P : ℝ, 0 < P ∧ (ofQuadraticForm Q hQ).massLocalInverseProductTendsTo P ∧
      ((massOfQuadraticForm Q hQ : ℚ) : ℝ) = PositiveDefiniteIntegralLattice.archimedeanMassFactor n * P := by
  set H := ofQuadraticForm Q hQ
  obtain ⟨P, hP, hconv⟩ :=
    PositiveDefiniteIntegralLattice.exists_pos_massLocalInverseProductTendsTo H.latticeOfPolarForm hn
  have hconv' : H.massLocalInverseProductTendsTo P :=
    (H.massLocalInverseProductTendsTo_iff_latticeOfPolarForm P).mpr hconv
  refine ⟨P, hP, hconv', ?_⟩
  change ((H.ordinaryGenusMass : ℚ) : ℝ) = _
  rw [H.ordinaryGenusMass_eq_transportedOrdinaryGenusMass]
  exact H.transportedOrdinaryGenusMass_eq_massFormulaProductSide hn hP hconv'

/-- The mass formula in odd rank `n = 2s - 1`, with the explicit Euler-product limit. -/
theorem massOfQuadraticForm_eq_oddRankProductLimit (hn3 : 3 ≤ n)
    (Q : QuadraticForm ℤ (Fin n → ℤ)) (hQ : Q.PosDef) {N s : ℕ}
    (hB : (ofQuadraticForm Q hQ).massBadPrimeSet ⊆ PositiveDefiniteIntegralLattice.rationalPrimesUpTo N)
    (hs : 0 < s) (hn : n = 2 * s - 1) :
    ((massOfQuadraticForm Q hQ : ℚ) : ℝ) =
      PositiveDefiniteIntegralLattice.archimedeanMassFactor n *
        (ofQuadraticForm Q hQ).oddRankOrdinaryMassProductLimit N s :=
  by
    rw [massOfQuadraticForm_eq_transportedOrdinaryGenusMass]
    exact (ofQuadraticForm Q hQ).transportedOrdinaryGenusMass_eq_massFormulaProductSide_oddRankProductLimit
      hn3 hB hs hn

/-- The mass formula in even rank `n = 2s`, with the explicit Euler-product limit. -/
theorem massOfQuadraticForm_eq_evenRankProductLimit (hn3 : 3 ≤ n)
    (Q : QuadraticForm ℤ (Fin n → ℤ)) (hQ : Q.PosDef) {N s : ℕ}
    (hB : (ofQuadraticForm Q hQ).massBadPrimeSet ⊆ PositiveDefiniteIntegralLattice.rationalPrimesUpTo N)
    (hn : n = 2 * s) :
    ((massOfQuadraticForm Q hQ : ℚ) : ℝ) =
      PositiveDefiniteIntegralLattice.archimedeanMassFactor n *
        (ofQuadraticForm Q hQ).evenRankOrdinaryMassProductLimit N s :=
  by
    rw [massOfQuadraticForm_eq_transportedOrdinaryGenusMass]
    exact (ofQuadraticForm Q hQ).transportedOrdinaryGenusMass_eq_massFormulaProductSide_evenRankProductLimit
      hn3 hB hn

/-- The integral quadratic form of an integral lattice `L` is `L.toIntegralQuadraticForm`. -/
theorem ofQuadraticForm_integralLattice (L : PositiveDefiniteIntegralLattice n) :
    ofQuadraticForm L.quadraticForm L.quadraticForm_posDef = L.toIntegralQuadraticForm := by
  rw [← ofQuadraticForm_quadraticForm L.toIntegralQuadraticForm]
  congr 1
  exact (PositiveDefiniteIntegralLattice.quadraticForm_toIntegralQuadraticForm L).symm

/-- The two conventions agree: the mass of `Q_L` as an integral quadratic form is the ordinary genus
mass of the integral lattice `L`. -/
theorem massOfQuadraticForm_integralLattice (L : PositiveDefiniteIntegralLattice n) :
    massOfQuadraticForm L.quadraticForm L.quadraticForm_posDef = L.ordinaryGenusMass := by
  rw [massOfQuadraticForm, ofQuadraticForm_integralLattice,
    ordinaryGenusMass_eq_transportedOrdinaryGenusMass,
    L.toIntegralQuadraticForm_transportedOrdinaryGenusMass]

end PositiveDefiniteIntegralQuadraticForm

#assert_standard_axioms PositiveDefiniteIntegralQuadraticForm.exists_massOfQuadraticForm_eq
#assert_standard_axioms PositiveDefiniteIntegralQuadraticForm.massOfQuadraticForm_eq_oddRankProductLimit
#assert_standard_axioms PositiveDefiniteIntegralQuadraticForm.massOfQuadraticForm_eq_evenRankProductLimit
#assert_standard_axioms PositiveDefiniteIntegralQuadraticForm.massOfQuadraticForm_integralLattice
#assert_standard_axioms PositiveDefiniteIntegralQuadraticForm.exists_massOfQuadraticForm_eq_positiveRank
#assert_standard_axioms PositiveDefiniteIntegralQuadraticForm.exists_massOfQuadraticForm_eq_of_two_le
#assert_standard_axioms PositiveDefiniteIntegralQuadraticForm.massOfQuadraticForm_eq_positiveRank
#assert_standard_axioms PositiveDefiniteIntegralQuadraticForm.massOfQuadraticForm_eq_of_two_le
#assert_standard_axioms PositiveDefiniteIntegralQuadraticForm.massOfQuadraticForm_eq_one_half_rank_one
