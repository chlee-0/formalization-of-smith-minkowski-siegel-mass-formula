import SMSFormula.PadicCayleyDomainOpenness

/-!
# Continuity of the p-adic Cayley maps

The nonsingular matrix inverse is continuous on the matrix-unit locus by its
determinant-inverse times adjugate formula. This proves continuity of the
ambient Cayley formulas on their explicit domains and, by restriction,
continuity of the two packaged maps underlying the algebraic Cayley
equivalence.

No homeomorphism, measure transport, chart gluing, or stabilizer-volume
calculation is introduced.
-/

noncomputable section

open scoped Matrix

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Nonsingular matrix inverse is continuous on the p-adic matrix-unit
locus, in the existing matrix product topology. -/
theorem continuousOn_padicNonsingInv
    (p : ℕ) [Fact (Nat.Prime p)] :
    ContinuousOn
      (fun A : Matrix ι ι ℚ_[p] ↦ A⁻¹)
      {A | IsUnit A} := by
  intro A hA
  have hdet : A.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  exact (continuousAt_matrix_inv A (by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hdet)).continuousWithinAt

/-- The ambient p-adic Cayley forward formula is continuous on its explicit
source. -/
theorem continuousOn_padicCayleyForwardMatrix
    (p : ℕ) [Fact (Nat.Prime p)] :
    ContinuousOn
      (padicCayleyForwardMatrix (ι := ι) p)
      (padicCayleySource p) := by
  exact (continuous_const.add continuous_id).continuousOn.mul
    ((continuousOn_padicNonsingInv p).comp (continuous_const.sub continuous_id).continuousOn
      (fun _ hX ↦ hX))

/-- The ambient p-adic Cayley inverse formula is continuous on its explicit
inverse domain. -/
theorem continuousOn_padicCayleyInverseMatrix
    (p : ℕ) [Fact (Nat.Prime p)] :
    ContinuousOn
      (padicCayleyInverseMatrix (ι := ι) p)
      (padicCayleyInverseDomain p) := by
  exact ((continuousOn_padicNonsingInv p).comp (continuous_id.add continuous_const).continuousOn
      (fun _ hg ↦ hg)).mul
    (continuous_id.sub continuous_const).continuousOn

/-- The packaged p-adic Cayley forward map is continuous between its explicit
source and special-orthogonal inverse domain. -/
theorem continuous_skewAdjointPadicCayleySpecialOrthogonalTarget
    (F : Matrix ι ι ℚ) (p : ℕ) [Fact (Nat.Prime p)]
    (hF : F.det ≠ 0) :
    Continuous
      (skewAdjointPadicCayleySpecialOrthogonalTarget F p hF) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact (continuousOn_padicCayleyForwardMatrix p).comp_continuous
    (continuous_subtype_val.comp continuous_subtype_val)
    (fun X : skewAdjointPadicCayleySource F p ↦ X.2)

/-- The packaged p-adic Cayley inverse map is continuous from the explicit
special-orthogonal inverse domain to the transported skew-adjoint source. -/
theorem continuous_padicCayleySpecialOrthogonalInverseSource
    (F : Matrix ι ι ℚ) (p : ℕ) [Fact (Nat.Prime p)] :
    Continuous
      (padicCayleySpecialOrthogonalInverseSource F p) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact (continuousOn_padicCayleyInverseMatrix p).comp_continuous
    (continuous_subtype_val.comp continuous_subtype_val)
    (fun g : padicCayleySpecialOrthogonalInverseDomain F p ↦ g.2)

end Matrix
