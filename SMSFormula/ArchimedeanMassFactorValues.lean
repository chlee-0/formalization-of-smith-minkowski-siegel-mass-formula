import SMSFormula.ArchimedeanMassFactor
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# Special values of the archimedean mass factor

`archimedeanMassFactor 3 = π⁻²` and `archimedeanMassFactor 4 = π⁻⁴`, from `Γ(1/2) = √π`,
`Γ(1) = Γ(2) = 1` and `Γ(3/2) = √π / 2`.  The rank-three and rank-four examples and the real
masses of the diagonal Spin block share these two declarations.
-/

noncomputable section

namespace PositiveDefiniteIntegralLattice

theorem archimedeanMassFactor_three : archimedeanMassFactor 3 = (Real.pi ^ 2)⁻¹ := by
  have hg : Real.Gamma (3 / 2) = (1 / 2) * Real.sqrt Real.pi := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (s := (1 / 2 : ℝ)) (by norm_num), Real.Gamma_one_half_eq]
  unfold archimedeanMassFactor
  norm_num [Finset.prod_range_succ, Real.Gamma_one, Real.Gamma_one_half_eq, hg,
    Real.rpow_neg, Real.rpow_natCast]
  field_simp [Real.pi_ne_zero]
  nlinarith [Real.sq_sqrt Real.pi_pos.le]

theorem archimedeanMassFactor_four : archimedeanMassFactor 4 = (Real.pi ^ 4)⁻¹ := by
  have hg : Real.Gamma (3 / 2) = (1 / 2) * Real.sqrt Real.pi := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (s := (1 / 2 : ℝ)) (by norm_num), Real.Gamma_one_half_eq]
  unfold archimedeanMassFactor
  norm_num [Finset.prod_range_succ, Real.Gamma_one, Real.Gamma_two,
    Real.Gamma_one_half_eq, hg, Real.rpow_neg, Real.rpow_natCast]
  field_simp [Real.pi_ne_zero]
  nlinarith [Real.sq_sqrt Real.pi_pos.le]

#assert_standard_axioms archimedeanMassFactor_three
#assert_standard_axioms archimedeanMassFactor_four

end PositiveDefiniteIntegralLattice
