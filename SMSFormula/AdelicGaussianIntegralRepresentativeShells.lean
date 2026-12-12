import SMSFormula.AdelicGaussianIntegralRepresentativeShellsBasics
import SMSFormula.AdelicGaussianShellRationalDilation

noncomputable section

open MeasureTheory PositiveDefiniteIntegralLattice RationalQuadraticSpaceMatrix
open scoped ENNReal

namespace PositiveDefiniteIntegralLattice

/-- The theta–Eisenstein comparison at integral representatives: `τ(Spin_V) = 1` from the shell
identities for nonnegative core tests at the shells containing an integral vector (where the
core theorem's integrality hypothesis `hxint` is automatic), for a width `a` with `C(a) ≠ 1`. -/
theorem spinTamagawaNumberENNReal_eq_one_of_integralRepresentativeShellIdentities
    {r : ℕ} (L : PositiveDefiniteIntegralLattice (r + 2)) [Nonempty (Fin (r + 2))] (hr : 1 ≤ r)
    (hrank : 5 ≤ r + 2) (inst : Fintype L.ConcreteProperRationalDoubleCosetSet)
    {P : ℝ} (hP : 0 < P) (hconv : massLocalInverseProductTendsTo L P)
    {a : ℝ} (ha : 0 < a)
    (hC : (L.polarRealDeterminantScale : ℝ)⁻¹ * (1 / a ^ (1 / 2 : ℝ)) ^ (r + 2) ≠ 1)
    (hshell : ∀ (w : ℝ), 0 < w → ∀ ψ : IntegralFiniteAdelePhase.realGaussianCore L w,
      (∀ y, 0 ≤ ψ.val y) →
      ∀ b : L.rationalQuadraticSpaceMatrix.RepresentedNonzeroRationalNorm,
      (∃ z : Fin (r + 2) → ℤ,
        L.rationalQuadraticSpaceMatrix.nativeRationalQuadraticForm (fun i ↦ (z i : ℚ)) = b.1) →
      L.probabilityNormalizedFullAdelicCliffordGeneralSpinRepresentedNormTheta hr inst hP hconv b
          (fun y ↦ ENNReal.ofReal (ψ.val y)) rationalIdeleClassUnitLogCutoff *
        (cliffordSpinCandidateRawOnoTamagawaDataOfLattice
          L (by omega) inst hP hconv).spinTamagawaNumberENNReal =
      ENNReal.ofReal (L.rationalQuadraticSpaceMatrix.realValueDensity ψ.val
        (algebraMap ℚ RationalAdele b.1))) :
    (cliffordSpinCandidateRawOnoTamagawaDataOfLattice
      L (by omega) inst hP hconv).spinTamagawaNumberENNReal = 1 := by
  have hD : (0 : ℝ) < (L.polarDeterminant.natAbs : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Int.natAbs_ne_zero.2 L.polarDeterminant_pos.ne')
  refine L.spinTamagawaNumberENNReal_eq_one_of_integerCoreShellIdentities hr hrank inst hP hconv ha hC
    (fun b _ ↦ L.shellIdentity_of_integralRepresentative hr inst hP hconv hshell ha
      (IntegralFiniteAdelePhase.polarGaussianLatticeCore L a)
      (IntegralFiniteAdelePhase.polarGaussianLatticeCore_nonneg L a) b)
    (fun b _ ↦ L.shellIdentity_of_integralRepresentative hr inst hP hconv hshell
      (by positivity) (IntegralFiniteAdelePhase.polarGaussianDualDilatedCore L a⁻¹)
      (IntegralFiniteAdelePhase.polarGaussianDualDilatedCore_nonneg L a⁻¹) b)

end PositiveDefiniteIntegralLattice
