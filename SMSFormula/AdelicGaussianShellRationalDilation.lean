import SMSFormula.AdelicGaussianShellRationalDilationBasics
import SMSFormula.AdelicGaussianSpinTamagawaEisensteinComparison

noncomputable section

open MeasureTheory PositiveDefiniteIntegralLattice RationalQuadraticSpaceMatrix
open scoped ENNReal

namespace PositiveDefiniteIntegralLattice

/-- The theta–Eisenstein comparison at integer norms only: `τ(Spin_V) = 1` follows from the shell
identities at integral represented norms for the standard core (width `a`) and for the dilated
dual core `Ψ(·/D)` (`D = |polarDeterminant L|`, width `a⁻¹`). These are exactly the integer-norm
shells where the core theorem applies. -/
theorem spinTamagawaNumberENNReal_eq_one_of_integerShellIdentities
    {r : ℕ} (L : PositiveDefiniteIntegralLattice (r + 2)) [Nonempty (Fin (r + 2))] (hr : 1 ≤ r)
    (hrank : 5 ≤ r + 2) (inst : Fintype L.ConcreteProperRationalDoubleCosetSet)
    {P : ℝ} (hP : 0 < P) (hconv : massLocalInverseProductTendsTo L P)
    {a : ℝ} (ha : 0 < a)
    (hC : (L.polarRealDeterminantScale : ℝ)⁻¹ * (1 / a ^ (1 / 2 : ℝ)) ^ (r + 2) ≠ 1)
    (hΦ : ∀ b : L.rationalQuadraticSpaceMatrix.RepresentedNonzeroRationalNorm,
      b.1 ∈ (algebraMap ℤ ℚ).range →
      L.probabilityNormalizedFullAdelicCliffordGeneralSpinRepresentedNormTheta hr inst hP hconv b
          (fun y ↦ ENNReal.ofReal ((IntegralFiniteAdelePhase.polarGaussianLatticeCore L a).val y))
          rationalIdeleClassUnitLogCutoff *
        (cliffordSpinCandidateRawOnoTamagawaDataOfLattice
          L (by omega) inst hP hconv).spinTamagawaNumberENNReal =
      ENNReal.ofReal (L.rationalQuadraticSpaceMatrix.realValueDensity
        (IntegralFiniteAdelePhase.polarGaussianLatticeCore L a).val
        (algebraMap ℚ RationalAdele b.1)))
    (hΨ : ∀ b : L.rationalQuadraticSpaceMatrix.RepresentedNonzeroRationalNorm,
      b.1 ∈ (algebraMap ℤ ℚ).range →
      L.probabilityNormalizedFullAdelicCliffordGeneralSpinRepresentedNormTheta hr inst hP hconv b
          (fun y ↦ ENNReal.ofReal ((IntegralFiniteAdelePhase.polarGaussianDualCore L a⁻¹).val
            (rationalAdeleVectorRationalDilation ((L.polarDeterminant.natAbs : ℚ))⁻¹ y)))
          rationalIdeleClassUnitLogCutoff *
        (cliffordSpinCandidateRawOnoTamagawaDataOfLattice
          L (by omega) inst hP hconv).spinTamagawaNumberENNReal =
      ENNReal.ofReal (L.rationalQuadraticSpaceMatrix.realValueDensity
        (fun y ↦ (IntegralFiniteAdelePhase.polarGaussianDualCore L a⁻¹).val
          (rationalAdeleVectorRationalDilation ((L.polarDeterminant.natAbs : ℚ))⁻¹ y))
        (algebraMap ℚ RationalAdele b.1))) :
    (cliffordSpinCandidateRawOnoTamagawaDataOfLattice
      L (by omega) inst hP hconv).spinTamagawaNumberENNReal = 1 := by
  have hD : ((L.polarDeterminant.natAbs : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast Int.natAbs_ne_zero.2 L.polarDeterminant_pos.ne'
  refine L.spinTamagawaNumberENNReal_eq_one_of_supportedShellIdentities hr hrank inst hP hconv ha hC
    hΦ (fun b hb ↦ ?_)
  refine (L.shellIdentity_iff_dilate hr inst hP hconv
    (IntegralFiniteAdelePhase.polarGaussianDualCore L a⁻¹).val b hD
    rationalIdeleClassUnitLogCutoff).1 (hΨ _ ?_)
  obtain ⟨k, hk⟩ := hb
  refine ⟨k, ?_⟩
  rw [RepresentedNonzeroRationalNorm.dilate_coe, hk]
  push_cast
  ring

/-- The integer-norm form in core terms: `τ(Spin_V) = 1` from the shell identities at integral norms
for the two core members `polarGaussianLatticeCore L a` and `polarGaussianDualDilatedCore L a⁻¹` --
exactly the inputs of the core theorem `representedNormTheta_mul_spinTamagawa_eq_core` with
`τ(Spin_{W_b}) = 1`. -/
theorem spinTamagawaNumberENNReal_eq_one_of_integerCoreShellIdentities
    {r : ℕ} (L : PositiveDefiniteIntegralLattice (r + 2)) [Nonempty (Fin (r + 2))] (hr : 1 ≤ r)
    (hrank : 5 ≤ r + 2) (inst : Fintype L.ConcreteProperRationalDoubleCosetSet)
    {P : ℝ} (hP : 0 < P) (hconv : massLocalInverseProductTendsTo L P)
    {a : ℝ} (ha : 0 < a)
    (hC : (L.polarRealDeterminantScale : ℝ)⁻¹ * (1 / a ^ (1 / 2 : ℝ)) ^ (r + 2) ≠ 1)
    (hΦ : ∀ b : L.rationalQuadraticSpaceMatrix.RepresentedNonzeroRationalNorm,
      b.1 ∈ (algebraMap ℤ ℚ).range →
      L.probabilityNormalizedFullAdelicCliffordGeneralSpinRepresentedNormTheta hr inst hP hconv b
          (fun y ↦ ENNReal.ofReal ((IntegralFiniteAdelePhase.polarGaussianLatticeCore L a).val y))
          rationalIdeleClassUnitLogCutoff *
        (cliffordSpinCandidateRawOnoTamagawaDataOfLattice
          L (by omega) inst hP hconv).spinTamagawaNumberENNReal =
      ENNReal.ofReal (L.rationalQuadraticSpaceMatrix.realValueDensity
        (IntegralFiniteAdelePhase.polarGaussianLatticeCore L a).val
        (algebraMap ℚ RationalAdele b.1)))
    (hΨ : ∀ b : L.rationalQuadraticSpaceMatrix.RepresentedNonzeroRationalNorm,
      b.1 ∈ (algebraMap ℤ ℚ).range →
      L.probabilityNormalizedFullAdelicCliffordGeneralSpinRepresentedNormTheta hr inst hP hconv b
          (fun y ↦ ENNReal.ofReal
            ((IntegralFiniteAdelePhase.polarGaussianDualDilatedCore L a⁻¹).val y))
          rationalIdeleClassUnitLogCutoff *
        (cliffordSpinCandidateRawOnoTamagawaDataOfLattice
          L (by omega) inst hP hconv).spinTamagawaNumberENNReal =
      ENNReal.ofReal (L.rationalQuadraticSpaceMatrix.realValueDensity
        (IntegralFiniteAdelePhase.polarGaussianDualDilatedCore L a⁻¹).val
        (algebraMap ℚ RationalAdele b.1))) :
    (cliffordSpinCandidateRawOnoTamagawaDataOfLattice
      L (by omega) inst hP hconv).spinTamagawaNumberENNReal = 1 := by
  have hval : (IntegralFiniteAdelePhase.polarGaussianDualDilatedCore L a⁻¹).val =
      fun y ↦ (IntegralFiniteAdelePhase.polarGaussianDualCore L a⁻¹).val
        (rationalAdeleVectorRationalDilation ((L.polarDeterminant.natAbs : ℚ))⁻¹ y) :=
    funext (IntegralFiniteAdelePhase.polarGaussianDualDilatedCore_val L a⁻¹)
  refine L.spinTamagawaNumberENNReal_eq_one_of_integerShellIdentities hr hrank inst hP hconv ha hC
    hΦ (fun b hb ↦ ?_)
  have h := hΨ b hb
  rw [hval] at h
  exact h

end PositiveDefiniteIntegralLattice
