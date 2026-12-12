import SMSFormula.AdelicGaussianDualCarrierCore
import SMSFormula.RationalAdeleCutoffNormalizedDualFunctionalEquation
import SMSFormula.AdelicGaussianPolarShellDensity
import SMSFormula.RationalCliffordGeneralSpinCutoffNormalizedThetaReal
import SMSFormula.RationalCliffordGeneralSpinPolarGaussianLatticeCutoffFinite
import SMSFormula.RationalCliffordGeneralSpinAllRationalThetaCalibration

/-! # Comparison of Spin Tamagawa numbers from supplied shell identities

The standard theta gives finiteness in rank at least three. The comparison
uses the theta covariance and the supplied shell and aggregate identities
to identify the Spin Tamagawa number with the common complement volume.
-/

noncomputable section

open MeasureTheory PositiveDefiniteIntegralLattice RationalQuadraticSpaceMatrix
open scoped ENNReal

namespace PositiveDefiniteIntegralLattice

theorem ENNReal.div_mul_mul_cancel_right_of_ne {x m τ : ℝ≥0∞} (hm0 : m ≠ 0) (hmtop : m ≠ ⊤)
    (hτ0 : τ ≠ 0) (hτtop : τ ≠ ⊤) : x / (m * τ) * τ = x / m := by
  rw [div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (Or.inl hm0) (Or.inl hmtop), mul_assoc,
    mul_assoc, ENNReal.inv_mul_cancel hτ0 hτtop, mul_one]

/-- The two normalizations of one represented-norm shell differ exactly by `τ_V`. -/
theorem probabilityNormalizedRepresentedNormTheta_mul_spinTamagawa_eq_cutoffNormalized
    {r : ℕ} (L : PositiveDefiniteIntegralLattice (r + 2)) [Nonempty (Fin (r + 2))] (hr : 1 ≤ r)
    (inst : Fintype L.ConcreteProperRationalDoubleCosetSet)
    {P : ℝ} (hP : 0 < P) (hconv : massLocalInverseProductTendsTo L P)
    (hτtop : (cliffordSpinCandidateRawOnoTamagawaDataOfLattice
      L (by omega) inst hP hconv).spinTamagawaNumberENNReal ≠ ⊤)
    (b : L.rationalQuadraticSpaceMatrix.RepresentedNonzeroRationalNorm)
    (Phi : (Fin (r + 2) → RationalAdele) → ℝ≥0∞) (f : ℝ → ℝ≥0∞)
    (hf0 : rationalIdeleClassLogCutoffLIntegral f ≠ 0)
    (hftop : rationalIdeleClassLogCutoffLIntegral f ≠ ⊤) :
    L.probabilityNormalizedFullAdelicCliffordGeneralSpinRepresentedNormTheta hr inst hP hconv b
        Phi f *
      (cliffordSpinCandidateRawOnoTamagawaDataOfLattice
        L (by omega) inst hP hconv).spinTamagawaNumberENNReal =
    L.cutoffNormalizedFullAdelicCliffordGeneralSpinRepresentedNormTheta hr inst hP hconv b Phi f := by
  unfold probabilityNormalizedFullAdelicCliffordGeneralSpinRepresentedNormTheta
    cutoffNormalizedFullAdelicCliffordGeneralSpinRepresentedNormTheta
  dsimp only
  exact ENNReal.div_mul_mul_cancel_right_of_ne hf0 hftop
    (RationalQuadraticSpaceMatrix.CliffordSpinCandidateRawOnoTamagawaData.spinTamagawaNumberENNReal_ne_zero
      _) hτtop

/-- The finiteness of the intrinsic Spin quantity, without `τ(SO) = 2`: the
cutoff-normalized standard theta is finite and contains `τ_V · Φ(0) = τ_V`. -/
theorem spinTamagawaNumberENNReal_ne_top_of_standardTheta
    {r : ℕ} (L : PositiveDefiniteIntegralLattice (r + 2)) [Nonempty (Fin (r + 2))] (hr : 1 ≤ r)
    (inst : Fintype L.ConcreteProperRationalDoubleCosetSet)
    {P : ℝ} (hP : 0 < P) (hconv : massLocalInverseProductTendsTo L P) :
    (cliffordSpinCandidateRawOnoTamagawaDataOfLattice
      L (by omega) inst hP hconv).spinTamagawaNumberENNReal ≠ ⊤ := by
  obtain ⟨h1, -⟩ := L.cutoffNormalizedFullAdelicCliffordGeneralSpinTheta_terms_ne_top hr inst hP
    hconv (rationalAdeleVectorPolarGaussianLatticeTestENNReal L 1)
    (L.measurable_rationalAdeleVectorPolarGaussianLatticeTestENNReal 1)
    rationalIdeleClassUnitLogCutoff measurable_rationalIdeleClassUnitLogCutoff
    rationalIdeleClassLogCutoffLIntegral_unit_ne_zero rationalIdeleClassLogCutoffLIntegral_unit_ne_top
    (L.fullAdelicCliffordGeneralSpinPolarGaussianLatticeThetaLogCutoffIntegral_ne_top hr inst hP
      hconv one_pos)
  have h0 : rationalAdeleVectorPolarGaussianLatticeTestENNReal L 1 0 = 1 := by
    simp [rationalAdeleVectorPolarGaussianLatticeTestENNReal,
      rationalAdeleVectorPolarGaussianLatticeTest_zero]
  rwa [h0, mul_one] at h1

/-- A finite nonzero extended real equal to its own square is one. -/
theorem ENNReal.eq_one_of_mul_self_eq_self {t : ℝ≥0∞} (h0 : t ≠ 0) (htop : t ≠ ⊤)
    (h : t * t = t) : t = 1 := by
  have h' : t * t = t * 1 := by rw [mul_one, h]
  exact (ENNReal.mul_right_inj h0 htop).1 h'

/-- The theta–Eisenstein comparison with a common complement volume, in every rank `≥ 3`.  Given
nonnegative summable shell densities `ρ_Φ, ρ_Ψ` on the represented nonzero rational norms, the
supplied shell identities `Θ^p_b · τ_V = t · ρ(b)` for the standard test at width `a` and the
dual test at width `a⁻¹`, and the supplied aggregate `1 + Σ ρ_Φ = C (1 + Σ ρ_Ψ)` with `C ≠ 1`,
the intrinsic Spin quantity equals `t`. -/
theorem spinTamagawaNumberENNReal_eq_of_commonComplementShellIdentities
    {r : ℕ} (L : PositiveDefiniteIntegralLattice (r + 2)) [Nonempty (Fin (r + 2))] (hr : 1 ≤ r)
    (inst : Fintype L.ConcreteProperRationalDoubleCosetSet)
    {P : ℝ} (hP : 0 < P) (hconv : massLocalInverseProductTendsTo L P)
    {a : ℝ} (ha : 0 < a)
    (hC : (L.polarRealDeterminantScale : ℝ)⁻¹ * (1 / a ^ (1 / 2 : ℝ)) ^ (r + 2) ≠ 1)
    {t : ℝ≥0∞} (ht : t ≠ ⊤)
    (ρΦ ρΨ : L.rationalQuadraticSpaceMatrix.RepresentedNonzeroRationalNorm → ℝ)
    (hρΦnn : ∀ b, 0 ≤ ρΦ b) (hρΨnn : ∀ b, 0 ≤ ρΨ b)
    (hsumρΦ : Summable ρΦ) (hsumρΨ : Summable ρΨ)
    (hΦ : ∀ b : L.rationalQuadraticSpaceMatrix.RepresentedNonzeroRationalNorm,
      L.probabilityNormalizedFullAdelicCliffordGeneralSpinRepresentedNormTheta hr inst hP hconv b
          (fun y ↦ ENNReal.ofReal ((IntegralFiniteAdelePhase.polarGaussianLatticeCore L a).val y))
          rationalIdeleClassUnitLogCutoff *
        (cliffordSpinCandidateRawOnoTamagawaDataOfLattice
          L (by omega) inst hP hconv).spinTamagawaNumberENNReal =
      t * ENNReal.ofReal (ρΦ b))
    (hΨ : ∀ b : L.rationalQuadraticSpaceMatrix.RepresentedNonzeroRationalNorm,
      L.probabilityNormalizedFullAdelicCliffordGeneralSpinRepresentedNormTheta hr inst hP hconv b
          (fun y ↦ ENNReal.ofReal ((IntegralFiniteAdelePhase.polarGaussianDualCore L a⁻¹).val y))
          rationalIdeleClassUnitLogCutoff *
        (cliffordSpinCandidateRawOnoTamagawaDataOfLattice
          L (by omega) inst hP hconv).spinTamagawaNumberENNReal =
      t * ENNReal.ofReal (ρΨ b))
    (hE : 1 + ∑' b, ρΦ b =
      (L.polarRealDeterminantScale : ℝ)⁻¹ * (1 / a ^ (1 / 2 : ℝ)) ^ (r + 2) *
        (1 + ∑' b, ρΨ b)) :
    (cliffordSpinCandidateRawOnoTamagawaDataOfLattice
      L (by omega) inst hP hconv).spinTamagawaNumberENNReal = t := by
  set τ := (cliffordSpinCandidateRawOnoTamagawaDataOfLattice
    L (by omega) inst hP hconv).spinTamagawaNumberENNReal with hτdef
  set C : ℝ := (L.polarRealDeterminantScale : ℝ)⁻¹ * (1 / a ^ (1 / 2 : ℝ)) ^ (r + 2) with hCdef
  have hCpos : 0 < C := by
    have hdet : 0 < (L.polarRealDeterminantScale : ℝ)⁻¹ :=
      inv_pos.2 L.polarRealDeterminantScale_pos
    have : 0 < a ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos ha _
    positivity
  have hτtop : τ ≠ ⊤ := L.spinTamagawaNumberENNReal_ne_top_of_standardTheta hr inst hP hconv
  -- the shell identities in cutoff normalization
  have hΦE : rationalAdeleVectorPolarGaussianLatticeTestENNReal L a =
      fun y ↦ ENNReal.ofReal ((IntegralFiniteAdelePhase.polarGaussianLatticeCore L a).val y) :=
    funext (IntegralFiniteAdelePhase.rationalAdeleVectorPolarGaussianLatticeTestENNReal_eq_ofReal L a)
  have hΨE : rationalAdeleVectorPolarGaussianDualTestENNReal L a⁻¹ =
      fun y ↦ ENNReal.ofReal ((IntegralFiniteAdelePhase.polarGaussianDualCore L a⁻¹).val y) :=
    funext (IntegralFiniteAdelePhase.rationalAdeleVectorPolarGaussianDualTestENNReal_eq_ofReal L a⁻¹)
  have hcutΦ : ∀ b, L.cutoffNormalizedFullAdelicCliffordGeneralSpinRepresentedNormTheta hr inst hP
      hconv b (rationalAdeleVectorPolarGaussianLatticeTestENNReal L a)
      rationalIdeleClassUnitLogCutoff = t * ENNReal.ofReal (ρΦ b) := by
    intro b
    rw [hΦE, ← L.probabilityNormalizedRepresentedNormTheta_mul_spinTamagawa_eq_cutoffNormalized hr
      inst hP hconv hτtop b _ _ rationalIdeleClassLogCutoffLIntegral_unit_ne_zero
      rationalIdeleClassLogCutoffLIntegral_unit_ne_top, hΦ b]
  have hcutΨ : ∀ b, L.cutoffNormalizedFullAdelicCliffordGeneralSpinRepresentedNormTheta hr inst hP
      hconv b (rationalAdeleVectorPolarGaussianDualTestENNReal L a⁻¹)
      rationalIdeleClassUnitLogCutoff = t * ENNReal.ofReal (ρΨ b) := by
    intro b
    rw [hΨE, ← L.probabilityNormalizedRepresentedNormTheta_mul_spinTamagawa_eq_cutoffNormalized hr
      inst hP hconv hτtop b _ _ rationalIdeleClassLogCutoffLIntegral_unit_ne_zero
      rationalIdeleClassLogCutoffLIntegral_unit_ne_top, hΨ b]
  -- Theta covariance
  have hcov := L.spinTamagawaNumberENNReal_add_representedNorm_standard_eq_const_mul_dual hr inst
    hP hconv ha
  simp only [hcutΦ, hcutΨ, ENNReal.tsum_mul_left] at hcov
  rw [← hτdef, ← hCdef] at hcov
  rw [← ENNReal.ofReal_tsum_of_nonneg hρΦnn hsumρΦ,
    ← ENNReal.ofReal_tsum_of_nonneg hρΨnn hsumρΨ] at hcov
  set X := ∑' b, ρΦ b with hXdef
  set Y := ∑' b, ρΨ b with hYdef
  have hX : 0 ≤ X := tsum_nonneg hρΦnn
  have hY : 0 ≤ Y := tsum_nonneg hρΨnn
  -- the real comparison
  have hτr := ENNReal.ofReal_toReal hτtop
  have htr := ENNReal.ofReal_toReal ht
  rw [← hτr, ← htr, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity), ← ENNReal.ofReal_mul hCpos.le,
    ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)] at hcov
  have hEt : t.toReal * (1 + X) = t.toReal * (C * (1 + Y)) := by rw [hE]
  have hfinal : (τ.toReal - t.toReal) * (1 - C) = 0 := by linear_combination hcov - hEt
  rcases mul_eq_zero.1 hfinal with h | h
  · rw [← hτr, ← htr, show τ.toReal = t.toReal by linarith]
  · exact absurd (by linarith : C = 1) hC

/-- The quaternion bootstrap, algebraic form. If the shell identities of
`spinTamagawaNumberENNReal_eq_of_commonComplementShellIdentities` hold with a common nonzero finite
complement factor `t`, the aggregate holds, and `τ_V = t · t`, then `t = 1` (and hence `τ_V = 1`).

For the quaternion norm space of a positive definite ternary space `T`, `t = τ(Spin_T)` and
`τ_V = t²` are the supplied Clifford/measure bridge; nothing here proves them. -/
theorem eq_one_of_commonComplementShellIdentities_of_eq_mul_self
    {r : ℕ} (L : PositiveDefiniteIntegralLattice (r + 2)) [Nonempty (Fin (r + 2))] (hr : 1 ≤ r)
    (inst : Fintype L.ConcreteProperRationalDoubleCosetSet)
    {P : ℝ} (hP : 0 < P) (hconv : massLocalInverseProductTendsTo L P)
    {a : ℝ} (ha : 0 < a)
    (hC : (L.polarRealDeterminantScale : ℝ)⁻¹ * (1 / a ^ (1 / 2 : ℝ)) ^ (r + 2) ≠ 1)
    {t : ℝ≥0∞} (ht0 : t ≠ 0) (ht : t ≠ ⊤)
    (ρΦ ρΨ : L.rationalQuadraticSpaceMatrix.RepresentedNonzeroRationalNorm → ℝ)
    (hρΦnn : ∀ b, 0 ≤ ρΦ b) (hρΨnn : ∀ b, 0 ≤ ρΨ b)
    (hsumρΦ : Summable ρΦ) (hsumρΨ : Summable ρΨ)
    (hΦ : ∀ b : L.rationalQuadraticSpaceMatrix.RepresentedNonzeroRationalNorm,
      L.probabilityNormalizedFullAdelicCliffordGeneralSpinRepresentedNormTheta hr inst hP hconv b
          (fun y ↦ ENNReal.ofReal ((IntegralFiniteAdelePhase.polarGaussianLatticeCore L a).val y))
          rationalIdeleClassUnitLogCutoff *
        (cliffordSpinCandidateRawOnoTamagawaDataOfLattice
          L (by omega) inst hP hconv).spinTamagawaNumberENNReal =
      t * ENNReal.ofReal (ρΦ b))
    (hΨ : ∀ b : L.rationalQuadraticSpaceMatrix.RepresentedNonzeroRationalNorm,
      L.probabilityNormalizedFullAdelicCliffordGeneralSpinRepresentedNormTheta hr inst hP hconv b
          (fun y ↦ ENNReal.ofReal ((IntegralFiniteAdelePhase.polarGaussianDualCore L a⁻¹).val y))
          rationalIdeleClassUnitLogCutoff *
        (cliffordSpinCandidateRawOnoTamagawaDataOfLattice
          L (by omega) inst hP hconv).spinTamagawaNumberENNReal =
      t * ENNReal.ofReal (ρΨ b))
    (hE : 1 + ∑' b, ρΦ b =
      (L.polarRealDeterminantScale : ℝ)⁻¹ * (1 / a ^ (1 / 2 : ℝ)) ^ (r + 2) *
        (1 + ∑' b, ρΨ b))
    (hsq : (cliffordSpinCandidateRawOnoTamagawaDataOfLattice
      L (by omega) inst hP hconv).spinTamagawaNumberENNReal = t * t) :
    t = 1 := by
  have h := L.spinTamagawaNumberENNReal_eq_of_commonComplementShellIdentities hr inst hP hconv ha hC
    ht ρΦ ρΨ hρΦnn hρΨnn hsumρΦ hsumρΨ hΦ hΨ hE
  exact ENNReal.eq_one_of_mul_self_eq_self ht0 ht (hsq.symm.trans h)

end PositiveDefiniteIntegralLattice

namespace PositiveDefiniteIntegralLattice.IntegralFiniteAdelePhase

/-- Some positive width has dilation constant `D · (1/√a)^N ≠ 1` (`N ≠ 0`): `a = 1` or `a = 4`. -/
theorem exists_pos_dilationConstant_ne_one {N : ℕ} (hN : N ≠ 0) (D : ℝ) :
    ∃ a : ℝ, 0 < a ∧ D * (1 / a ^ (1 / 2 : ℝ)) ^ N ≠ 1 := by
  by_cases hD : D = 1
  · refine ⟨4, by norm_num, ?_⟩
    have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hD, h4, one_mul]
    exact (pow_lt_one₀ (by norm_num) (by norm_num) hN).ne
  · refine ⟨1, one_pos, ?_⟩
    simpa using hD

end PositiveDefiniteIntegralLattice.IntegralFiniteAdelePhase

end
