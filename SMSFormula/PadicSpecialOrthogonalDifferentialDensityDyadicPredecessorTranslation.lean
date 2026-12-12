import SMSFormula.PadicSpecialOrthogonalDifferentialDensityDyadicAttainedTwoTorsion
import SMSFormula.PadicSpecialOrthogonalDifferentialDensityDyadicTranslation

/-!
# Predecessor-level dyadic density translation

The dyadic forward-Cayley difference contains a scalar factor two.  Retaining
that factor improves the translation theorem by one level: both the source
coordinate and its perturbation need only be divisible by `2^(k-1)` for their
forward Cayley matrices to agree modulo `2^k`.

After the determinant loss, a form-coordinate perturbation at original
residue level minus one has exactly this divisibility.  The strengthened ring
lemma therefore proves that the whole dyadic density source is saturated by
the predecessor form-coordinate ball.  No finite fiber count, quotient, or
gauge value is asserted here.
-/

noncomputable section

open Matrix
open scoped Matrix Matrix.Norms.Operator

namespace PositiveDefiniteIntegralLattice

variable {n : ℕ}

local instance fact_prime_two_predecessor_translation : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

/-- Adding a perturbation from the predecessor of the original dyadic
residue level preserves the complete selected density source. -/
theorem
    add_mem_dyadicDensityCongruenceSourceAmbientSet_of_mem_formElementaryBall_pred_residueLevel
    (L : PositiveDefiniteIntegralLattice n)
    (X Y :
      (skewAdjointMatricesLieSubalgebra
        (L.rationalFormMatrix.map (algebraMap ℚ ℚ_[2]))).toSubmodule)
    (hX : X ∈
      L.localPadicSpecialOrthogonalDifferentialDensityCongruenceSourceAmbientSet
        2)
    (hY : Y ∈
      skewAdjointFormElementaryPadicUniformCoordinateBall
        2
        (L.localPadicSpecialOrthogonalDifferentialDensityCongruenceFormCoordinateResidueLevel
            2 - 1)
        L.rationalFormMatrix (L.form_symm.map _)
          L.rationalFormMatrix_det_ne_zero) :
    X + Y ∈
      L.localPadicSpecialOrthogonalDifferentialDensityCongruenceSourceAmbientSet
        2 := by
  let k :=
    L.localPadicSpecialOrthogonalDifferentialDensityCongruenceDepth 2
  have hk : 2 ≤ k :=
    L.two_le_localPadicSpecialOrthogonalDifferentialDensityCongruenceDepth 2
  have hlevel :
      (k - 1) + padicValInt 2 L.pairingDeterminant =
        L.localPadicSpecialOrthogonalDifferentialDensityCongruenceFormCoordinateResidueLevel
            2 - 1 := by
    dsimp [k]
    unfold
      localPadicSpecialOrthogonalDifferentialDensityCongruenceFormCoordinateResidueLevel
    omega
  have hYlift : Y ∈
      skewAdjointFormElementaryPadicUniformCoordinateBall
        2 ((k - 1) + padicValInt 2 L.pairingDeterminant)
        L.rationalFormMatrix (L.form_symm.map _)
          L.rationalFormMatrix_det_ne_zero := by
    rwa [hlevel]
  obtain ⟨Xz, hXzmap, hXzmem⟩ :=
    L.exists_integral_skewAdjoint_lift_mem_span_pow_pred_of_mem_dyadicDensityCongruenceSourceAmbientSet
      X hX
  obtain ⟨Yz, hYzmap, hYzmem⟩ :=
    L.exists_integral_skewAdjoint_lift_mem_span_pow_of_mem_formElementaryUniformCoordinateBall_add_pairingDeterminantVal
      2 (k - 1) Y hYlift
  obtain ⟨hXzsource, hsumsource, hforwardDiff⟩ :=
    Matrix.entriesMemIdeal_cayleyRingForwardMatrix_add_sub_dyadic_pred
      k hk
      (Xz : Matrix (Fin n) (Fin n) ℤ_[2])
      (Yz : Matrix (Fin n) (Fin n) ℤ_[2])
      hXzmem hYzmem
  have hsumMap :
      (((Xz + Yz :
          (skewAdjointMatricesLieSubalgebra
            (L.pairingMatrix_padic 2)).toSubmodule) :
          Matrix (Fin n) (Fin n) ℤ_[2]).map PadicInt.Coe.ringHom) =
        ((X + Y :
          (skewAdjointMatricesLieSubalgebra
            (L.rationalFormMatrix.map (algebraMap ℚ ℚ_[2]))).toSubmodule) :
          Matrix (Fin n) (Fin n) ℚ_[2]) := by
    simp only [Submodule.coe_add, Matrix.map_add _ (fun a b ↦
      map_add PadicInt.Coe.ringHom a b), hXzmap, hYzmap]
  exact L.mem_dyadicDensityCongruenceSource_of_forwardCayley_sub X (X + Y) Xz (Xz + Yz)
    hX hXzmap hsumMap hXzsource hsumsource hforwardDiff

/-- The predecessor form-coordinate ball acts by additive translations on
the complete dyadic density source. -/
theorem
    add_mem_dyadicDensityCongruenceSourceAmbientSet_iff_of_mem_formElementaryBall_pred_residueLevel
    (L : PositiveDefiniteIntegralLattice n)
    (X Y :
      (skewAdjointMatricesLieSubalgebra
        (L.rationalFormMatrix.map (algebraMap ℚ ℚ_[2]))).toSubmodule)
    (hY : Y ∈
      skewAdjointFormElementaryPadicUniformCoordinateBall
        2
        (L.localPadicSpecialOrthogonalDifferentialDensityCongruenceFormCoordinateResidueLevel
            2 - 1)
        L.rationalFormMatrix (L.form_symm.map _)
          L.rationalFormMatrix_det_ne_zero) :
    X + Y ∈
        L.localPadicSpecialOrthogonalDifferentialDensityCongruenceSourceAmbientSet
          2 ↔
      X ∈
        L.localPadicSpecialOrthogonalDifferentialDensityCongruenceSourceAmbientSet
          2 := by
  constructor
  · intro hXY
    have h :=
      L.add_mem_dyadicDensityCongruenceSourceAmbientSet_of_mem_formElementaryBall_pred_residueLevel
        (X + Y) (-Y) hXY (by
          simpa only [mem_skewAdjointFormElementaryPadicUniformCoordinateBall_iff_upper,
            Submodule.coe_neg, Matrix.mul_neg, Matrix.neg_apply, norm_neg] using hY)
    simpa [add_assoc] using h
  · intro hX
    exact
      L.add_mem_dyadicDensityCongruenceSourceAmbientSet_of_mem_formElementaryBall_pred_residueLevel
        X Y hX hY

end PositiveDefiniteIntegralLattice
