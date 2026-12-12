import SMSFormula.PadicSpecialOrthogonalDifferentialDensityDyadicCayleyDepth
import SMSFormula.PadicSpecialOrthogonalDifferentialDensityDenominatorCongruenceRelativeResidue

/-!
# Dyadic translation for the density source

The one-power inverse-Cayley estimate gives here an integral skew-adjoint
representative of every dyadic source point.  This is the input
needed for an integral forward-Cayley comparison with a perturbation from the
selected determinant-loss inner ball.

No residue count or dyadic gauge value is asserted.
-/

noncomputable section

open Matrix
open scoped Matrix Matrix.Norms.Operator

namespace Matrix

variable {n : ℕ}

/-- The scalar two in the dyadic forward-Cayley difference recovers one
power: a depth-`k-1` perturbation changes the forward transform only at
depth `k`. -/
theorem entriesMemIdeal_cayleyRingForwardMatrix_add_sub_dyadic_pred
    (k : ℕ) (hk : 2 ≤ k)
    (X Y : Matrix (Fin n) (Fin n) ℤ_[2])
    (hX : entriesMemIdeal
      (Ideal.span {(2 : ℤ_[2]) ^ (k - 1)}) X)
    (hY : entriesMemIdeal
      (Ideal.span {(2 : ℤ_[2]) ^ (k - 1)}) Y) :
    IsUnit (1 - X) ∧
      IsUnit (1 - (X + Y)) ∧
      entriesMemIdeal
        (Ideal.span {(2 : ℤ_[2]) ^ k})
        (cayleyRingForwardMatrix (X + Y) -
          cayleyRingForwardMatrix X) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hkpred : 1 ≤ k - 1 := by omega
  have hXY : entriesMemIdeal
      (Ideal.span {(2 : ℤ_[2]) ^ (k - 1)}) (X + Y) := by
    intro i j
    exact Ideal.add_mem _ (hX i j) (hY i j)
  have hXunit : IsUnit (1 - X) :=
    padicIntMatrix_one_sub_isUnit_of_mem_span_pow hkpred X hX
  have hXYunit : IsUnit (1 - (X + Y)) :=
    padicIntMatrix_one_sub_isUnit_of_mem_span_pow hkpred (X + Y) hXY
  refine ⟨hXunit, hXYunit, ?_⟩
  have hright : entriesMemIdeal
      (Ideal.span {(2 : ℤ_[2]) ^ k})
      (cayleyRingTwoMatrix * ((X + Y) - X)) := by
    rw [show (X + Y) - X = Y by abel]
    rw [show cayleyRingTwoMatrix (ι := Fin n) (R := ℤ_[2]) * Y =
        (2 : ℤ_[2]) • Y by
      rw [smul_eq_diagonal_mul]
      rfl]
    intro i j
    rcases Ideal.mem_span_singleton.mp (hY i j) with ⟨z, hz⟩
    apply Ideal.mem_span_singleton.mpr
    refine ⟨z, ?_⟩
    rw [Matrix.smul_apply, smul_eq_mul, hz, ← mul_assoc,
      mul_comm (2 : ℤ_[2]) ((2 : ℤ_[2]) ^ (k - 1)),
      ← pow_succ,
      Nat.sub_add_cancel (by omega : 1 ≤ k)]
  exact (entriesMemIdeal_cayleyRingForwardMatrix_sub_iff_two_mul
    _ (X + Y) X hXYunit hXunit).mpr hright

/-- Adding a depth-`k` dyadic perturbation to a matrix divisible at depth
`k - 1` preserves the integral forward-Cayley domain and changes the forward
transform only by entries divisible at depth `k`.  The proof keeps both
noncommuting denominator factors and removes them only as integral matrix
units. -/
theorem entriesMemIdeal_cayleyRingForwardMatrix_add_sub_dyadic
    (k : ℕ) (hk : 2 ≤ k)
    (X Y : Matrix (Fin n) (Fin n) ℤ_[2])
    (hX : entriesMemIdeal
      (Ideal.span {(2 : ℤ_[2]) ^ (k - 1)}) X)
    (hY : entriesMemIdeal
      (Ideal.span {(2 : ℤ_[2]) ^ k}) Y) :
    IsUnit (1 - X) ∧
      IsUnit (1 - (X + Y)) ∧
      entriesMemIdeal
        (Ideal.span {(2 : ℤ_[2]) ^ k})
        (cayleyRingForwardMatrix (X + Y) -
          cayleyRingForwardMatrix X) := by
  have hYpred : entriesMemIdeal
      (Ideal.span {(2 : ℤ_[2]) ^ (k - 1)}) Y := by
    intro i j
    rcases Ideal.mem_span_singleton.mp (hY i j) with ⟨z, hz⟩
    apply Ideal.mem_span_singleton.mpr
    refine ⟨(2 : ℤ_[2]) * z, ?_⟩
    rw [hz, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  exact entriesMemIdeal_cayleyRingForwardMatrix_add_sub_dyadic_pred k hk X Y hX hYpred

end Matrix

namespace PositiveDefiniteIntegralLattice

variable {n : ℕ}

/-- Every point of the dyadic density source has an integral skew-adjoint
representative divisible by one less power of two than the selected
principal-congruence depth. -/
theorem
    exists_integral_skewAdjoint_lift_mem_span_pow_pred_of_mem_dyadicDensityCongruenceSourceAmbientSet
    (L : PositiveDefiniteIntegralLattice n)
    (X :
      (skewAdjointMatricesLieSubalgebra
        (L.rationalFormMatrix.map (algebraMap ℚ ℚ_[2]))).toSubmodule)
    (hX : X ∈
      L.localPadicSpecialOrthogonalDifferentialDensityCongruenceSourceAmbientSet
        2) :
    ∃ Xz :
        (skewAdjointMatricesLieSubalgebra
          (L.pairingMatrix_padic 2)).toSubmodule,
      (Xz : Matrix (Fin n) (Fin n) ℤ_[2]).map
          PadicInt.Coe.ringHom =
        (X : Matrix (Fin n) (Fin n) ℚ_[2]) ∧
      ∀ i j,
        (Xz : Matrix (Fin n) (Fin n) ℤ_[2]) i j ∈
          (Ideal.span
            {(2 : ℤ_[2]) ^
              (L.localPadicSpecialOrthogonalDifferentialDensityCongruenceDepth
                2 - 1)} : Ideal ℤ_[2]) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let k :=
    L.localPadicSpecialOrthogonalDifferentialDensityCongruenceDepth 2
  rcases
      L.exists_densityCongruenceKernel_inverse_formula_and_reduction_of_mem_sourceAmbientSet
        2 X hX with
    ⟨g, hg, hformula, hreduction⟩
  let h :=
    L.localPadicSpecialOrthogonalDifferentialStabilizerToHistorical 2 g
  let G : GL (Fin n) ℤ_[2] :=
    L.localPadicLatticeStabilizerIntegralGL 2 h.1
  have hbound0 :=
    Matrix.norm_integralMatrix_mul_dyadicIntegralCayleyInverse_le_pow_pred
      k
      (L.two_le_localPadicSpecialOrthogonalDifferentialDensityCongruenceDepth 2)
      (1 : Matrix (Fin n) (Fin n) ℤ_[2]) G hreduction
  have hGmap :
      G.1.map PadicInt.Coe.ringHom =
        ((g :
          specialFormPreservingMatrixSubgroup
            (L.rationalFormMatrix.map (algebraMap ℚ ℚ_[2]))).1.1.1 :
              Matrix (Fin n) (Fin n) ℚ_[2]) := by
    ext i j
    exact L.localPadicLatticeStabilizerIntegralGL_apply 2 h.1 i j
  have hbound : ∀ i j,
      ‖(X : Matrix (Fin n) (Fin n) ℚ_[2]) i j‖ ≤
        ‖(2 : ℚ_[2]) ^ (k - 1)‖ := by
    intro i j
    have hij := hbound0 i j
    rw [hGmap, ← hformula] at hij
    simpa using hij
  have hpow_le_one : ‖(2 : ℚ_[2]) ^ (k - 1)‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (le_of_lt Padic.norm_p_lt_one)
  let Xzm : Matrix (Fin n) (Fin n) ℤ_[2] :=
    fun i j ↦
      ⟨(X : Matrix (Fin n) (Fin n) ℚ_[2]) i j,
        (PadicInt.mem_subring_iff 2).2 ((hbound i j).trans hpow_le_one)⟩
  have hXzmap :
      Xzm.map PadicInt.Coe.ringHom =
        (X : Matrix (Fin n) (Fin n) ℚ_[2]) := by
    rfl
  have hnormpow :
      (2 : ℝ) ^ (-((k - 1 : ℕ) : ℤ)) =
        ‖(2 : ℚ_[2]) ^ (k - 1)‖ := by
    rw [norm_pow, Matrix.norm_two_dyadic]
    simp [inv_pow]
  have hXzmem : ∀ i j,
      Xzm i j ∈
        (Ideal.span {(2 : ℤ_[2]) ^ (k - 1)} : Ideal ℤ_[2]) := by
    intro i j
    apply (PadicInt.norm_le_pow_iff_mem_span_pow (Xzm i j) (k - 1)).1
    change
      ‖(X : Matrix (Fin n) (Fin n) ℚ_[2]) i j‖ ≤
        (2 : ℝ) ^ (-((k - 1 : ℕ) : ℤ))
    rw [hnormpow]
    exact hbound i j
  have hXzskew :
      Xzm ∈ skewAdjointMatricesLieSubalgebra (L.pairingMatrix_padic 2) := by
    apply (mem_ker_skewAdjointOperator_iff _ _).mp
    apply LinearMap.mem_ker.mpr
    apply Matrix.ext
    intro i j
    apply PadicInt.ext
    have hXop :
        skewAdjointOperator
            (L.rationalFormMatrix.map (algebraMap ℚ ℚ_[2]))
            (X : Matrix (Fin n) (Fin n) ℚ_[2]) = 0 :=
      LinearMap.mem_ker.mp
        ((mem_ker_skewAdjointOperator_iff
          (L.rationalFormMatrix.map (algebraMap ℚ ℚ_[2]))
          (X : Matrix (Fin n) (Fin n) ℚ_[2])).mpr X.property)
    have hmap :
        (skewAdjointOperator (L.pairingMatrix_padic 2) Xzm).map
            PadicInt.Coe.ringHom =
          skewAdjointOperator
            (L.rationalFormMatrix.map (algebraMap ℚ ℚ_[2]))
            (X : Matrix (Fin n) (Fin n) ℚ_[2]) := by
      have hFmap :
          (L.pairingMatrix_padic 2).map PadicInt.Coe.ringHom =
            L.rationalFormMatrix.map (algebraMap ℚ ℚ_[2]) :=
        (L.rationalFormMatrix_map_padic_eq_pairingMatrix_padicField 2).symm
      simp only [skewAdjointOperator_apply]
      rw [Matrix.map_add _ (fun a b ↦
        map_add PadicInt.Coe.ringHom a b),
        Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map,
        hXzmap, hFmap]
    change
      ((skewAdjointOperator (L.pairingMatrix_padic 2) Xzm).map
        PadicInt.Coe.ringHom) i j = 0
    rw [hmap, hXop]
    rfl
  exact ⟨⟨Xzm, hXzskew⟩, hXzmap, hXzmem⟩

/-- An integral Cayley difference that vanishes at the selected dyadic depth
preserves membership in the density source. -/
theorem mem_dyadicDensityCongruenceSource_of_forwardCayley_sub
    (L : PositiveDefiniteIntegralLattice n)
    (X Y : (skewAdjointMatricesLieSubalgebra
      (L.rationalFormMatrix.map (algebraMap ℚ ℚ_[2]))).toSubmodule)
    (Xz Yz : (skewAdjointMatricesLieSubalgebra (L.pairingMatrix_padic 2)).toSubmodule)
    (hX : X ∈ L.localPadicSpecialOrthogonalDifferentialDensityCongruenceSourceAmbientSet 2)
    (hXzmap : (Xz : Matrix (Fin n) (Fin n) ℤ_[2]).map PadicInt.Coe.ringHom =
      (X : Matrix (Fin n) (Fin n) ℚ_[2]))
    (hYzmap : (Yz : Matrix (Fin n) (Fin n) ℤ_[2]).map PadicInt.Coe.ringHom =
      (Y : Matrix (Fin n) (Fin n) ℚ_[2]))
    (hXzsource : (Xz : Matrix (Fin n) (Fin n) ℤ_[2]) ∈ cayleyRingSource)
    (hYzsource : (Yz : Matrix (Fin n) (Fin n) ℤ_[2]) ∈ cayleyRingSource)
    (hforwardDiff : entriesMemIdeal
      (Ideal.span {(2 : ℤ_[2]) ^ L.localPadicSpecialOrthogonalDifferentialDensityCongruenceDepth 2})
      (cayleyRingForwardMatrix (Yz : Matrix (Fin n) (Fin n) ℤ_[2]) -
        cayleyRingForwardMatrix (Xz : Matrix (Fin n) (Fin n) ℤ_[2]))) :
    Y ∈ L.localPadicSpecialOrthogonalDifferentialDensityCongruenceSourceAmbientSet 2 := by
  let k := L.localPadicSpecialOrthogonalDifferentialDensityCongruenceDepth 2
  obtain ⟨g, hg, hXinv⟩ :=
    L.exists_densityCongruenceKernel_eq_inverseCayley_of_mem_sourceAmbientSet
      2 X hX
  let e :=
    skewAdjointPadicCayleyTranslatedHomeomorph
      L.rationalFormMatrix 2 L.rationalFormMatrix_det_ne_zero 1
  let target :=
    L.localPadicSpecialOrthogonalDifferentialDensityCongruenceTargetPoint
      2 g hg
  have happly :
      e (L.localPadicSpecialOrthogonalDifferentialDensityCongruenceInverseCayley
        2 g hg) = target := by
    exact e.apply_symm_apply target
  have hforwardq :
      cayleyRingForwardMatrix
          (X : Matrix (Fin n) (Fin n) ℚ_[2]) =
        ((g :
          specialFormPreservingMatrixSubgroup
            (L.rationalFormMatrix.map (algebraMap ℚ ℚ_[2]))).1.1.1 :
              Matrix (Fin n) (Fin n) ℚ_[2]) := by
    rw [hXinv]
    calc
      cayleyRingForwardMatrix
          (((L.localPadicSpecialOrthogonalDifferentialDensityCongruenceInverseCayley
              2 g hg).1 : Matrix (Fin n) (Fin n) ℚ_[2])) =
        (e
          (L.localPadicSpecialOrthogonalDifferentialDensityCongruenceInverseCayley
            2 g hg)).1.1.1.1 := by
          rw [coe_skewAdjointPadicCayleyTranslatedHomeomorph_apply]
          change _ =
            (1 : Matrix (Fin n) (Fin n) ℚ_[2]) * _
          rw [Matrix.one_mul]
          rfl
      _ = target.1.1.1.1 := congrArg (fun z ↦ z.1.1.1.1) happly
      _ = _ := rfl
  let gh :=
    L.localPadicSpecialOrthogonalDifferentialStabilizerToHistorical 2 g
  let G : GL (Fin n) ℤ_[2] :=
    L.localPadicLatticeStabilizerIntegralGL 2 gh.1
  have hGmap :
      G.1.map PadicInt.Coe.ringHom =
        ((g :
          specialFormPreservingMatrixSubgroup
            (L.rationalFormMatrix.map (algebraMap ℚ ℚ_[2]))).1.1.1 :
              Matrix (Fin n) (Fin n) ℚ_[2]) := by
    ext i j
    exact L.localPadicLatticeStabilizerIntegralGL_apply 2 gh.1 i j
  have hforwardXz :
      cayleyRingForwardMatrix
          (Xz : Matrix (Fin n) (Fin n) ℤ_[2]) = G.1 := by
    apply Matrix.ext
    intro i j
    apply PadicInt.ext
    have hmap := Matrix.map_cayleyRingForwardMatrix_padicInt
      (Xz : Matrix (Fin n) (Fin n) ℤ_[2]) hXzsource
    have hmap' :
        (cayleyRingForwardMatrix
            (Xz : Matrix (Fin n) (Fin n) ℤ_[2])).map
              PadicInt.Coe.ringHom =
          ((g :
            specialFormPreservingMatrixSubgroup
              (L.rationalFormMatrix.map (algebraMap ℚ ℚ_[2]))).1.1.1 :
                Matrix (Fin n) (Fin n) ℚ_[2]) := by
      exact hmap.trans (by rw [hXzmap, hforwardq])
    exact congrFun (congrFun (hmap'.trans hGmap.symm) i) j
  have hreduce : ∀ i j, PadicInt.toZModPow k
      (cayleyRingForwardMatrix (Yz : Matrix (Fin n) (Fin n) ℤ_[2]) i j) =
        (1 : Matrix (Fin n) (Fin n) (ZMod (2 ^ k))) i j := by
    intro i j
    have hker :
        (cayleyRingForwardMatrix (Yz : Matrix (Fin n) (Fin n) ℤ_[2]) -
          cayleyRingForwardMatrix (Xz : Matrix (Fin n) (Fin n) ℤ_[2])) i j ∈
          RingHom.ker (PadicInt.toZModPow k) := by
      simpa only [PadicInt.ker_toZModPow] using hforwardDiff i j
    rw [RingHom.mem_ker] at hker
    change PadicInt.toZModPow k
      (cayleyRingForwardMatrix (Yz : Matrix (Fin n) (Fin n) ℤ_[2]) i j -
        cayleyRingForwardMatrix (Xz : Matrix (Fin n) (Fin n) ℤ_[2]) i j) = 0 at hker
    rw [map_sub] at hker
    rw [sub_eq_zero.mp hker, hforwardXz]
    exact L.localPadicSpecialOrthogonalDifferentialDensityCongruence_reduction_apply 2 g hg i j
  exact
    L.mem_localPadicSpecialOrthogonalDifferentialDensityCongruenceSourceAmbientSet_of_integral_forwardCayley_reduction
      2 Y Yz hYzmap hYzsource hreduce

/-- Adding a perturbation from the selected determinant-loss inner ball
preserves the dyadic density source.  The source coordinate itself is only
known integral at depth `k - 1`; the exact forward-Cayley comparison recovers
the full depth-`k` principal reduction after the perturbation. -/
theorem
    add_mem_dyadicDensityCongruenceSourceAmbientSet_of_mem_formElementaryBall_add_pairingDeterminantVal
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
        (L.localPadicSpecialOrthogonalDifferentialDensityCongruenceDepth 2 +
          padicValInt 2 L.pairingDeterminant)
        L.rationalFormMatrix (L.form_symm.map _)
          L.rationalFormMatrix_det_ne_zero) :
    X + Y ∈
      L.localPadicSpecialOrthogonalDifferentialDensityCongruenceSourceAmbientSet
        2 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let k :=
    L.localPadicSpecialOrthogonalDifferentialDensityCongruenceDepth 2
  obtain ⟨Xz, hXzmap, hXzmem⟩ :=
    L.exists_integral_skewAdjoint_lift_mem_span_pow_pred_of_mem_dyadicDensityCongruenceSourceAmbientSet
      X hX
  obtain ⟨Yz, hYzmap, hYzmem⟩ :=
    L.exists_integral_skewAdjoint_lift_mem_span_pow_of_mem_formElementaryUniformCoordinateBall_add_pairingDeterminantVal
      2 k Y hY
  obtain ⟨hXzsource, hsumsource, hforwardDiff⟩ :=
    Matrix.entriesMemIdeal_cayleyRingForwardMatrix_add_sub_dyadic
      k
      (L.two_le_localPadicSpecialOrthogonalDifferentialDensityCongruenceDepth 2)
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

/-- The selected determinant-loss inner ball acts by additive translations on
the dyadic density source. -/
theorem
    add_mem_dyadicDensityCongruenceSourceAmbientSet_iff_of_mem_formElementaryBall_add_pairingDeterminantVal
    (L : PositiveDefiniteIntegralLattice n)
    (X Y :
      (skewAdjointMatricesLieSubalgebra
        (L.rationalFormMatrix.map (algebraMap ℚ ℚ_[2]))).toSubmodule)
    (hY : Y ∈
      skewAdjointFormElementaryPadicUniformCoordinateBall
        2
        (L.localPadicSpecialOrthogonalDifferentialDensityCongruenceDepth 2 +
          padicValInt 2 L.pairingDeterminant)
        L.rationalFormMatrix (L.form_symm.map _)
          L.rationalFormMatrix_det_ne_zero) :
    X + Y ∈
        L.localPadicSpecialOrthogonalDifferentialDensityCongruenceSourceAmbientSet
          2 ↔
      X ∈
        L.localPadicSpecialOrthogonalDifferentialDensityCongruenceSourceAmbientSet
          2 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · intro hXY
    have h :=
      L.add_mem_dyadicDensityCongruenceSourceAmbientSet_of_mem_formElementaryBall_add_pairingDeterminantVal
        (X + Y) (-Y) hXY (by
          simpa only [mem_skewAdjointFormElementaryPadicUniformCoordinateBall_iff_upper,
            Submodule.coe_neg, Matrix.mul_neg, Matrix.neg_apply, norm_neg] using hY)
    simpa [add_assoc] using h
  · intro hX
    exact
      L.add_mem_dyadicDensityCongruenceSourceAmbientSet_of_mem_formElementaryBall_add_pairingDeterminantVal
        X Y hX hY

end PositiveDefiniteIntegralLattice
