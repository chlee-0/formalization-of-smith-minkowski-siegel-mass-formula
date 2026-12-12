import SMSFormula.AddSubgroupCosetContraction
import SMSFormula.PadicCayleyTranslatedChartOverlapContraction
import SMSFormula.SkewAdjointPadicCoordinateBallAbsorption

/-!
# Local inversion of the derivative-normalized p-adic overlap transition

The strict two-point estimate and coordinate-lattice absorption hold
simultaneously on one common translated coordinate ball with a single
contraction coefficient strictly below one.  After normalizing the nonlinear
overlap transition by the inverse derivative at the center, the resulting map
fixes the center and has exactly those two error properties.

The generic closed-coset contraction theorem therefore makes the normalized
transition a bijection of the selected coordinate ball onto itself.
-/

noncomputable section

open scoped Matrix Matrix.Norms.Operator Topology NNReal ENNReal

namespace PositiveDefiniteIntegralLattice

open Matrix

variable {n : ℕ}

/-- One selected source ball carries a common strict contraction coefficient,
the norm estimate, and coordinate-subgroup membership of the normalized
two-point error. -/
theorem
    exists_skewAdjointPadicTranslatedUniformCoordinateBall_reverse_contraction_and_error_mem
    (F : Matrix (Fin n) (Fin n) ℚ) (p : ℕ) [Fact (Nat.Prime p)]
    (hF : F.det ≠ 0)
    (c d : specialFormPreservingMatrixSubgroup
      (F.map (algebraMap ℚ ℚ_[p])))
    (X : skewAdjointPadicCayleyTranslatedSourceOverlap F p hF c d) :
    ∃ q : ℝ≥0, q < 1 ∧ ∃ k,
      Matrix.skewAdjointPadicTranslatedUniformCoordinateBall F p k
          (skewAdjointPadicCayleyTranslatedSourceOverlapAmbientInclusion
            p n F hF c d X) ⊆
        skewAdjointPadicCayleyTranslatedSourceOverlapAmbientSet
          p n F hF c d ∧
      (∀ y ∈
          Matrix.skewAdjointPadicTranslatedUniformCoordinateBall F p k
            (skewAdjointPadicCayleyTranslatedSourceOverlapAmbientInclusion
              p n F hF c d X),
        skewAdjointPadicCayleyTranslatedSourceOverlapAmbientTransitionJacobianInverse
              p n F hF c d y =
          skewAdjointPadicCayleyTranslatedSourceOverlapAmbientTransitionJacobianInverse
              p n F hF c d
              (skewAdjointPadicCayleyTranslatedSourceOverlapAmbientInclusion
                p n F hF c d X)) ∧
      (∀ y ∈
          Matrix.skewAdjointPadicTranslatedUniformCoordinateBall F p k
            (skewAdjointPadicCayleyTranslatedSourceOverlapAmbientInclusion
              p n F hF c d X),
        ∀ z ∈
          Matrix.skewAdjointPadicTranslatedUniformCoordinateBall F p k
            (skewAdjointPadicCayleyTranslatedSourceOverlapAmbientInclusion
              p n F hF c d X),
          ‖skewAdjointPadicCayleyTranslatedSourceOverlapTransitionReverseEndomorphism
                F p hF c d X
                (skewAdjointPadicCayleyTranslatedSourceOverlapAmbientMeasurableTransition
                    p n F hF c d y -
                  skewAdjointPadicCayleyTranslatedSourceOverlapAmbientMeasurableTransition
                    p n F hF c d z) -
              (y - z)‖ ≤
            (q : ℝ) * ‖y - z‖) ∧
      ∀ y ∈
          Matrix.skewAdjointPadicTranslatedUniformCoordinateBall F p k
            (skewAdjointPadicCayleyTranslatedSourceOverlapAmbientInclusion
              p n F hF c d X),
        ∀ z ∈
          Matrix.skewAdjointPadicTranslatedUniformCoordinateBall F p k
            (skewAdjointPadicCayleyTranslatedSourceOverlapAmbientInclusion
              p n F hF c d X),
          skewAdjointPadicCayleyTranslatedSourceOverlapTransitionReverseEndomorphism
                F p hF c d X
                (skewAdjointPadicCayleyTranslatedSourceOverlapAmbientMeasurableTransition
                    p n F hF c d y -
                  skewAdjointPadicCayleyTranslatedSourceOverlapAmbientMeasurableTransition
                    p n F hF c d z) -
              (y - z) ∈
            Matrix.skewAdjointPadicUniformCoordinateBallAddSubgroup F p k := by
  obtain ⟨q₀, hq₀, habsorb⟩ :=
    Matrix.exists_skewAdjointPadicUniformCoordinateBall_norm_absorption F p
  obtain ⟨qReal, hqReal, hqReal_lt⟩ := exists_between (lt_min hq₀ zero_lt_one)
  let q : ℝ≥0 := ⟨qReal, hqReal.le⟩
  have hq : q < 1 := by
    exact_mod_cast hqReal_lt.trans_le (min_le_right q₀ 1)
  have hq_le_q₀ : (q : ℝ) ≤ q₀ :=
    hqReal_lt.le.trans (min_le_left q₀ 1)
  obtain ⟨k, hkU, hkconst, hknorm⟩ :=
    exists_skewAdjointPadicTranslatedUniformCoordinateBall_subset_ambientOverlap_const_jacobianInverse_reverse_contraction
      F p hF c d X hqReal
  refine ⟨q, hq, k, hkU, hkconst, hknorm, ?_⟩
  intro y hy z hz
  have hyz :=
    Matrix.sub_mem_skewAdjointPadicUniformCoordinateBall_of_mem_translated
      F p k _ y z hy hz
  have herr :
      skewAdjointPadicCayleyTranslatedSourceOverlapTransitionReverseEndomorphism
              F p hF c d X
              (skewAdjointPadicCayleyTranslatedSourceOverlapAmbientMeasurableTransition
                  p n F hF c d y -
                skewAdjointPadicCayleyTranslatedSourceOverlapAmbientMeasurableTransition
                  p n F hF c d z) -
            (y - z) ∈
        Matrix.skewAdjointPadicUniformCoordinateBall F p k :=
    habsorb k (y - z) _ hyz
      ((hknorm y hy z hz).trans
        (mul_le_mul_of_nonneg_right hq_le_q₀ (norm_nonneg (y - z))))
  rw [← Matrix.skewAdjointPadicUniformCoordinateBallAddSubgroup_coe] at herr
  exact herr

/-- The overlap transition normalized by the inverse derivative at `X`, with
the ambient source coordinate as fixed center. -/
def skewAdjointPadicCayleyTranslatedSourceOverlapDerivativeNormalizedTransition
    (F : Matrix (Fin n) (Fin n) ℚ) (p : ℕ) [Fact (Nat.Prime p)]
    (hF : F.det ≠ 0)
    (c d : specialFormPreservingMatrixSubgroup
      (F.map (algebraMap ℚ ℚ_[p])))
    (X : skewAdjointPadicCayleyTranslatedSourceOverlap F p hF c d)
    (y : (skewAdjointMatricesLieSubalgebra
      (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule) :
    (skewAdjointMatricesLieSubalgebra
      (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule :=
  skewAdjointPadicCayleyTranslatedSourceOverlapAmbientInclusion
      p n F hF c d X +
    skewAdjointPadicCayleyTranslatedSourceOverlapTransitionReverseEndomorphism
      F p hF c d X
      (skewAdjointPadicCayleyTranslatedSourceOverlapAmbientMeasurableTransition
          p n F hF c d y -
        skewAdjointPadicCayleyTranslatedSourceOverlapAmbientMeasurableTransition
          p n F hF c d
          (skewAdjointPadicCayleyTranslatedSourceOverlapAmbientInclusion
            p n F hF c d X))

@[simp]
theorem
    skewAdjointPadicCayleyTranslatedSourceOverlapDerivativeNormalizedTransition_center
    (F : Matrix (Fin n) (Fin n) ℚ) (p : ℕ) [Fact (Nat.Prime p)]
    (hF : F.det ≠ 0)
    (c d : specialFormPreservingMatrixSubgroup
      (F.map (algebraMap ℚ ℚ_[p])))
    (X : skewAdjointPadicCayleyTranslatedSourceOverlap F p hF c d) :
    skewAdjointPadicCayleyTranslatedSourceOverlapDerivativeNormalizedTransition
        F p hF c d X
        (skewAdjointPadicCayleyTranslatedSourceOverlapAmbientInclusion
          p n F hF c d X) =
      skewAdjointPadicCayleyTranslatedSourceOverlapAmbientInclusion
        p n F hF c d X := by
  simp [skewAdjointPadicCayleyTranslatedSourceOverlapDerivativeNormalizedTransition]

/-- The two-point identity error of the normalized transition is exactly the
inverse-derivative transition error. -/
theorem
    skewAdjointPadicCayleyTranslatedSourceOverlapDerivativeNormalizedTransition_sub_sub
    (F : Matrix (Fin n) (Fin n) ℚ) (p : ℕ) [Fact (Nat.Prime p)]
    (hF : F.det ≠ 0)
    (c d : specialFormPreservingMatrixSubgroup
      (F.map (algebraMap ℚ ℚ_[p])))
    (X : skewAdjointPadicCayleyTranslatedSourceOverlap F p hF c d)
    (y z : (skewAdjointMatricesLieSubalgebra
      (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule) :
    skewAdjointPadicCayleyTranslatedSourceOverlapDerivativeNormalizedTransition
          F p hF c d X y -
        skewAdjointPadicCayleyTranslatedSourceOverlapDerivativeNormalizedTransition
          F p hF c d X z -
        (y - z) =
      skewAdjointPadicCayleyTranslatedSourceOverlapTransitionReverseEndomorphism
            F p hF c d X
            (skewAdjointPadicCayleyTranslatedSourceOverlapAmbientMeasurableTransition
                p n F hF c d y -
              skewAdjointPadicCayleyTranslatedSourceOverlapAmbientMeasurableTransition
                p n F hF c d z) -
          (y - z) := by
  simp only [
    skewAdjointPadicCayleyTranslatedSourceOverlapDerivativeNormalizedTransition,
    map_sub]
  congr 1
  abel

/-- A translated uniform coordinate ball is definitionally the translated
coset of its zero-centered coordinate-ball additive subgroup. -/
theorem skewAdjointPadicTranslatedUniformCoordinateBall_eq_translatedCoset
    (F : Matrix (Fin n) (Fin n) ℚ) (p k : ℕ) [Fact (Nat.Prime p)]
    (x : (skewAdjointMatricesLieSubalgebra
      (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule) :
    Matrix.skewAdjointPadicTranslatedUniformCoordinateBall F p k x =
      (Matrix.skewAdjointPadicUniformCoordinateBallAddSubgroup F p k).translatedCoset
        x := by
  ext y
  rw [
    Matrix.mem_skewAdjointPadicTranslatedUniformCoordinateBall_iff_mem_addSubgroup,
    AddSubgroup.mem_translatedCoset_iff]

/-- A strict two-point error bound and lattice absorption give exact
transport of a translated coordinate ball. -/
theorem skewAdjointPadicTranslatedUniformCoordinateBall_image_eq_and_injOn
    (F : Matrix (Fin n) (Fin n) ℚ) (p k : ℕ) [Fact (Nat.Prime p)]
    (x : (skewAdjointMatricesLieSubalgebra
      (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule)
    (N : (skewAdjointMatricesLieSubalgebra
      (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule →
      (skewAdjointMatricesLieSubalgebra (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule)
    {q : ℝ≥0} (hq : q < 1)
    (hcongr : ∀ y ∈ Matrix.skewAdjointPadicTranslatedUniformCoordinateBall F p k x,
      ∀ z ∈ Matrix.skewAdjointPadicTranslatedUniformCoordinateBall F p k x,
        N y - N z - (y - z) ∈ Matrix.skewAdjointPadicUniformCoordinateBallAddSubgroup F p k)
    (hnorm : ∀ y ∈ Matrix.skewAdjointPadicTranslatedUniformCoordinateBall F p k x,
      ∀ z ∈ Matrix.skewAdjointPadicTranslatedUniformCoordinateBall F p k x,
        ‖N y - N z - (y - z)‖ ≤ (q : ℝ) * ‖y - z‖) :
    N '' Matrix.skewAdjointPadicTranslatedUniformCoordinateBall F p k x =
      Matrix.skewAdjointPadicTranslatedUniformCoordinateBall F p k (N x) ∧
      Set.InjOn N (Matrix.skewAdjointPadicTranslatedUniformCoordinateBall F p k x) := by
  let L := Matrix.skewAdjointPadicUniformCoordinateBallAddSubgroup F p k
  have hL : IsClosed (L : Set (skewAdjointMatricesLieSubalgebra
      (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule) := by
    simpa only [L, Matrix.skewAdjointPadicUniformCoordinateBallAddSubgroup_coe] using
      (Matrix.isClopen_skewAdjointPadicUniformCoordinateBall F p k).1
  letI uniformAdd : IsUniformAddGroup (skewAdjointMatricesLieSubalgebra
      (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule :=
    SeminormedAddCommGroup.to_isUniformAddGroup
  letI : IsBoundedSMul ℚ_[p] (skewAdjointMatricesLieSubalgebra
      (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule :=
    NormedSpace.toIsBoundedSMul
  let scalarContinuous : ContinuousSMul ℚ_[p] (skewAdjointMatricesLieSubalgebra
      (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule :=
    NormedSpace.toIsBoundedSMul.continuousSMul
  let complete : CompleteSpace (skewAdjointMatricesLieSubalgebra
      (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule :=
    @FiniteDimensional.complete ℚ_[p] (skewAdjointMatricesLieSubalgebra
      (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule _ _ _ _ _ uniformAdd _ scalarContinuous _
  rw [skewAdjointPadicTranslatedUniformCoordinateBall_eq_translatedCoset F p k x]
    at hcongr hnorm ⊢
  rw [skewAdjointPadicTranslatedUniformCoordinateBall_eq_translatedCoset F p k (N x)]
  exact @AddSubgroup.image_translatedCoset_eq_translatedCoset_apply_and_injOn
    (skewAdjointMatricesLieSubalgebra (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule
    _ _ complete L x hL N q hq hcongr hnorm

/-- At every exact overlap point, the derivative-normalized transition is a
bijection of one selected coordinate ball onto itself.  The ball lies in the
overlap and has constant reciprocal Jacobian density. -/
theorem
    exists_skewAdjointPadicTranslatedUniformCoordinateBall_derivativeNormalizedTransition_bijective
    (F : Matrix (Fin n) (Fin n) ℚ) (p : ℕ) [Fact (Nat.Prime p)]
    (hF : F.det ≠ 0)
    (c d : specialFormPreservingMatrixSubgroup
      (F.map (algebraMap ℚ ℚ_[p])))
    (X : skewAdjointPadicCayleyTranslatedSourceOverlap F p hF c d) :
    ∃ q : ℝ≥0, q < 1 ∧ ∃ k,
      Matrix.skewAdjointPadicTranslatedUniformCoordinateBall F p k
          (skewAdjointPadicCayleyTranslatedSourceOverlapAmbientInclusion
            p n F hF c d X) ⊆
        skewAdjointPadicCayleyTranslatedSourceOverlapAmbientSet
          p n F hF c d ∧
      (∀ y ∈
          Matrix.skewAdjointPadicTranslatedUniformCoordinateBall F p k
            (skewAdjointPadicCayleyTranslatedSourceOverlapAmbientInclusion
              p n F hF c d X),
        skewAdjointPadicCayleyTranslatedSourceOverlapAmbientTransitionJacobianInverse
              p n F hF c d y =
          skewAdjointPadicCayleyTranslatedSourceOverlapAmbientTransitionJacobianInverse
              p n F hF c d
              (skewAdjointPadicCayleyTranslatedSourceOverlapAmbientInclusion
                p n F hF c d X)) ∧
      skewAdjointPadicCayleyTranslatedSourceOverlapDerivativeNormalizedTransition
          F p hF c d X ''
          Matrix.skewAdjointPadicTranslatedUniformCoordinateBall F p k
            (skewAdjointPadicCayleyTranslatedSourceOverlapAmbientInclusion
              p n F hF c d X) =
        Matrix.skewAdjointPadicTranslatedUniformCoordinateBall F p k
          (skewAdjointPadicCayleyTranslatedSourceOverlapAmbientInclusion
            p n F hF c d X) ∧
      Set.InjOn
        (skewAdjointPadicCayleyTranslatedSourceOverlapDerivativeNormalizedTransition
          F p hF c d X)
        (Matrix.skewAdjointPadicTranslatedUniformCoordinateBall F p k
          (skewAdjointPadicCayleyTranslatedSourceOverlapAmbientInclusion
            p n F hF c d X)) := by
  obtain ⟨q, hq, k, hkU, hkconst, hknorm, hkmem⟩ :=
    exists_skewAdjointPadicTranslatedUniformCoordinateBall_reverse_contraction_and_error_mem
      F p hF c d X
  let x :=
    skewAdjointPadicCayleyTranslatedSourceOverlapAmbientInclusion
      p n F hF c d X
  let N :=
    skewAdjointPadicCayleyTranslatedSourceOverlapDerivativeNormalizedTransition
      F p hF c d X
  have hNx : N x = x :=
    skewAdjointPadicCayleyTranslatedSourceOverlapDerivativeNormalizedTransition_center
      F p hF c d X
  have hinvert :=
    skewAdjointPadicTranslatedUniformCoordinateBall_image_eq_and_injOn
      F p k x N hq
      (fun y hy z hz ↦ by
        simpa only [N,
          skewAdjointPadicCayleyTranslatedSourceOverlapDerivativeNormalizedTransition_sub_sub]
          using hkmem y hy z hz)
      (fun y hy z hz ↦ by
        simpa only [N,
          skewAdjointPadicCayleyTranslatedSourceOverlapDerivativeNormalizedTransition_sub_sub]
          using hknorm y hy z hz)
  rw [hNx] at hinvert
  exact ⟨q, hq, k, hkU, hkconst, hinvert⟩

end PositiveDefiniteIntegralLattice
