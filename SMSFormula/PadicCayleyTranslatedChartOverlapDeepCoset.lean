import SMSFormula.PadicCayleyTranslatedChartOverlapLocalInversion

/-!
# Deeper coordinate-coset transport for a p-adic overlap

On one selected source coordinate ball, the derivative-normalized overlap
transition has a strict two-point identity error.  The scale-uniform
coordinate-lattice absorption theorem applies that same norm estimate at every
deeper coordinate level.

After recentering at an arbitrary point of the selected ball, the generic
closed-coset contraction theorem therefore proves exact transport of every
deeper coordinate coset:

`N_X '' ball l y = ball l (N_X y)`.

This module proves no Haar invariance, equality on a generating family, or
nonlinear measure pushforward.
-/

noncomputable section

open scoped Matrix Matrix.Norms.Operator Topology NNReal ENNReal

namespace PositiveDefiniteIntegralLattice

open Matrix

variable {n : ℕ}

/-- At every exact overlap point, one selected coordinate ball supports exact
transport of every deeper coordinate coset by the derivative-normalized
transition.  The common contraction coefficient, overlap containment,
constant reciprocal density, and two-point norm estimate are also recorded. -/
theorem
    exists_skewAdjointPadicTranslatedUniformCoordinateBall_derivativeNormalizedTransition_deeper_cosets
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
          ‖skewAdjointPadicCayleyTranslatedSourceOverlapDerivativeNormalizedTransition
                F p hF c d X y -
              skewAdjointPadicCayleyTranslatedSourceOverlapDerivativeNormalizedTransition
                F p hF c d X z -
              (y - z)‖ ≤
            (q : ℝ) * ‖y - z‖) ∧
      ∀ l, k ≤ l →
        ∀ y ∈
          Matrix.skewAdjointPadicTranslatedUniformCoordinateBall F p k
            (skewAdjointPadicCayleyTranslatedSourceOverlapAmbientInclusion
              p n F hF c d X),
          Matrix.skewAdjointPadicTranslatedUniformCoordinateBall F p l y ⊆
              Matrix.skewAdjointPadicTranslatedUniformCoordinateBall F p k
                (skewAdjointPadicCayleyTranslatedSourceOverlapAmbientInclusion
                  p n F hF c d X) ∧
            skewAdjointPadicCayleyTranslatedSourceOverlapDerivativeNormalizedTransition
                F p hF c d X ''
                Matrix.skewAdjointPadicTranslatedUniformCoordinateBall F p l y =
              Matrix.skewAdjointPadicTranslatedUniformCoordinateBall F p l
                (skewAdjointPadicCayleyTranslatedSourceOverlapDerivativeNormalizedTransition
                  F p hF c d X y) ∧
            Set.InjOn
              (skewAdjointPadicCayleyTranslatedSourceOverlapDerivativeNormalizedTransition
                F p hF c d X)
              (Matrix.skewAdjointPadicTranslatedUniformCoordinateBall F p l y) := by
  obtain ⟨q₀, hq₀, habsorb⟩ :=
    Matrix.exists_skewAdjointPadicUniformCoordinateBall_norm_absorption F p
  obtain ⟨qReal, hqReal, hqReal_lt⟩ := exists_between (lt_min hq₀ zero_lt_one)
  let q : ℝ≥0 := ⟨qReal, hqReal.le⟩
  have hq : q < 1 := by
    exact_mod_cast hqReal_lt.trans_le (min_le_right q₀ 1)
  have hq_le_q₀ : (q : ℝ) ≤ q₀ :=
    hqReal_lt.le.trans (min_le_left q₀ 1)
  obtain ⟨k, hkU, hkconst, hknormRaw⟩ :=
    exists_skewAdjointPadicTranslatedUniformCoordinateBall_subset_ambientOverlap_const_jacobianInverse_reverse_contraction
      F p hF c d X hqReal
  let x :=
    skewAdjointPadicCayleyTranslatedSourceOverlapAmbientInclusion
      p n F hF c d X
  let N :=
    skewAdjointPadicCayleyTranslatedSourceOverlapDerivativeNormalizedTransition
      F p hF c d X
  have hNnorm :
      ∀ y ∈ Matrix.skewAdjointPadicTranslatedUniformCoordinateBall F p k x,
        ∀ z ∈ Matrix.skewAdjointPadicTranslatedUniformCoordinateBall F p k x,
          ‖N y - N z - (y - z)‖ ≤ (q : ℝ) * ‖y - z‖ := by
    intro y hy z hz
    simpa only [N,
      skewAdjointPadicCayleyTranslatedSourceOverlapDerivativeNormalizedTransition_sub_sub]
      using hknormRaw y hy z hz
  refine ⟨q, hq, k, hkU, hkconst, hNnorm, ?_⟩
  intro l hkl y hy
  have hsubset :
      Matrix.skewAdjointPadicTranslatedUniformCoordinateBall F p l y ⊆
        Matrix.skewAdjointPadicTranslatedUniformCoordinateBall F p k x :=
    Matrix.skewAdjointPadicTranslatedUniformCoordinateBall_subset_of_le_of_mem
      F p hkl hy
  refine ⟨hsubset, skewAdjointPadicTranslatedUniformCoordinateBall_image_eq_and_injOn
    F p l y N hq ?_ (fun z hz w hw ↦ hNnorm z (hsubset hz) w (hsubset hw))⟩
  intro z hz w hw
  have hzw := Matrix.sub_mem_skewAdjointPadicUniformCoordinateBall_of_mem_translated
    F p l y z w hz hw
  have herrNorm :=
    (hNnorm z (hsubset hz) w (hsubset hw)).trans
      (mul_le_mul_of_nonneg_right hq_le_q₀ (norm_nonneg (z - w)))
  have herr := habsorb l (z - w) (N z - N w - (z - w)) hzw herrNorm
  rwa [← Matrix.skewAdjointPadicUniformCoordinateBallAddSubgroup_coe] at herr

end PositiveDefiniteIntegralLattice
