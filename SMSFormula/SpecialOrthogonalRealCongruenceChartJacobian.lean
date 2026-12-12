import SMSFormula.SpecialOrthogonalRealCongruenceChartDifferential

/-!
# Jacobian of the real congruence-chart transition

For `F' = Wᵀ F W`, the cross-form transition has derivatives on two
equal-dimensional skew-adjoint tangent carriers.  Conjugating the target
derivative by the tangent congruence gives the fixed-source derivative.  This
module takes determinants only after those composites are endomorphisms; the
intermediate matrix-valued derivatives carry no determinants.

The explicit basis-comparison scalar of tangent congruence cancels from this
transition Jacobian by `LinearMap.det_conj`.  It remains present in the
separate coordinate-measure transport theorem.
-/

noncomputable section

open scoped Matrix Matrix.Norms.Operator ContDiff

namespace PositiveDefiniteIntegralLattice

variable {n : ℕ}

/-- Determinant of the fixed-source derivative of the cross-form chart
transition. -/
def specialFormPreservingSmoothRealCongruenceChartSourceTransitionDeterminant
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (W : GL (Fin n) ℚ)
    (x : (skewAdjointMatricesLieSubalgebra
      (F.map (algebraMap ℚ ℝ))).toSubmodule) : ℝ :=
  LinearMap.det
    (specialFormPreservingSmoothRealCongruenceChartSourceTransitionDerivative
      F hF hdet W x).toLinearMap

private theorem det_skewAdjointRealCongruence_conj
    (F : Matrix (Fin n) (Fin n) ℚ) (W : GL (Fin n) ℚ)
    (D : (skewAdjointMatricesLieSubalgebra
        ((Matrix.skewAdjointCongruenceForm F W).map
          (algebraMap ℚ ℝ))).toSubmodule →L[ℝ]
      (skewAdjointMatricesLieSubalgebra
        ((Matrix.skewAdjointCongruenceForm F W).map
          (algebraMap ℚ ℝ))).toSubmodule) :
    LinearMap.det
      ((Matrix.skewAdjointRealCongruenceContinuousLinearEquiv
          F W).symm.toContinuousLinearMap.comp
        (D.comp (Matrix.skewAdjointRealCongruenceContinuousLinearEquiv
          F W).toContinuousLinearMap)).toLinearMap =
      LinearMap.det D.toLinearMap := by
  rw [← ContinuousLinearMap.comp_assoc]
  simpa only [ContinuousLinearMap.comp_assoc] using
    LinearMap.det_conj D.toLinearMap
      (Matrix.skewAdjointRealCongruenceContinuousLinearEquiv
        F W).symm.toLinearEquiv

/-- Absolute Jacobian of the fixed-source cross-form transition. -/
def specialFormPreservingSmoothRealCongruenceChartSourceTransitionJacobian
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (W : GL (Fin n) ℚ)
    (x : (skewAdjointMatricesLieSubalgebra
      (F.map (algebraMap ℚ ℝ))).toSubmodule) : ℝ :=
  |specialFormPreservingSmoothRealCongruenceChartSourceTransitionDeterminant
    F hF hdet W x|

/-- On the source chart target, the transition Jacobian is the absolute
determinant of the Frechet derivative. -/
theorem specialFormPreservingSmoothRealCongruenceChartSourceTransitionJacobian_eq_fderiv
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (W : GL (Fin n) ℚ)
    (x : (skewAdjointMatricesLieSubalgebra
      (F.map (algebraMap ℚ ℝ))).toSubmodule)
    (hx : x ∈
      specialFormPreservingSmoothRealCongruenceChartSourceTransitionSmoothSet
        F hF hdet) :
    specialFormPreservingSmoothRealCongruenceChartSourceTransitionJacobian
        F hF hdet W x =
      |LinearMap.det
        (fderiv ℝ
          (specialFormPreservingSmoothRealCongruenceChartSourceTransition
            F hF hdet W) x).toLinearMap| := by
  rw [specialFormPreservingSmoothRealCongruenceChartSourceTransitionJacobian,
    specialFormPreservingSmoothRealCongruenceChartSourceTransitionDeterminant,
    fderiv_specialFormPreservingSmoothRealCongruenceChartSourceTransition
      F hF hdet W x hx]

private theorem fderiv_openPartialHomeomorph_symm_trans_self
    {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    (A : OpenPartialHomeomorph X E) (y : E) (hy : y ∈ A.target) :
    fderiv ℝ (A.symm.trans A) y = ContinuousLinearMap.id ℝ E := by
  have hsource : y ∈ (A.symm.trans A).source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hy, A.symm.map_source hy⟩
  have heq : (A.symm.trans A : E → E) =ᶠ[nhds y] id := by
    filter_upwards [(A.symm.trans A).open_source.mem_nhds hsource] with z hz
    rw [OpenPartialHomeomorph.trans_source] at hz
    change A (A.symm z) = z
    exact A.right_inv hz.1
  rw [heq.fderiv_eq, fderiv_id]

/-- Zero belongs to the exact target of the real identity chart. -/
theorem zero_mem_specialFormPreservingSmoothRealIdentityChart_target
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0) :
    (0 : (skewAdjointMatricesLieSubalgebra
      (F.map (algebraMap ℚ ℝ))).toSubmodule) ∈
      (specialFormPreservingSmoothRealIdentityChart F hF hdet).target := by
  rw [specialFormPreservingSmoothTranslatedSkewAdjointOpenPartialHomeomorph_target]
  simpa only using
    Matrix.zero_mem_specialOrthogonalSmoothIdentitySkewAdjointNeighborhood
      (F.map (algebraMap ℚ ℝ)) (hF.map _)
      (by
        intro hz
        apply hdet
        exact (algebraMap ℚ ℝ).injective
          (by simpa only [map_zero] using
            (RingHom.map_det (algebraMap ℚ ℝ) F).trans hz))
      (by norm_num)

/-- The inverse real identity chart sends its central coordinate to the group
identity. -/
@[simp]
theorem specialFormPreservingSmoothRealIdentityChart_symm_zero
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0) :
    (specialFormPreservingSmoothRealIdentityChart F hF hdet).symm
      (0 : (skewAdjointMatricesLieSubalgebra
        (F.map (algebraMap ℚ ℝ))).toSubmodule) = 1 := by
  ext i j
  have hcoe :=
    coe_specialFormPreservingSmoothRealIdentityChart_symm_eq_inverseCoordinateMatrix
      F hF hdet 0
        (zero_mem_specialFormPreservingSmoothRealIdentityChart_target
          F hF hdet)
  change
    ((specialFormPreservingSmoothRealIdentityChart F hF hdet).symm
      (0 : (skewAdjointMatricesLieSubalgebra
        (F.map (algebraMap ℚ ℝ))).toSubmodule)).1.1.1 i j =
        (1 : Matrix (Fin n) (Fin n) ℝ) i j
  simpa only [specialFormPreservingSmoothRealInverseCoordinateMatrix_zero] using
    congrFun (congrFun hcoe i) j

/-- The invariant differential density in the real identity chart is normalized
to one at its central coordinate. -/
@[simp]
theorem specialFormPreservingSmoothRealIdentityChartCoordinateDensityENNReal_zero
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0) :
    specialFormPreservingSmoothRealChartCoordinateDensityENNReal
        F hF hdet 1
        ⟨0, zero_mem_specialFormPreservingSmoothRealIdentityChart_target
          F hF hdet⟩ =
      1 := by
  rw [specialFormPreservingSmoothRealChartCoordinateDensityENNReal,
    specialFormPreservingSmoothRealChartCoordinateDensity_eq,
    specialFormPreservingSmoothRealIdentityChart_symm_zero]
  let A := specialFormPreservingSmoothRealIdentityChart F hF hdet
  change ENNReal.ofReal |(fderiv ℝ (A.symm.trans A) 0).det| = 1
  have hderiv : fderiv ℝ (A.symm.trans A) 0 =
      ContinuousLinearMap.id ℝ
        ((skewAdjointMatricesLieSubalgebra
          (F.map (algebraMap ℚ ℝ))).toSubmodule) :=
    fderiv_openPartialHomeomorph_symm_trans_self A 0
      (zero_mem_specialFormPreservingSmoothRealIdentityChart_target
        F hF hdet)
  have hdetid :
      (ContinuousLinearMap.id ℝ
        ((skewAdjointMatricesLieSubalgebra
          (F.map (algebraMap ℚ ℝ))).toSubmodule)).det = 1 :=
    LinearMap.det_id
  exact (congrArg
    (fun derivative :
      (skewAdjointMatricesLieSubalgebra
          (F.map (algebraMap ℚ ℝ))).toSubmodule →L[ℝ]
        (skewAdjointMatricesLieSubalgebra
          (F.map (algebraMap ℚ ℝ))).toSubmodule =>
      ENNReal.ofReal |derivative.det|) hderiv).trans
        (by rw [hdetid, abs_one, ENNReal.ofReal_one])

end PositiveDefiniteIntegralLattice
