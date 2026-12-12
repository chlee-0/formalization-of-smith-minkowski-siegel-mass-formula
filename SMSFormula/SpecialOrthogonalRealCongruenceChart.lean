import SMSFormula.SpecialOrthogonalRealCongruence

/-!
# Transported real charts under rational congruence

For `F' = Wᵀ F W`, this module transports the fixed identity chart of
`SO(F)(ℝ)` through the continuous group conjugation and tangent congruence
equivalences. The resulting exact source and target are open, and the
transported chart has explicit forward and inverse formulas.

The transported chart is kept separate from the identity chart chosen
independently for `F'`. No equality of those chart domains is asserted.
-/

noncomputable section

open MeasureTheory
open scoped Matrix Matrix.Norms.Operator NNReal ENNReal

namespace PositiveDefiniteIntegralLattice

variable {n : ℕ}

private def homeomorphInversePreimage
    {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (e : α ≃ₜ β) (s : Set α) :
    s ≃ₜ (e.symm ⁻¹' s) where
  toFun x := ⟨e x.1, by
    change e.symm (e x.1) ∈ s
    rw [e.symm_apply_apply]
    exact x.2⟩
  invFun y := ⟨e.symm y.1, y.2⟩
  left_inv x := by
    apply Subtype.ext
    exact e.symm_apply_apply x.1
  right_inv y := by
    apply Subtype.ext
    exact e.apply_symm_apply y.1
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact e.continuous.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact e.symm.continuous.comp continuous_subtype_val

private theorem map_withDensity_homeomorph
    {α β : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [BorelSpace α] [TopologicalSpace β] [MeasurableSpace β]
    [BorelSpace β] (e : α ≃ₜ β) (μ : Measure α)
    (f : α → ℝ≥0∞) (hf : Measurable f) :
    Measure.map e (μ.withDensity f) =
      (Measure.map e μ).withDensity (fun y ↦ f (e.symm y)) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs,
    withDensity_apply _ (hs.preimage e.measurable),
    withDensity_apply _ hs]
  change
    (∫⁻ x in e ⁻¹' s, f x ∂μ) =
      ∫⁻ y in s, (f ∘ e.symm) y ∂Measure.map e μ
  rw [setLIntegral_map hs (hf.comp e.symm.measurable) e.measurable]
  simp

local instance realCongruenceChartGroupMeasurableSpace
    (F : Matrix (Fin n) (Fin n) ℚ) :
    MeasurableSpace
      (specialFormPreservingMatrixSubgroup
        (F.map (algebraMap ℚ ℝ))) :=
  borel _

local instance realCongruenceChartGroupBorelSpace
    (F : Matrix (Fin n) (Fin n) ℚ) :
    BorelSpace
      (specialFormPreservingMatrixSubgroup
        (F.map (algebraMap ℚ ℝ))) :=
  ⟨rfl⟩

local instance realCongruenceChartTangentMeasurableSpace
    (F : Matrix (Fin n) (Fin n) ℚ) :
    MeasurableSpace
      (skewAdjointMatricesLieSubalgebra
        (F.map (algebraMap ℚ ℝ))).toSubmodule :=
  borel _

local instance realCongruenceChartTangentBorelSpace
    (F : Matrix (Fin n) (Fin n) ℚ) :
    BorelSpace
      (skewAdjointMatricesLieSubalgebra
        (F.map (algebraMap ℚ ℝ))).toSubmodule :=
  ⟨rfl⟩

/-- The image of the source identity-chart domain, expressed as an exact
preimage under inverse group congruence. -/
def specialFormPreservingSmoothRealCongruenceChartSourceSet
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (W : GL (Fin n) ℚ) :
    Set (specialFormPreservingMatrixSubgroup
      ((Matrix.skewAdjointCongruenceForm F W).map (algebraMap ℚ ℝ))) :=
  (specialFormPreservingRealCongruenceContinuousMulEquiv F W).symm ⁻¹'
    (specialFormPreservingSmoothRealIdentityChart F hF hdet).source

/-- The image of the source identity-chart target, expressed as an exact
preimage under inverse tangent congruence. -/
def specialFormPreservingSmoothRealCongruenceChartTargetSet
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (W : GL (Fin n) ℚ) :
    Set (skewAdjointMatricesLieSubalgebra
      ((Matrix.skewAdjointCongruenceForm F W).map
        (algebraMap ℚ ℝ))).toSubmodule :=
  (Matrix.skewAdjointRealCongruenceContinuousLinearEquiv F W).symm ⁻¹'
    (specialFormPreservingSmoothRealIdentityChart F hF hdet).target

/-- The exact transported source subtype. -/
abbrev specialFormPreservingSmoothRealCongruenceChartSource
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (W : GL (Fin n) ℚ) :=
  specialFormPreservingSmoothRealCongruenceChartSourceSet F hF hdet W

/-- The exact transported target subtype. -/
abbrev specialFormPreservingSmoothRealCongruenceChartTarget
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (W : GL (Fin n) ℚ) :=
  specialFormPreservingSmoothRealCongruenceChartTargetSet F hF hdet W

/-- Restriction of group congruence to the exact transported chart source. -/
def specialFormPreservingSmoothRealCongruenceChartSourceHomeomorph
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (W : GL (Fin n) ℚ) :
    (specialFormPreservingSmoothRealIdentityChart F hF hdet).source ≃ₜ
      specialFormPreservingSmoothRealCongruenceChartSource F hF hdet W :=
  homeomorphInversePreimage
    (specialFormPreservingRealCongruenceContinuousMulEquiv F W).toHomeomorph
    (specialFormPreservingSmoothRealIdentityChart F hF hdet).source

/-- Restriction of tangent congruence to the exact transported chart target. -/
def specialFormPreservingSmoothRealCongruenceChartTargetHomeomorph
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (W : GL (Fin n) ℚ) :
    (specialFormPreservingSmoothRealIdentityChart F hF hdet).target ≃ₜ
      specialFormPreservingSmoothRealCongruenceChartTarget F hF hdet W :=
  homeomorphInversePreimage
    (Matrix.skewAdjointRealCongruenceContinuousLinearEquiv F W).toHomeomorph
    (specialFormPreservingSmoothRealIdentityChart F hF hdet).target

@[simp]
theorem coe_specialFormPreservingSmoothRealCongruenceChartSourceHomeomorph_apply
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (W : GL (Fin n) ℚ)
    (x : (specialFormPreservingSmoothRealIdentityChart F hF hdet).source) :
    (specialFormPreservingSmoothRealCongruenceChartSourceHomeomorph
      F hF hdet W x).1 =
      specialFormPreservingRealCongruenceContinuousMulEquiv F W x.1 :=
  rfl

@[simp]
theorem coe_specialFormPreservingSmoothRealCongruenceChartSourceHomeomorph_symm_apply
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (W : GL (Fin n) ℚ)
    (x : specialFormPreservingSmoothRealCongruenceChartSource
      F hF hdet W) :
    ((specialFormPreservingSmoothRealCongruenceChartSourceHomeomorph
      F hF hdet W).symm x).1 =
      (specialFormPreservingRealCongruenceContinuousMulEquiv F W).symm x.1 :=
  rfl

@[simp]
theorem coe_specialFormPreservingSmoothRealCongruenceChartTargetHomeomorph_apply
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (W : GL (Fin n) ℚ)
    (x : (specialFormPreservingSmoothRealIdentityChart F hF hdet).target) :
    (specialFormPreservingSmoothRealCongruenceChartTargetHomeomorph
      F hF hdet W x).1 =
      Matrix.skewAdjointRealCongruenceContinuousLinearEquiv F W x.1 :=
  rfl

@[simp]
theorem coe_specialFormPreservingSmoothRealCongruenceChartTargetHomeomorph_symm_apply
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (W : GL (Fin n) ℚ)
    (x : specialFormPreservingSmoothRealCongruenceChartTarget
      F hF hdet W) :
    ((specialFormPreservingSmoothRealCongruenceChartTargetHomeomorph
      F hF hdet W).symm x).1 =
      (Matrix.skewAdjointRealCongruenceContinuousLinearEquiv F W).symm x.1 :=
  rfl

/-- The exact transported cross-form chart. -/
def specialFormPreservingSmoothRealCongruenceChartHomeomorph
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (W : GL (Fin n) ℚ) :
    specialFormPreservingSmoothRealCongruenceChartSource F hF hdet W ≃ₜ
      specialFormPreservingSmoothRealCongruenceChartTarget F hF hdet W :=
  (specialFormPreservingSmoothRealCongruenceChartSourceHomeomorph
      F hF hdet W).symm.trans
    ((specialFormPreservingSmoothRealIdentityChart
      F hF hdet).toHomeomorphSourceTarget.trans
      (specialFormPreservingSmoothRealCongruenceChartTargetHomeomorph
        F hF hdet W))

/-- The inverse transported chart is inverse tangent congruence, followed by
the source inverse chart and group congruence. -/
theorem coe_specialFormPreservingSmoothRealCongruenceChartHomeomorph_symm_apply
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (W : GL (Fin n) ℚ)
    (y : specialFormPreservingSmoothRealCongruenceChartTarget F hF hdet W) :
    ((specialFormPreservingSmoothRealCongruenceChartHomeomorph
      F hF hdet W).symm y).1 =
      specialFormPreservingRealCongruenceContinuousMulEquiv F W
        ((specialFormPreservingSmoothRealIdentityChart F hF hdet).symm
          ((Matrix.skewAdjointRealCongruenceContinuousLinearEquiv
            F W).symm y.1)) := by
  rfl

end PositiveDefiniteIntegralLattice
