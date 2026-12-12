import Mathlib.MeasureTheory.Constructions.Pi

/-! # Scaling finite product measures -/

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory.Measure

/-- The product of coordinate measures scaled by individual factors is the
product measure scaled by the product of those factors. -/
theorem pi_eq_prod_smul
    {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ ν : ∀ i, Measure (α i)) (c : ι → ℝ≥0∞)
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)]
    (h : ∀ i, μ i = c i • ν i) :
    Measure.pi μ = (∏ i, c i) • Measure.pi ν := by
  letI (i : ι) : SigmaFinite (μ i) := IsFiniteMeasure.toSigmaFinite _
  letI (i : ι) : SigmaFinite (ν i) := IsFiniteMeasure.toSigmaFinite _
  apply Measure.pi_eq
  intro s _
  rw [Measure.smul_apply, Measure.pi_pi]
  simp_rw [h, Measure.smul_apply, smul_eq_mul]
  exact Finset.prod_mul_distrib.symm

end MeasureTheory.Measure
