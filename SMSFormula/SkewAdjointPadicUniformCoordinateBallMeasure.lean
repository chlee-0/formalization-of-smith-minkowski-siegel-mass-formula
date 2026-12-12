import SMSFormula.SkewAdjointPadicMeasureDilation
import SMSFormula.SkewAdjointPadicCoordinateBallTopology

/-!
# Haar mass of uniform transported skew-adjoint coordinate balls

Uniform multiplication by `p ^ k` on the transported p-adic skew-adjoint
carrier has determinant `(p ^ k) ^ d`, where `d` is the fixed rational
skew-adjoint rank. The signed diagonal measure formula supplies the
pushforward factor for the uniform dilation. The volume-one coordinate
lattice then gives the exact mass `p ^ (-k d)` of its image. Additive
translation invariance gives this mass for every translated uniform
coordinate ball.

No orthogonal-group measure, stabilizer normalization, or reference Haar
comparison occurs here.
-/

noncomputable section

open MeasureTheory
open scoped Matrix Matrix.Norms.Operator NNReal ENNReal Topology

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local instance padicUniformCoordinateBallMeasureMeasurableSpace
    (F : Matrix ι ι ℚ) (p : ℕ) [Fact (Nat.Prime p)] :
    MeasurableSpace
      (skewAdjointMatricesLieSubalgebra
        (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule :=
  borel _

local instance padicUniformCoordinateBallMeasureBorelSpace
    (F : Matrix ι ι ℚ) (p : ℕ) [Fact (Nat.Prime p)] :
    BorelSpace
      (skewAdjointMatricesLieSubalgebra
        (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule :=
  ⟨rfl⟩

/-- Uniform multiplication by `p ^ k` pushes the fixed coordinate Haar
measure forward by the scalar `p ^ (k d)`. -/
theorem map_skewAdjointPadicCoordinateMeasure_uniformCoordinateDilation
    (F : Matrix ι ι ℚ) (p k : ℕ) [Fact (Nat.Prime p)] :
    Measure.map (skewAdjointPadicUniformCoordinateDilation F p k)
        (skewAdjointPadicCoordinateMeasure F p) =
      ((p : ℝ≥0) ^
        (k * Module.finrank ℚ (skewAdjointMatricesLieSubalgebra F))) •
        skewAdjointPadicCoordinateMeasure F p := by
  let z : Fin (Module.finrank ℚ (skewAdjointMatricesLieSubalgebra F)) → ℤ := fun _ ↦ k
  have heq : skewAdjointPadicUniformCoordinateDilation F p k =
      skewAdjointPadicSignedDiagonalDilation F p z := by
    apply ContinuousLinearEquiv.ext
    funext x
    apply (skewAdjointPadicCoordinateEquiv F p).injective
    funext i
    rw [skewAdjointPadicUniformCoordinateDilation_apply,
      skewAdjointPadicSignedDiagonalDilation_coordinate_apply, map_smul]
    simp [z]
  rw [heq]
  simpa [z, nsmul_eq_mul, mul_comm] using
    map_skewAdjointPadicCoordinateMeasure_signedDiagonalDilation F p z

/-- The level-`k` zero-centered uniform coordinate ball has mass
`p ^ (-k d)`. -/
theorem skewAdjointPadicCoordinateMeasure_uniformCoordinateBall
    (F : Matrix ι ι ℚ) (p k : ℕ) [Fact (Nat.Prime p)] :
    skewAdjointPadicCoordinateMeasure F p
        (skewAdjointPadicUniformCoordinateBall F p k) =
      ((p : ℝ≥0∞) ^
        (k * Module.finrank ℚ (skewAdjointMatricesLieSubalgebra F)))⁻¹ := by
  let μ := skewAdjointPadicCoordinateMeasure F p
  let A := skewAdjointPadicUniformCoordinateDilation F p k
  let C := skewAdjointPadicCoordinateLattice F p
  let B := skewAdjointPadicUniformCoordinateBall F p k
  let q : ℝ≥0 := (p : ℝ≥0) ^ (k * Module.finrank ℚ (skewAdjointMatricesLieSubalgebra F))
  have hmap : Measure.map A μ = q • μ :=
    map_skewAdjointPadicCoordinateMeasure_uniformCoordinateDilation F p k
  have hpre : A ⁻¹' B = (C : Set _) := A.toEquiv.preimage_image _
  have happly := congrArg (fun ν : Measure _ ↦ ν B) hmap
  change Measure.map A μ B = (q • μ) B at happly
  rw [Measure.map_apply A.continuous.measurable
      (isClopen_skewAdjointPadicUniformCoordinateBall F p k).2.measurableSet,
    hpre, Measure.smul_apply] at happly
  have hC : μ C = 1 := skewAdjointPadicCoordinateMeasure_lattice F p
  rw [hC] at happly
  exact ENNReal.eq_inv_of_mul_eq_one_left (by simpa [q, mul_comm] using happly.symm)

/-- Every translated level-`k` uniform coordinate ball has the same explicit
mass `p ^ (-k d)`. -/
theorem skewAdjointPadicCoordinateMeasure_translatedUniformCoordinateBall_explicit
    (F : Matrix ι ι ℚ) (p k : ℕ) [Fact (Nat.Prime p)]
    (x : (skewAdjointMatricesLieSubalgebra
      (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule) :
    skewAdjointPadicCoordinateMeasure F p
        (skewAdjointPadicTranslatedUniformCoordinateBall F p k x) =
      ((p : ℝ≥0∞) ^
        (k * Module.finrank ℚ (skewAdjointMatricesLieSubalgebra F)))⁻¹ := by
  rw [skewAdjointPadicCoordinateMeasure_translatedUniformCoordinateBall,
    skewAdjointPadicCoordinateMeasure_uniformCoordinateBall]

end Matrix
