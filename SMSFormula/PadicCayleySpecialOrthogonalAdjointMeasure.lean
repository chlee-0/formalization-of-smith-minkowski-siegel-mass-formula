import SMSFormula.PadicCayleySpecialOrthogonalAdjoint
import SMSFormula.MeasureMapTransport

/-!
# Adjoint invariance of the p-adic Cayley source measures

The p-adic special-orthogonal adjoint homeomorphism preserves both the
coordinate Haar measure on the exact Cayley source and its reciprocal-Jacobian
differential measure.  The coordinate statement is obtained by embedding the
source into the ambient skew-adjoint space and using the determinant-one
linear transport theorem.  The differential statement then follows from the
pointwise density identity.

No target chart or global group measure is used here.
-/

noncomputable section

open MeasureTheory
open scoped Matrix Matrix.Norms.Operator NNReal ENNReal Topology

namespace Matrix

open PositiveDefiniteIntegralLattice

variable (p : ℕ) [Fact (Nat.Prime p)] (n : ℕ)

local instance padicCayleyAdjointMeasureMeasurableSpace
    (F : Matrix (Fin n) (Fin n) ℚ) :
    MeasurableSpace
      (skewAdjointMatricesLieSubalgebra
        (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule :=
  borel _

local instance padicCayleyAdjointMeasureBorelSpace
    (F : Matrix (Fin n) (Fin n) ℚ) :
    BorelSpace
      (skewAdjointMatricesLieSubalgebra
        (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule :=
  ⟨rfl⟩

/-- The exact source-subtype coordinate measure is preserved by the
restricted special-orthogonal adjoint homeomorphism. -/
theorem
    map_skewAdjointPadicCayleySourceCoordinateSubtypeMeasure_specialOrthogonalAdjoint
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (g : specialFormPreservingMatrixSubgroup
      (F.map (algebraMap ℚ ℚ_[p]))) :
    Measure.map
        (skewAdjointPadicCayleySourceSpecialOrthogonalAdjointHomeomorph
          p n F hF hdet g)
        (skewAdjointPadicCayleySourceCoordinateSubtypeMeasure p n F) =
      skewAdjointPadicCayleySourceCoordinateSubtypeMeasure p n F := by
  let A := (skewAdjointPadicSpecialOrthogonalAdjointContinuousLinearEquiv
    p n F hF hdet g).toHomeomorph.toMeasurableEquiv
  let e := (skewAdjointPadicCayleySourceSpecialOrthogonalAdjointHomeomorph
    p n F hF hdet g).toMeasurableEquiv
  let i := MeasurableEmbedding.subtype_coe (isOpen_skewAdjointPadicCayleySource F p).measurableSet
  change Measure.map e (Measure.comap Subtype.val (skewAdjointPadicCoordinateMeasure F p)) =
    Measure.comap Subtype.val (skewAdjointPadicCoordinateMeasure F p)
  rw [map_comap_eq_comap_map_of_measurableEquiv e A i i (fun _ => rfl)]
  change Measure.comap Subtype.val (Measure.map
    (skewAdjointPadicSpecialOrthogonalAdjointContinuousLinearEquiv p n F hF hdet g)
    (skewAdjointPadicCoordinateMeasure F p)) = _
  rw [map_skewAdjointPadicCoordinateMeasure_specialOrthogonalAdjoint]

/-- The reciprocal-Jacobian differential measure on the exact p-adic Cayley
source is preserved by special-orthogonal adjoint conjugation. -/
theorem
    map_skewAdjointPadicCayleySourceDifferentialSubtypeMeasure_specialOrthogonalAdjoint
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (g : specialFormPreservingMatrixSubgroup
      (F.map (algebraMap ℚ ℚ_[p]))) :
    Measure.map
        (skewAdjointPadicCayleySourceSpecialOrthogonalAdjointHomeomorph
          p n F hF hdet g)
        (skewAdjointPadicCayleySourceDifferentialSubtypeMeasure p n F) =
      skewAdjointPadicCayleySourceDifferentialSubtypeMeasure p n F := by
  let e := skewAdjointPadicCayleySourceSpecialOrthogonalAdjointHomeomorph
    p n F hF hdet g
  let μ := skewAdjointPadicCayleySourceCoordinateSubtypeMeasure p n F
  let d := skewAdjointPadicCayleySourceDifferentialDensityENNReal p n F
  have hd : Measurable d :=
    measurable_skewAdjointPadicCayleySourceDifferentialDensityENNReal p n F
  have hfun : d = d ∘ e := by
    funext X
    exact
      (skewAdjointPadicCayleySourceDifferentialDensityENNReal_adjoint
        p n F hF hdet g X).symm
  change Measure.map e (μ.withDensity d) = μ.withDensity d
  conv_lhs => rw [hfun]
  rw [map_withDensity_comp_of_measurable e μ d e.continuous.measurable hd,
    map_skewAdjointPadicCayleySourceCoordinateSubtypeMeasure_specialOrthogonalAdjoint
      p n F hF hdet g]

end Matrix
