import SMSFormula.SkewAdjointAlgebraicBaseChange
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix

/-!
# Base change for skew-adjoint matrices

The algebraic results are available through this module. The continuous
and coordinate determinant forms use the transported basis.
-/

noncomputable section

open scoped Matrix TensorProduct

namespace Matrix

variable {R Q K ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped Matrix.Norms.Operator

/-- The scalar-extended skew-adjoint determinant form as a continuous
alternating map over a complete nontrivially normed field. -/
def skewAdjointScalarExtensionContinuousDetForm
    [Field Q] [NontriviallyNormedField K] [CompleteSpace K] [Algebra Q K]
    (F : Matrix ι ι Q) :
    (skewAdjointMatricesLieSubalgebra (F.map (algebraMap Q K))).toSubmodule
      [⋀^Fin (Module.finrank Q (skewAdjointMatricesLieSubalgebra F))]→L[K] K := by
  let b : Module.Basis
      (Fin (Module.finrank Q (skewAdjointMatricesLieSubalgebra F))) K
      (skewAdjointMatricesLieSubalgebra
        (F.map (algebraMap Q K))).toSubmodule :=
    skewAdjointScalarExtensionFinBasis (K := K) F
  refine { skewAdjointScalarExtensionDetForm (K := K) F with cont := ?_ }
  have hmatrix : Continuous
      (fun v : Fin (Module.finrank Q (skewAdjointMatricesLieSubalgebra F)) →
          (skewAdjointMatricesLieSubalgebra
            (F.map (algebraMap Q K))).toSubmodule =>
        b.toMatrix v) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    simpa only [Module.Basis.toMatrix_apply] using
      (b.coord i).continuous_of_finiteDimensional.comp (continuous_apply j)
  simpa only [skewAdjointScalarExtensionDetForm, Module.Basis.det_apply, b] using
    hmatrix.matrix_det

@[simp]
theorem skewAdjointScalarExtensionContinuousDetForm_toAlternatingMap
    [Field Q] [NontriviallyNormedField K] [CompleteSpace K] [Algebra Q K]
    (F : Matrix ι ι Q) :
    (skewAdjointScalarExtensionContinuousDetForm (K := K) F).toAlternatingMap =
      skewAdjointScalarExtensionDetForm (K := K) F :=
  rfl

/-- The scalar-extended determinant form as a constant differential form on
the fixed skew-adjoint normed model. -/
def skewAdjointScalarExtensionCoordinateDetForm
    [Field Q] [NontriviallyNormedField K] [CompleteSpace K] [Algebra Q K]
    (F : Matrix ι ι Q) :
    (skewAdjointMatricesLieSubalgebra (F.map (algebraMap Q K))).toSubmodule →
      (skewAdjointMatricesLieSubalgebra (F.map (algebraMap Q K))).toSubmodule
        [⋀^Fin (Module.finrank Q (skewAdjointMatricesLieSubalgebra F))]→L[K] K :=
  fun _ ↦ skewAdjointScalarExtensionContinuousDetForm (K := K) F

@[simp]
theorem skewAdjointScalarExtensionCoordinateDetForm_apply
    [Field Q] [NontriviallyNormedField K] [CompleteSpace K] [Algebra Q K]
    (F : Matrix ι ι Q)
    (x : (skewAdjointMatricesLieSubalgebra
      (F.map (algebraMap Q K))).toSubmodule) :
    skewAdjointScalarExtensionCoordinateDetForm (K := K) F x =
      skewAdjointScalarExtensionContinuousDetForm (K := K) F :=
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem contDiff_skewAdjointScalarExtensionCoordinateDetForm
    [Field Q] [NontriviallyNormedField K] [CompleteSpace K] [Algebra Q K]
    (F : Matrix ι ι Q) :
    ContDiff K ⊤ (skewAdjointScalarExtensionCoordinateDetForm (K := K) F) :=
  contDiff_const

theorem skewAdjointScalarExtensionCoordinateDetForm_apply_finBasis
    [Field Q] [NontriviallyNormedField K] [CompleteSpace K] [Algebra Q K]
    (F : Matrix ι ι Q)
    (x : (skewAdjointMatricesLieSubalgebra
      (F.map (algebraMap Q K))).toSubmodule) :
    skewAdjointScalarExtensionCoordinateDetForm (K := K) F x
        (skewAdjointScalarExtensionFinBasis (K := K) F) = 1 := by
  let b : Module.Basis
      (Fin (Module.finrank Q (skewAdjointMatricesLieSubalgebra F))) K
      (skewAdjointMatricesLieSubalgebra
        (F.map (algebraMap Q K))).toSubmodule :=
    skewAdjointScalarExtensionFinBasis (K := K) F
  simpa only [skewAdjointScalarExtensionCoordinateDetForm,
    skewAdjointScalarExtensionContinuousDetForm,
    skewAdjointScalarExtensionDetForm, b] using b.det_self

set_option backward.isDefEq.respectTransparency false in
theorem extDeriv_skewAdjointScalarExtensionCoordinateDetForm
    [Field Q] [NontriviallyNormedField K] [CompleteSpace K] [Algebra Q K]
    (F : Matrix ι ι Q) :
    extDeriv (skewAdjointScalarExtensionCoordinateDetForm (K := K) F) = 0 := by
  funext x
  rw [extDeriv]
  have hfd : fderiv K
      (skewAdjointScalarExtensionCoordinateDetForm (K := K) F) x = 0 := by
    change fderiv K
      (fun _ : (skewAdjointMatricesLieSubalgebra
        (F.map (algebraMap Q K))).toSubmodule =>
          skewAdjointScalarExtensionContinuousDetForm (K := K) F) x = 0
    exact fderiv_const_apply _
  rw [hfd]
  ext v
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  simp

end Matrix
