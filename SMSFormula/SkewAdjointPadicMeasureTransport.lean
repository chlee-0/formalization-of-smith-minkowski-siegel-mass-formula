import SMSFormula.MeasureAddHaarMap
import SMSFormula.SkewAdjointPadicMeasure

/-!
# Integral coordinate transport of the p-adic skew-adjoint measure

An element of `GL_d(Z_p)` acts on `Q_p^d`, preserves the unit coordinate
lattice, and has determinant of p-adic norm one. Conjugating this action by
the rationally transported skew-adjoint basis therefore preserves the
coordinate lattice and its normalized additive Haar measure.

This file remains on the additive skew-adjoint model. It does not construct a
measure on an orthogonal group or compare a group stabilizer volume.
-/

noncomputable section

open MeasureTheory
open scoped Matrix.Norms.Operator

namespace Matrix

variable {d : ℕ}

/-- The `Q_p`-linear coordinate automorphism obtained from an integral
matrix unit in `GL_d(Z_p)`. -/
def padicIntegralCoordinateAutomorphism (p : ℕ) [Fact (Nat.Prime p)]
    (U : GL (Fin d) ℤ_[p]) :
    (Fin d → ℚ_[p]) ≃L[ℚ_[p]] (Fin d → ℚ_[p]) :=
  ((GeneralLinearGroup.toLin
      (GeneralLinearGroup.map PadicInt.Coe.ringHom U)).toLinearEquiv).toContinuousLinearEquiv

theorem padicIntegralCoordinateAutomorphism_coe
    (p : ℕ) [Fact (Nat.Prime p)] (U : GL (Fin d) ℤ_[p])
    (z : Fin d → ℤ_[p]) :
    padicIntegralCoordinateAutomorphism p U (fun i ↦ (z i : ℚ_[p])) =
      fun i ↦
        ((GeneralLinearGroup.toLin U).toLinearEquiv z i : ℚ_[p]) := by
  funext i
  simp [padicIntegralCoordinateAutomorphism, Matrix.mulVec, dotProduct]

theorem padicIntegralCoordinateAutomorphism_image_unitLattice
    (p : ℕ) [Fact (Nat.Prime p)] (U : GL (Fin d) ℤ_[p]) :
    padicIntegralCoordinateAutomorphism p U ''
        Set.range (fun z : Fin d → ℤ_[p] ↦ fun i ↦ (z i : ℚ_[p])) =
      Set.range (fun z : Fin d → ℤ_[p] ↦ fun i ↦ (z i : ℚ_[p])) := by
  let c : (Fin d → ℤ_[p]) → (Fin d → ℚ_[p]) := fun z i ↦ z i
  let e := (GeneralLinearGroup.toLin U).toLinearEquiv
  let u := padicIntegralCoordinateAutomorphism p U
  have hcomp : (fun x ↦ u (c x)) = (fun x ↦ c (e x)) :=
    funext (padicIntegralCoordinateAutomorphism_coe p U)
  change u '' Set.range c = Set.range c
  calc
    u '' Set.range c = c '' (e '' Set.univ) := by
      rw [← Set.image_univ, Set.image_image, Set.image_image, hcomp]
    _ = Set.range c := by simp only [Set.image_univ, Set.range_eq_univ.mpr e.surjective]

theorem padicIntegralCoordinateAutomorphism_det_norm
    (p : ℕ) [Fact (Nat.Prime p)] (U : GL (Fin d) ℤ_[p]) :
    ‖((GeneralLinearGroup.map PadicInt.Coe.ringHom U :
        GL (Fin d) ℚ_[p]) : Matrix (Fin d) (Fin d) ℚ_[p]).det‖ = 1 := by
  change ‖((GeneralLinearGroup.det
    (GeneralLinearGroup.map PadicInt.Coe.ringHom U) : ℚ_[p]ˣ) : ℚ_[p])‖ = 1
  rw [GeneralLinearGroup.map_det]
  exact PadicInt.norm_units (GeneralLinearGroup.det U)

theorem padicIntegralCoordinateAutomorphism_linearMap_det_norm
    (p : ℕ) [Fact (Nat.Prime p)] (U : GL (Fin d) ℤ_[p]) :
    ‖LinearMap.det (padicIntegralCoordinateAutomorphism p U).toLinearMap‖ = 1 := by
  change ‖LinearMap.det (Matrix.toLin'
    (GeneralLinearGroup.map PadicInt.Coe.ringHom U :
      GL (Fin d) ℚ_[p]).1)‖ = 1
  rw [LinearMap.det_toLin']
  exact padicIntegralCoordinateAutomorphism_det_norm p U

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local instance skewAdjointPadicTransportIsTopologicalAddGroup
    (F : Matrix ι ι ℚ) (p : ℕ) [Fact (Nat.Prime p)] :
    IsTopologicalAddGroup
      (skewAdjointMatricesLieSubalgebra
        (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule :=
  Submodule.topologicalAddGroup _

local instance skewAdjointPadicTransportMeasurableSpace
    (F : Matrix ι ι ℚ) (p : ℕ) [Fact (Nat.Prime p)] :
    MeasurableSpace
      (skewAdjointMatricesLieSubalgebra
        (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule :=
  borel _

local instance skewAdjointPadicTransportBorelSpace
    (F : Matrix ι ι ℚ) (p : ℕ) [Fact (Nat.Prime p)] :
    BorelSpace
      (skewAdjointMatricesLieSubalgebra
        (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule :=
  ⟨rfl⟩

local instance skewAdjointPadicTransportSecondCountableTopology
    (F : Matrix ι ι ℚ) (p : ℕ) [Fact (Nat.Prime p)] :
    SecondCountableTopology
      (skewAdjointMatricesLieSubalgebra
        (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule := by
  letI : SecondCountableTopology (ι → ℚ_[p]) :=
    TopologicalSpace.instSecondCountableTopologyForallOfCountable
  letI : SecondCountableTopology (Matrix ι ι ℚ_[p]) :=
    TopologicalSpace.instSecondCountableTopologyForallOfCountable
  exact TopologicalSpace.secondCountableTopology_induced
    (skewAdjointMatricesLieSubalgebra
      (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule
    (Matrix ι ι ℚ_[p])
    ((↑) : (skewAdjointMatricesLieSubalgebra
      (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule → Matrix ι ι ℚ_[p])

/-- The integral coordinate automorphism conjugated to the p-adic
skew-adjoint model by the transported rational basis. -/
def skewAdjointPadicIntegralCoordinateAutomorphism
    (F : Matrix ι ι ℚ) (p : ℕ) [Fact (Nat.Prime p)]
    (U : GL
      (Fin (Module.finrank ℚ (skewAdjointMatricesLieSubalgebra F))) ℤ_[p]) :
    (skewAdjointMatricesLieSubalgebra
        (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule ≃L[ℚ_[p]]
      (skewAdjointMatricesLieSubalgebra
        (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule :=
  ((skewAdjointPadicCoordinateEquiv F p).trans
    (padicIntegralCoordinateAutomorphism p U)).trans
      (skewAdjointPadicCoordinateEquiv F p).symm

theorem skewAdjointPadicIntegralCoordinateAutomorphism_det_norm
    (F : Matrix ι ι ℚ) (p : ℕ) [Fact (Nat.Prime p)]
    (U : GL
      (Fin (Module.finrank ℚ (skewAdjointMatricesLieSubalgebra F))) ℤ_[p]) :
    ‖LinearMap.det
      (skewAdjointPadicIntegralCoordinateAutomorphism F p U).toLinearMap‖ = 1 := by
  have hdet :
      LinearEquiv.det
          (skewAdjointPadicIntegralCoordinateAutomorphism F p U).toLinearEquiv =
        LinearEquiv.det (padicIntegralCoordinateAutomorphism p U).toLinearEquiv := by
    unfold skewAdjointPadicIntegralCoordinateAutomorphism
    exact LinearEquiv.det_conj _
      (skewAdjointPadicCoordinateEquiv F p).symm.toLinearEquiv
  have hval := congrArg (fun z : ℚ_[p]ˣ ↦ (z : ℚ_[p])) hdet
  have hval' :
      LinearMap.det
          (skewAdjointPadicIntegralCoordinateAutomorphism F p U).toLinearMap =
        LinearMap.det (padicIntegralCoordinateAutomorphism p U).toLinearMap := by
    simpa only [LinearEquiv.coe_det] using hval
  rw [hval']
  exact padicIntegralCoordinateAutomorphism_linearMap_det_norm p U

theorem skewAdjointPadicIntegralCoordinateAutomorphism_image_lattice
    (F : Matrix ι ι ℚ) (p : ℕ) [Fact (Nat.Prime p)]
    (U : GL
      (Fin (Module.finrank ℚ (skewAdjointMatricesLieSubalgebra F))) ℤ_[p]) :
    skewAdjointPadicIntegralCoordinateAutomorphism F p U ''
        (skewAdjointPadicCoordinateLattice F p :
          Set (skewAdjointMatricesLieSubalgebra
            (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule) =
      skewAdjointPadicCoordinateLattice F p := by
  let c := skewAdjointPadicCoordinateEquiv F p
  let u := padicIntegralCoordinateAutomorphism p U
  let S := Set.range (fun z :
    Fin (Module.finrank ℚ (skewAdjointMatricesLieSubalgebra F)) → ℤ_[p] ↦
      fun i ↦ (z i : ℚ_[p]))
  change (((c.trans u).trans c.symm) '' (c.symm '' S)) = c.symm '' S
  have hu : u '' S = S :=
    padicIntegralCoordinateAutomorphism_image_unitLattice p U
  calc
    ((c.trans u).trans c.symm) '' (c.symm '' S) = c.symm '' (u '' S) := by
      rw [Set.image_image, Set.image_image]
      congr 1
      funext x
      change c.symm (u (c (c.symm x))) = c.symm (u x)
      rw [c.apply_symm_apply]
    _ = c.symm '' S := by rw [hu]

set_option backward.isDefEq.respectTransparency false in
theorem map_skewAdjointPadicCoordinateMeasure_integralCoordinateAutomorphism
    (F : Matrix ι ι ℚ) (p : ℕ) [Fact (Nat.Prime p)]
    (U : GL
      (Fin (Module.finrank ℚ (skewAdjointMatricesLieSubalgebra F))) ℤ_[p]) :
    Measure.map (skewAdjointPadicIntegralCoordinateAutomorphism F p U)
        (skewAdjointPadicCoordinateMeasure F p) =
      skewAdjointPadicCoordinateMeasure F p := by
  letI := skewAdjointPadicTransportIsTopologicalAddGroup F p
  letI := skewAdjointPadicTransportMeasurableSpace F p
  letI := skewAdjointPadicTransportBorelSpace F p
  unfold skewAdjointPadicCoordinateMeasure
  exact Measure.map_addHaarMeasure_of_image_eq
    (skewAdjointPadicCoordinateLattice F p) (skewAdjointPadicCoordinateLattice F p)
    (skewAdjointPadicIntegralCoordinateAutomorphism F p U)
    (skewAdjointPadicIntegralCoordinateAutomorphism_image_lattice F p U)

end Matrix
