import SMSFormula.MeasureAddHaarMap
import SMSFormula.SkewAdjointPadicElementaryCoordinateMeasure

/-!
# Transport between the form-adapted and fixed-basis p-adic coordinate measures

The continuous basis change obtained by reading form-adapted coordinates in
the fixed scalar-extended basis maps the form-adapted integral-coordinate
lattice exactly onto the fixed-basis integral-coordinate lattice.  Consequently
it pushes the form-adapted normalized additive Haar measure to the fixed-basis
coordinate measure.

This is a transport between two coordinate normalizations.  The file
does not compute the basis-change determinant or identify a scalar multiple
between the two measures on the same carrier.
-/

noncomputable section

open MeasureTheory

namespace Matrix

variable {n : ℕ}

local instance skewAdjointPadicElementaryTransportMeasurableSpace
    (p : ℕ) [Fact (Nat.Prime p)]
    (F : Matrix (Fin n) (Fin n) ℚ) :
    MeasurableSpace
      (skewAdjointMatricesLieSubalgebra
        (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule :=
  borel _

local instance skewAdjointPadicElementaryTransportBorelSpace
    (p : ℕ) [Fact (Nat.Prime p)]
    (F : Matrix (Fin n) (Fin n) ℚ) :
    BorelSpace
      (skewAdjointMatricesLieSubalgebra
        (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule :=
  ⟨rfl⟩

local instance skewAdjointPadicElementaryTransportSecondCountableTopology
    (p : ℕ) [Fact (Nat.Prime p)]
    (F : Matrix (Fin n) (Fin n) ℚ) :
    SecondCountableTopology
      (skewAdjointMatricesLieSubalgebra
        (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule := by
  letI : SecondCountableTopology (Fin n → ℚ_[p]) :=
    TopologicalSpace.instSecondCountableTopologyForallOfCountable
  letI : SecondCountableTopology (Matrix (Fin n) (Fin n) ℚ_[p]) :=
    TopologicalSpace.instSecondCountableTopologyForallOfCountable
  exact TopologicalSpace.secondCountableTopology_induced
    (skewAdjointMatricesLieSubalgebra
      (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule
    (Matrix (Fin n) (Fin n) ℚ_[p])
    ((↑) : (skewAdjointMatricesLieSubalgebra
      (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule →
        Matrix (Fin n) (Fin n) ℚ_[p])

/-- The continuous basis change which sends each form-adapted p-adic basis
vector to the same-index vector of the fixed scalar-extended basis. -/
def skewAdjointFormElementaryToFixedPadicBasisChange
    (p : ℕ) [Fact (Nat.Prime p)]
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm)
    (hdet : F.det ≠ 0) :
    (skewAdjointMatricesLieSubalgebra
        (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule ≃L[ℚ_[p]]
      (skewAdjointMatricesLieSubalgebra
        (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule :=
  (skewAdjointFormElementaryPadicCoordinateEquiv p F hF hdet).trans
    (skewAdjointPadicCoordinateEquiv F p).symm

/-- Fixed coordinates after the basis change are literally the original
form-adapted coordinates. -/
@[simp]
theorem skewAdjointPadicCoordinateEquiv_formElementaryToFixedBasisChange
    (p : ℕ) [Fact (Nat.Prime p)]
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm)
    (hdet : F.det ≠ 0)
    (x : (skewAdjointMatricesLieSubalgebra
      (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule) :
    skewAdjointPadicCoordinateEquiv F p
        (skewAdjointFormElementaryToFixedPadicBasisChange
          p F hF hdet x) =
      skewAdjointFormElementaryPadicCoordinateEquiv p F hF hdet x := by
  exact (skewAdjointPadicCoordinateEquiv F p).apply_symm_apply _

/-- The basis change has the advertised value on every form-adapted basis
vector. -/
theorem skewAdjointFormElementaryToFixedPadicBasisChange_apply_basis
    (p : ℕ) [Fact (Nat.Prime p)]
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm)
    (hdet : F.det ≠ 0)
    (j : Fin (Module.finrank ℚ
      (skewAdjointMatricesLieSubalgebra F))) :
    skewAdjointFormElementaryToFixedPadicBasisChange p F hF hdet
        (skewAdjointFormElementaryPadicFinBasis p F hF hdet j) =
      skewAdjointScalarExtensionFinBasis (K := ℚ_[p]) F j := by
  apply (skewAdjointPadicCoordinateEquiv F p).injective
  rw [skewAdjointPadicCoordinateEquiv_formElementaryToFixedBasisChange]
  let c := skewAdjointFormElementaryPadicFinBasis p F hF hdet
  let d := skewAdjointScalarExtensionFinBasis (K := ℚ_[p]) F
  change c.equivFun (c j) = d.equivFun (d j)
  funext i
  rw [Module.Basis.equivFun_self, Module.Basis.equivFun_self]

/-- The basis change maps the form-adapted integral-coordinate lattice onto
the fixed-basis integral-coordinate lattice. -/
theorem skewAdjointFormElementaryToFixedPadicBasisChange_image_lattice
    (p : ℕ) [Fact (Nat.Prime p)]
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm)
    (hdet : F.det ≠ 0) :
    skewAdjointFormElementaryToFixedPadicBasisChange p F hF hdet ''
        (skewAdjointFormElementaryPadicCoordinateLattice
          p F hF hdet :
            Set (skewAdjointMatricesLieSubalgebra
              (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule) =
      (skewAdjointPadicCoordinateLattice F p :
        Set (skewAdjointMatricesLieSubalgebra
          (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule) := by
  let e := skewAdjointFormElementaryToFixedPadicBasisChange p F hF hdet
  change e.toHomeomorph '' _ = _
  rw [e.toHomeomorph.image_eq_preimage_symm]
  ext y
  change e.symm y ∈ skewAdjointFormElementaryPadicCoordinateLattice p F hF hdet ↔
    y ∈ skewAdjointPadicCoordinateLattice F p
  rw [mem_skewAdjointFormElementaryPadicCoordinateLattice_iff,
    mem_skewAdjointPadicCoordinateLattice_iff,
    ← skewAdjointPadicCoordinateEquiv_formElementaryToFixedBasisChange p F hF hdet]
  simp [e]

/-- Pushforward of the form-adapted normalized coordinate measure is the
fixed-basis normalized coordinate measure. -/
theorem map_skewAdjointFormElementaryPadicCoordinateMeasure_basisChange
    (p : ℕ) [Fact (Nat.Prime p)]
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm)
    (hdet : F.det ≠ 0) :
    Measure.map
        (skewAdjointFormElementaryToFixedPadicBasisChange p F hF hdet)
        (skewAdjointFormElementaryPadicCoordinateMeasure p F hF hdet) =
      skewAdjointPadicCoordinateMeasure F p := by
  unfold skewAdjointFormElementaryPadicCoordinateMeasure skewAdjointPadicCoordinateMeasure
  exact Measure.map_addHaarMeasure_of_image_eq _ _ _
    (skewAdjointFormElementaryToFixedPadicBasisChange_image_lattice p F hF hdet)

end Matrix
