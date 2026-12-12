import SMSFormula.SkewAdjointPadicElementaryCoordinateFormula
import SMSFormula.SkewAdjointPadicCoordinateBallTopology

/-!
# Form-adapted p-adic uniform coordinate balls

The form-adapted integral coordinate lattice is described intrinsically by
the strict-upper entries of `F_p X`.  Its level-`k` uniform ball is the
image under scalar multiplication by `p ^ k`; membership is therefore the
corresponding strict-upper norm bound.
-/

noncomputable section

open MeasureTheory
open scoped Matrix Matrix.Norms.Operator Topology

namespace Matrix

variable {n : ℕ}

local instance skewAdjointFormElementaryPadicCoordinateBallMeasurableSpace
    (p : ℕ) [Fact (Nat.Prime p)]
    (F : Matrix (Fin n) (Fin n) ℚ) :
    MeasurableSpace
      (skewAdjointMatricesLieSubalgebra
        (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule :=
  borel _

local instance skewAdjointFormElementaryPadicCoordinateBallBorelSpace
    (p : ℕ) [Fact (Nat.Prime p)]
    (F : Matrix (Fin n) (Fin n) ℚ) :
    BorelSpace
      (skewAdjointMatricesLieSubalgebra
        (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule :=
  ⟨rfl⟩

/-- The form-adapted integral lattice consists exactly of the skew-adjoint
matrices whose strict-upper entries after left multiplication by `F_p` are
integral. -/
theorem mem_skewAdjointFormElementaryPadicCoordinateLattice_iff_upper
    (p : ℕ) [Fact (Nat.Prime p)]
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm)
    (hdet : F.det ≠ 0)
    (X : (skewAdjointMatricesLieSubalgebra
      (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule) :
    X ∈ skewAdjointFormElementaryPadicCoordinateLattice p F hF hdet ↔
      ∀ q : StrictUpperPair n,
        ‖(F.map (algebraMap ℚ ℚ_[p]) *
          (X : Matrix (Fin n) (Fin n) ℚ_[p])) q.1.1 q.1.2‖ ≤ 1 := by
  rw [mem_skewAdjointFormElementaryPadicCoordinateLattice_iff]
  constructor
  · intro h q
    have hq :=
      h (skewAdjointFormElementaryIndexEquiv F hF hdet q)
    rw [skewAdjointFormElementaryPadicCoordinateEquiv_apply] at hq
    simpa using hq
  · intro h j
    rw [skewAdjointFormElementaryPadicCoordinateEquiv_apply]
    exact h ((skewAdjointFormElementaryIndexEquiv F hF hdet).symm j)

/-- The form-adapted coordinate lattice is the finite intersection of its
coordinate closed unit balls. -/
theorem skewAdjointFormElementaryPadicCoordinateLattice_eq_iInter_closedBall
    (p : ℕ) [Fact (Nat.Prime p)]
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm)
    (hdet : F.det ≠ 0) :
    (skewAdjointFormElementaryPadicCoordinateLattice p F hF hdet :
      Set (skewAdjointMatricesLieSubalgebra
        (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule) =
      ⋂ j,
        (fun X =>
          skewAdjointFormElementaryPadicCoordinateEquiv
            p F hF hdet X j) ⁻¹' Metric.closedBall 0 1 := by
  ext X
  change
    (X ∈ skewAdjointFormElementaryPadicCoordinateLattice p F hF hdet) ↔
      X ∈ ⋂ j,
        (fun X =>
          skewAdjointFormElementaryPadicCoordinateEquiv
            p F hF hdet X j) ⁻¹' Metric.closedBall 0 1
  rw [mem_skewAdjointFormElementaryPadicCoordinateLattice_iff]
  simp only [Set.mem_iInter, Set.mem_preimage, Metric.mem_closedBall,
    dist_zero_right]

/-- The form-adapted integral coordinate lattice is clopen. -/
theorem isClopen_skewAdjointFormElementaryPadicCoordinateLattice
    (p : ℕ) [Fact (Nat.Prime p)]
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm)
    (hdet : F.det ≠ 0) :
    IsClopen
      (skewAdjointFormElementaryPadicCoordinateLattice p F hF hdet :
        Set (skewAdjointMatricesLieSubalgebra
          (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule) := by
  rw [skewAdjointFormElementaryPadicCoordinateLattice_eq_iInter_closedBall]
  apply isClopen_iInter_of_finite
  intro j
  apply IsClopen.preimage
  · exact
      ⟨Metric.isClosed_closedBall,
        IsUltrametricDist.isOpen_closedBall
          (x := (0 : ℚ_[p])) (r := 1) one_ne_zero⟩
  · exact continuous_apply j |>.comp
      (skewAdjointFormElementaryPadicCoordinateEquiv
        p F hF hdet).continuous

/-- The level-`k` form-adapted uniform coordinate ball is the scalar
`p ^ k` image of the form-adapted integral coordinate lattice. -/
def skewAdjointFormElementaryPadicUniformCoordinateBall
    (p k : ℕ) [Fact (Nat.Prime p)]
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm)
    (hdet : F.det ≠ 0) :
    Set
      (skewAdjointMatricesLieSubalgebra
        (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule :=
  skewAdjointPadicUniformCoordinateDilation F p k ''
    (skewAdjointFormElementaryPadicCoordinateLattice p F hF hdet :
      Set (skewAdjointMatricesLieSubalgebra
        (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule)

/-- Every form-adapted uniform coordinate ball is clopen. -/
theorem isClopen_skewAdjointFormElementaryPadicUniformCoordinateBall
    (p k : ℕ) [Fact (Nat.Prime p)]
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm)
    (hdet : F.det ≠ 0) :
    IsClopen
      (skewAdjointFormElementaryPadicUniformCoordinateBall
        p k F hF hdet) := by
  let e := (skewAdjointPadicUniformCoordinateDilation F p k).toHomeomorph
  rw [skewAdjointFormElementaryPadicUniformCoordinateBall]
  change IsClopen (e '' (skewAdjointFormElementaryPadicCoordinateLattice p F hF hdet : Set _))
  rw [e.image_eq_preimage_symm]
  exact (isClopen_skewAdjointFormElementaryPadicCoordinateLattice p F hF hdet).preimage
    e.symm.continuous

/-- Every form-adapted uniform coordinate ball is open. -/
theorem isOpen_skewAdjointFormElementaryPadicUniformCoordinateBall
    (p k : ℕ) [Fact (Nat.Prime p)]
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm)
    (hdet : F.det ≠ 0) :
    IsOpen
      (skewAdjointFormElementaryPadicUniformCoordinateBall
        p k F hF hdet) :=
  (isClopen_skewAdjointFormElementaryPadicUniformCoordinateBall
    p k F hF hdet).2

/-- Every form-adapted uniform coordinate ball is measurable. -/
theorem measurableSet_skewAdjointFormElementaryPadicUniformCoordinateBall
    (p k : ℕ) [Fact (Nat.Prime p)]
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm)
    (hdet : F.det ≠ 0) :
    MeasurableSet
      (skewAdjointFormElementaryPadicUniformCoordinateBall
        p k F hF hdet) :=
  (isOpen_skewAdjointFormElementaryPadicUniformCoordinateBall
    p k F hF hdet).measurableSet

/-- Membership in the level-`k` form-adapted ball is exactly the uniform
strict-upper norm bound `‖p ^ k‖`. -/
theorem mem_skewAdjointFormElementaryPadicUniformCoordinateBall_iff_upper
    (p k : ℕ) [Fact (Nat.Prime p)]
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm)
    (hdet : F.det ≠ 0)
    (X : (skewAdjointMatricesLieSubalgebra
      (F.map (algebraMap ℚ ℚ_[p]))).toSubmodule) :
    X ∈ skewAdjointFormElementaryPadicUniformCoordinateBall
        p k F hF hdet ↔
      ∀ q : StrictUpperPair n,
        ‖(F.map (algebraMap ℚ ℚ_[p]) *
          (X : Matrix (Fin n) (Fin n) ℚ_[p])) q.1.1 q.1.2‖ ≤
            ‖(p : ℚ_[p]) ^ k‖ := by
  let A := skewAdjointPadicUniformCoordinateDilation F p k
  let Y := A.symm X
  have hXY : A Y = X := A.apply_symm_apply X
  have hpne : ((p : ℚ_[p]) ^ k) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero)
  have hp : 0 < ‖(p : ℚ_[p]) ^ k‖ := norm_pos_iff.mpr hpne
  rw [← hXY]
  change A Y ∈ A '' (skewAdjointFormElementaryPadicCoordinateLattice p F hF hdet : Set _) ↔ _
  rw [A.injective.mem_set_image]
  change Y ∈ skewAdjointFormElementaryPadicCoordinateLattice p F hF hdet ↔ _
  rw [mem_skewAdjointFormElementaryPadicCoordinateLattice_iff_upper]
  dsimp only [A]
  rw [skewAdjointPadicUniformCoordinateDilation_apply]
  refine forall_congr' fun q ↦ ?_
  simp only [Submodule.coe_smul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, norm_mul]
  conv_rhs =>
    rhs
    rw [← mul_one ‖(p : ℚ_[p]) ^ k‖]
  exact (mul_le_mul_iff_right₀ hp).symm

end Matrix
