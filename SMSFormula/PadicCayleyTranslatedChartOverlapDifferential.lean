import SMSFormula.PadicCayleyTranslatedChartOverlapAlgebra
import SMSFormula.PadicCayleyPointwiseDifferential
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Differential of translated p-adic Cayley overlap transitions

The ambient inverse Cayley map has derivative

`H ↦ 2(g+1)⁻¹H(g+1)⁻¹`

at every point of its unit domain.  Composing this with left multiplication
by the relative center and the forward Cayley derivative gives the
pointwise chain-rule derivative of a translated-chart overlap transition.

The transition formula is related pointwise to the exact overlap
homeomorphism.
-/

noncomputable section

open scoped Matrix Matrix.Norms.Operator RightActions Topology

namespace Matrix

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The explicit ambient derivative of inverse Cayley at `g`. -/
def padicCayleyInverseDerivative
    (p : ℕ) [Fact (Nat.Prime p)] (g : Matrix ι ι ℚ_[p]) :
    Matrix ι ι ℚ_[p] →L[ℚ_[p]] Matrix ι ι ℚ_[p] :=
  (2 : ℚ_[p]) •
    ContinuousLinearMap.mulLeftRight ℚ_[p] (Matrix ι ι ℚ_[p])
      (g + 1)⁻¹ (g + 1)⁻¹

@[simp]
theorem padicCayleyInverseDerivative_apply
    (p : ℕ) [Fact (Nat.Prime p)] (g H : Matrix ι ι ℚ_[p]) :
    padicCayleyInverseDerivative p g H =
      2 • ((g + 1)⁻¹ * H * (g + 1)⁻¹) :=
  rfl

/-- The direct product-rule derivative before simplifying with the inverse
domain identity. -/
def padicCayleyInverseProductDerivative
    (p : ℕ) [Fact (Nat.Prime p)] (g : Matrix ι ι ℚ_[p]) :
    Matrix ι ι ℚ_[p] →L[ℚ_[p]] Matrix ι ι ℚ_[p] :=
  (g + 1)⁻¹ •
      ContinuousLinearMap.id ℚ_[p] (Matrix ι ι ℚ_[p]) +
    ((-ContinuousLinearMap.mulLeftRight ℚ_[p]
      (Matrix ι ι ℚ_[p]) (g + 1)⁻¹ (g + 1)⁻¹).comp
        (ContinuousLinearMap.id ℚ_[p] (Matrix ι ι ℚ_[p]))) <•
      (g - 1)

@[simp]
theorem padicCayleyInverseProductDerivative_apply
    (p : ℕ) [Fact (Nat.Prime p)] (g H : Matrix ι ι ℚ_[p]) :
    padicCayleyInverseProductDerivative p g H =
      (g + 1)⁻¹ * H +
        (-((g + 1)⁻¹ * H * (g + 1)⁻¹)) * (g - 1) :=
  rfl

/-- The inverse Cayley formula has its direct product-rule derivative on the
unit domain. -/
theorem hasFDerivAt_padicCayleyInverseMatrix_product
    (p : ℕ) [Fact (Nat.Prime p)] (g : Matrix ι ι ℚ_[p])
    (hg : g ∈ padicCayleyInverseDomain p) :
    HasFDerivAt
      (padicCayleyInverseMatrix (ι := ι) p)
      (padicCayleyInverseProductDerivative p g)
      g := by
  let I := ContinuousLinearMap.id ℚ_[p] (Matrix ι ι ℚ_[p])
  have hden : HasFDerivAt (fun y : Matrix ι ι ℚ_[p] ↦ y + 1) I g :=
    (hasFDerivAt_id (𝕜 := ℚ_[p]) g).add_const (1 : Matrix ι ι ℚ_[p])
  have hnum : HasFDerivAt (fun y : Matrix ι ι ℚ_[p] ↦ y - 1) I g :=
    (hasFDerivAt_id (𝕜 := ℚ_[p]) g).sub_const (1 : Matrix ι ι ℚ_[p])
  have hinv := (hasFDerivAt_padicMatrixInv p (g + 1) hg).comp g hden
  change HasFDerivAt
    (fun y : Matrix ι ι ℚ_[p] ↦ (y + 1)⁻¹ * (y - 1))
    (padicCayleyInverseProductDerivative p g)
    g
  simpa only [Function.comp_apply, padicCayleyInverseProductDerivative, I] using
    hinv.mul' hnum

/-- On the inverse domain, the direct product derivative is the closed
two-sided derivative with scalar factor `2`. -/
theorem padicCayleyInverseProductDerivative_eq
    (p : ℕ) [Fact (Nat.Prime p)] (g : Matrix ι ι ℚ_[p])
    (hg : g ∈ padicCayleyInverseDomain p) :
    padicCayleyInverseProductDerivative p g =
      padicCayleyInverseDerivative p g := by
  apply ContinuousLinearMap.ext
  intro H
  rw [padicCayleyInverseProductDerivative_apply,
    padicCayleyInverseDerivative_apply]
  let A := (g + 1)⁻¹
  change A * H + (-(A * H * A)) * (g - 1) = 2 • (A * H * A)
  have hsub : 1 - A * (g - 1) = (2 : ℚ_[p]) • A := by
    have h := one_sub_padicCayleyInverseMatrix p g hg
    change 1 - A * (g - 1) = A * padicCayleyTwoMatrix (ι := ι) p at h
    simpa only [padicCayleyTwoMatrix, Matrix.scalar_apply,
      ← Matrix.smul_eq_mul_diagonal] using h
  calc
    A * H + (-(A * H * A)) * (g - 1) = (A * H) * (1 - A * (g - 1)) := by noncomm_ring
    _ = 2 • (A * H * A) := by
      rw [hsub, Matrix.mul_smul]
      rfl

/-- The ambient inverse Cayley map has the explicit two-sided inverse
denominator derivative at every point of its inverse domain. -/
theorem hasFDerivAt_padicCayleyInverseMatrix
    (p : ℕ) [Fact (Nat.Prime p)] (g : Matrix ι ι ℚ_[p])
    (hg : g ∈ padicCayleyInverseDomain p) :
    HasFDerivAt
      (padicCayleyInverseMatrix (ι := ι) p)
      (padicCayleyInverseDerivative p g)
      g :=
  (hasFDerivAt_padicCayleyInverseMatrix_product p g hg).congr_fderiv
    (padicCayleyInverseProductDerivative_eq p g hg)

end Matrix

namespace PositiveDefiniteIntegralLattice

open Matrix

variable {n : ℕ}

/-- The ambient relative overlap transition attached to a matrix `W`. -/
def padicCayleyRelativeTransitionMatrix
    (p : ℕ) [Fact (Nat.Prime p)]
    (W X : Matrix (Fin n) (Fin n) ℚ_[p]) :
    Matrix (Fin n) (Fin n) ℚ_[p] :=
  Matrix.padicCayleyInverseMatrix p
    (W * Matrix.padicCayleyForwardMatrix p X)

@[simp]
theorem padicCayleyRelativeTransitionMatrix_apply
    (p : ℕ) [Fact (Nat.Prime p)]
    (W X : Matrix (Fin n) (Fin n) ℚ_[p]) :
    padicCayleyRelativeTransitionMatrix p W X =
      Matrix.padicCayleyInverseMatrix p
        (W * Matrix.padicCayleyForwardMatrix p X) :=
  rfl

/-- The derivative of left multiplication by the relative center `W`. -/
def padicCayleyRelativeLeftDerivative
    (p : ℕ) [Fact (Nat.Prime p)]
    (W : Matrix (Fin n) (Fin n) ℚ_[p]) :
    Matrix (Fin n) (Fin n) ℚ_[p] →L[ℚ_[p]]
      Matrix (Fin n) (Fin n) ℚ_[p] :=
  ContinuousLinearMap.mulLeftRight ℚ_[p]
    (Matrix (Fin n) (Fin n) ℚ_[p]) W 1

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem padicCayleyRelativeLeftDerivative_apply
    (p : ℕ) [Fact (Nat.Prime p)]
    (W H : Matrix (Fin n) (Fin n) ℚ_[p]) :
    padicCayleyRelativeLeftDerivative p W H = W * H := by
  change W * H * 1 = W * H
  exact mul_one _

/-- Left multiplication by the relative center has its defining continuous
linear map as derivative. -/
theorem hasFDerivAt_padicCayleyRelativeLeft
    (p : ℕ) [Fact (Nat.Prime p)]
    (W Y : Matrix (Fin n) (Fin n) ℚ_[p]) :
    HasFDerivAt
      (fun Z : Matrix (Fin n) (Fin n) ℚ_[p] ↦ W * Z)
      (padicCayleyRelativeLeftDerivative p W)
      Y := by
  have hfun :
      (fun Z : Matrix (Fin n) (Fin n) ℚ_[p] ↦ W * Z) =
        (padicCayleyRelativeLeftDerivative p W :
          Matrix (Fin n) (Fin n) ℚ_[p] →
            Matrix (Fin n) (Fin n) ℚ_[p]) := by
    funext Z
    exact (padicCayleyRelativeLeftDerivative_apply p W Z).symm
  rw [hfun]
  exact (padicCayleyRelativeLeftDerivative p W).hasFDerivAt

/-- The chain-rule derivative of the ambient relative overlap transition. -/
def padicCayleyRelativeTransitionDerivative
    (p : ℕ) [Fact (Nat.Prime p)]
    (W X : Matrix (Fin n) (Fin n) ℚ_[p]) :
    Matrix (Fin n) (Fin n) ℚ_[p] →L[ℚ_[p]]
      Matrix (Fin n) (Fin n) ℚ_[p] :=
  (Matrix.padicCayleyInverseDerivative p
      (W * Matrix.padicCayleyForwardMatrix p X)).comp
    ((padicCayleyRelativeLeftDerivative p W).comp
      (Matrix.padicCayleyForwardDerivative p X))

/-- The relative target map `X ↦ W * cayley(X)` has the derivative obtained by
left-multiplying the forward Cayley derivative. -/
theorem hasFDerivAt_padicCayleyRelativeTarget
    (p : ℕ) [Fact (Nat.Prime p)]
    (W X : Matrix (Fin n) (Fin n) ℚ_[p])
    (hX : X ∈ Matrix.padicCayleySource p) :
    HasFDerivAt
      (fun Y : Matrix (Fin n) (Fin n) ℚ_[p] ↦
        W * Matrix.padicCayleyForwardMatrix p Y)
      ((padicCayleyRelativeLeftDerivative p W).comp
        (Matrix.padicCayleyForwardDerivative p X))
      X := by
  exact
    (hasFDerivAt_padicCayleyRelativeLeft p W
        (Matrix.padicCayleyForwardMatrix p X)).comp X
      (Matrix.hasFDerivAt_padicCayleyForwardMatrix p X hX)

/-- The ambient relative overlap transition has the chain-rule derivative
obtained from forward Cayley, relative left multiplication, and inverse
Cayley. -/
theorem hasFDerivAt_padicCayleyRelativeTransitionMatrix
    (p : ℕ) [Fact (Nat.Prime p)]
    (W X : Matrix (Fin n) (Fin n) ℚ_[p])
    (hX : X ∈ Matrix.padicCayleySource p)
    (hrelative :
      W * Matrix.padicCayleyForwardMatrix p X ∈
        Matrix.padicCayleyInverseDomain p) :
    HasFDerivAt
      (padicCayleyRelativeTransitionMatrix p W)
      (padicCayleyRelativeTransitionDerivative p W X)
      X := by
  exact
    (Matrix.hasFDerivAt_padicCayleyInverseMatrix p
      (W * Matrix.padicCayleyForwardMatrix p X) hrelative).comp X
        (hasFDerivAt_padicCayleyRelativeTarget p W X hX)

/-- Pointwise, the exact forward overlap transition is the ambient relative
transition for the matrix `d⁻¹c`. -/
theorem skewAdjointPadicCayleyTranslatedSourceOverlapTransition_eq_relativeTransition
    (F : Matrix (Fin n) (Fin n) ℚ) (p : ℕ) [Fact (Nat.Prime p)]
    (hF : F.det ≠ 0)
    (c d : specialFormPreservingMatrixSubgroup
      (F.map (algebraMap ℚ ℚ_[p])))
    (X : skewAdjointPadicCayleyTranslatedSourceOverlap F p hF c d) :
    ((skewAdjointPadicCayleyTranslatedSourceOverlapTransitionHomeomorph
        F p hF c d X).1.1 :
          Matrix (Fin n) (Fin n) ℚ_[p]) =
      padicCayleyRelativeTransitionMatrix p
        (((d⁻¹ * c).1.1.1 : Matrix (Fin n) (Fin n) ℚ_[p]))
        (X.1.1 : Matrix (Fin n) (Fin n) ℚ_[p]) := by
  exact
    skewAdjointPadicCayleyTranslatedSourceOverlapTransition_eq_inverse_mul_cayley
      F p hF c d X

/-- At every exact forward overlap point, the ambient relative transition for
`d⁻¹c` has the chain-rule derivative. -/
theorem hasFDerivAt_skewAdjointPadicCayleyTranslatedSourceOverlapTransition
    (F : Matrix (Fin n) (Fin n) ℚ) (p : ℕ) [Fact (Nat.Prime p)]
    (hF : F.det ≠ 0)
    (c d : specialFormPreservingMatrixSubgroup
      (F.map (algebraMap ℚ ℚ_[p])))
    (X : skewAdjointPadicCayleyTranslatedSourceOverlap F p hF c d) :
    HasFDerivAt
      (padicCayleyRelativeTransitionMatrix p
        (((d⁻¹ * c).1.1.1 : Matrix (Fin n) (Fin n) ℚ_[p])))
      (padicCayleyRelativeTransitionDerivative p
        (((d⁻¹ * c).1.1.1 : Matrix (Fin n) (Fin n) ℚ_[p]))
        (X.1.1 : Matrix (Fin n) (Fin n) ℚ_[p]))
      (X.1.1 : Matrix (Fin n) (Fin n) ℚ_[p]) := by
  apply hasFDerivAt_padicCayleyRelativeTransitionMatrix
  · exact X.1.2
  · rw [←
      skewAdjointPadicCayleyTranslatedRelativeTargetMatrix_eq_mul_cayley
        F p hF c d X.1]
    exact
      (mem_skewAdjointPadicCayleyTranslatedSourceOverlapSet_iff_relative_inverseDomain
        F p hF c d X.1).mp X.2

end PositiveDefiniteIntegralLattice
