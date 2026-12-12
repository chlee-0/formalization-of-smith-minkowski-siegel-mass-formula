import SMSFormula.SkewAdjointAlgebraicBaseChange

/-! # Transport of scalar-extended skew-adjoint bases and determinants -/

noncomputable section
open scoped Matrix TensorProduct
namespace Matrix

variable {Q K ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Field Q] [Field K] [Algebra Q K]

theorem skewAdjointScalarExtensionBasis_apply {J : Type*} (F : Matrix ι ι Q)
    (b : Module.Basis J Q (skewAdjointMatricesLieSubalgebra F)) (j : J) :
    skewAdjointScalarExtensionBasis (K := K) F b j =
      skewAdjointScalarExtensionEquiv (K := K) F (1 ⊗ₜ[Q] b j) := by
  apply Subtype.ext
  rw [coe_skewAdjointScalarExtensionBasis_apply, coe_skewAdjointScalarExtensionEquiv_tmul]
  simp

theorem skewAdjointScalarExtensionFinBasis_reindex_map
    (F : Matrix ι ι Q) (G : Matrix κ κ Q)
    (e : skewAdjointMatricesLieSubalgebra F ≃ₗ[Q] skewAdjointMatricesLieSubalgebra G)
    (eK : skewAdjointMatricesLieSubalgebra (F.map (algebraMap Q K)) ≃ₗ[K]
      skewAdjointMatricesLieSubalgebra (G.map (algebraMap Q K)))
    (heK : ∀ X, eK (skewAdjointScalarExtensionEquiv (K := K) F (1 ⊗ₜ[Q] X)) =
      skewAdjointScalarExtensionEquiv (K := K) G (1 ⊗ₜ[Q] e X)) :
    ((skewAdjointScalarExtensionFinBasis (K := K) F).reindex
      (Fin.castOrderIso e.finrank_eq).toEquiv).map eK =
        skewAdjointScalarExtensionBasis (K := K) G
          (((skewAdjointFinBasis F).map e).reindex (Fin.castOrderIso e.finrank_eq).toEquiv) := by
  apply DFunLike.ext _ _
  intro j
  simp only [Module.Basis.map_apply, Module.Basis.reindex_apply,
    skewAdjointScalarExtensionFinBasis, skewAdjointScalarExtensionBasis_apply, heK]

theorem skewAdjointScalarExtensionBasis_det_basis {J : Type*} [Fintype J] [DecidableEq J]
    (F : Matrix ι ι Q) (b c : Module.Basis J Q (skewAdjointMatricesLieSubalgebra F)) :
    (skewAdjointScalarExtensionBasis (K := K) F b).det
        (skewAdjointScalarExtensionBasis (K := K) F c) = algebraMap Q K (b.det c) := by
  have h : (skewAdjointScalarExtensionBasis (K := K) F c : J →
      skewAdjointMatricesLieSubalgebra (F.map (algebraMap Q K))) =
        fun j ↦ skewAdjointScalarExtensionEquiv (K := K) F (1 ⊗ₜ[Q] c j) :=
    funext (skewAdjointScalarExtensionBasis_apply F c)
  rw [h]
  exact skewAdjointScalarExtensionBasis_det_apply F b c

end Matrix

end
