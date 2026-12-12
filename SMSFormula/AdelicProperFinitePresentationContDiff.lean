import SMSFormula.AdelicProperFinitePresentation
import SMSFormula.SkewAdjointBaseChange
import SMSFormula.SpecialOrthogonalLinearizationContDiff

/-!
# Finite-order smooth structure on the special orthogonal groups (optional)

The finite-order (`ContDiff`) manifold and Lie-group structure on the real and complex
special-orthogonal groups of `SMSFormula.AdelicProperFinitePresentation`, with its
left-invariant tangent data and three private helpers used only here. No other module of
the library, `Challenge` or `Solution` uses these declarations; the root module `SMSFormula`
imports this module, so `import SMSFormula` still provides them. The declarations were moved
here unchanged, with the namespaces, sections, `variable`s, `open`s and options of
`SMSFormula.AdelicProperFinitePresentation`.
-/

noncomputable section

namespace PositiveDefiniteIntegralLattice

universe u

variable {n : ℕ}

open MeasureTheory
open TopologicalSpace
open scoped ENNReal Matrix RestrictedProduct Uniformity

section IdentityChartBridge

open scoped Matrix.Norms.Operator Topology

variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K]

end IdentityChartBridge

section RCLikeIdentityChartBridge

set_option backward.isDefEq.respectTransparency false

open scoped Matrix.Norms.Operator Topology ContDiff

variable {K : Type*} [RCLike K]

/-- The finite-order smooth matrix-carrier identity neighborhood transported
to the existing units-valued special subgroup. -/
def specialFormPreservingContDiffIdentityChartNeighborhood
    (F : Matrix (Fin n) (Fin n) K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (m : ℕ) :
    Set (specialFormPreservingMatrixSubgroup F) :=
  specialOrthogonalMatrixSetHomeomorphSpecialSubgroup F ''
    Matrix.specialOrthogonalContDiffIdentityCarrierNeighborhood
      F hF hdet hchar m

/-- The finite-order smooth units-valued identity neighborhood is open. -/
theorem isOpen_specialFormPreservingContDiffIdentityChartNeighborhood
    (F : Matrix (Fin n) (Fin n) K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (m : ℕ) :
    IsOpen (specialFormPreservingContDiffIdentityChartNeighborhood
      F hF hdet hchar m) := by
  exact (specialOrthogonalMatrixSetHomeomorphSpecialSubgroup F).isOpen_image.mpr
    (Matrix.isOpen_specialOrthogonalContDiffIdentityCarrierNeighborhood
      F hF hdet hchar m)

/-- The subgroup identity belongs to the finite-order smooth identity
neighborhood. -/
theorem one_mem_specialFormPreservingContDiffIdentityChartNeighborhood
    (F : Matrix (Fin n) (Fin n) K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (m : ℕ) :
    (1 : specialFormPreservingMatrixSubgroup F) ∈
      specialFormPreservingContDiffIdentityChartNeighborhood
        F hF hdet hchar m := by
  refine ⟨Matrix.specialOrthogonalMatrixIdentity F,
    Matrix.specialOrthogonalMatrixIdentity_mem_contDiffIdentityCarrierNeighborhood
      F hF hdet hchar m, ?_⟩
  exact specialOrthogonalMatrixSetToSpecialSubgroup_identity F

/-- The finite-order smooth units-valued identity neighborhood in the same
skew-adjoint coordinates as its matrix carrier. -/
noncomputable def specialFormPreservingContDiffIdentitySkewAdjointHomeomorph
    (F : Matrix (Fin n) (Fin n) K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (m : ℕ) :
    specialFormPreservingContDiffIdentityChartNeighborhood
        F hF hdet hchar m ≃ₜ
      Matrix.specialOrthogonalContDiffIdentitySkewAdjointNeighborhood
        F hF hdet hchar m :=
  ((specialOrthogonalMatrixSetHomeomorphSpecialSubgroup F).image
    (Matrix.specialOrthogonalContDiffIdentityCarrierNeighborhood
      F hF hdet hchar m)).symm.trans
        (Matrix.specialOrthogonalContDiffIdentityCarrierSkewAdjointHomeomorph
          F hF hdet hchar m)

@[simp]
theorem specialFormPreservingContDiffIdentitySkewAdjointHomeomorph_apply
    (F : Matrix (Fin n) (Fin n) K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (m : ℕ)
    (g : specialFormPreservingContDiffIdentityChartNeighborhood
      F hF hdet hchar m) :
    ((specialFormPreservingContDiffIdentitySkewAdjointHomeomorph
      F hF hdet hchar m g :
        (skewAdjointMatricesLieSubalgebra F).toSubmodule) :
          Matrix (Fin n) (Fin n) K) =
      (Matrix.symmetricFormPreservingContDiffDetOneIdentityChart
        F hF hdet hchar m (g.1.1.1.1 : Matrix (Fin n) (Fin n) K)).snd :=
  rfl

@[simp]
theorem coe_specialFormPreservingContDiffIdentitySkewAdjointHomeomorph_symm_apply
    (F : Matrix (Fin n) (Fin n) K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (m : ℕ)
    (y : Matrix.specialOrthogonalContDiffIdentitySkewAdjointNeighborhood
      F hF hdet hchar m) :
    ((specialFormPreservingContDiffIdentitySkewAdjointHomeomorph
      F hF hdet hchar m).symm y).1.1.1.1 =
      (Matrix.symmetricFormPreservingContDiffDetOneIdentityChart
        F hF hdet hchar m).symm
          (0, (Matrix.symmetricSkewAdjointOperatorKerContinuousLinearEquiv
            F hF).symm y) :=
  rfl

/-- The finite-order smooth units-valued identity chart sends its center to
zero. -/
@[simp]
theorem specialFormPreservingContDiffIdentitySkewAdjointHomeomorph_one
    (F : Matrix (Fin n) (Fin n) K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (m : ℕ) :
    specialFormPreservingContDiffIdentitySkewAdjointHomeomorph
        F hF hdet hchar m
        ⟨1, one_mem_specialFormPreservingContDiffIdentityChartNeighborhood
          F hF hdet hchar m⟩ =
      ⟨0, Matrix.zero_mem_specialOrthogonalContDiffIdentitySkewAdjointNeighborhood
        F hF hdet hchar m⟩ := by
  apply Subtype.ext
  change (specialFormPreservingContDiffIdentitySkewAdjointHomeomorph
    F hF hdet hchar m
      ⟨1, one_mem_specialFormPreservingContDiffIdentityChartNeighborhood
        F hF hdet hchar m⟩ :
          (skewAdjointMatricesLieSubalgebra F).toSubmodule) = 0
  apply Subtype.ext
  rw [specialFormPreservingContDiffIdentitySkewAdjointHomeomorph_apply]
  simp

/-- The finite-order smooth identity neighborhood translated by left
multiplication to a specified special-orthogonal group point. -/
def specialFormPreservingContDiffTranslatedChartNeighborhood
    (F : Matrix (Fin n) (Fin n) K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (m : ℕ)
    (g : specialFormPreservingMatrixSubgroup F) :
    Set (specialFormPreservingMatrixSubgroup F) :=
  Homeomorph.mulLeft g ''
    specialFormPreservingContDiffIdentityChartNeighborhood
      F hF hdet hchar m

/-- Every finite-order smooth translated special-orthogonal neighborhood is
open. -/
theorem isOpen_specialFormPreservingContDiffTranslatedChartNeighborhood
    (F : Matrix (Fin n) (Fin n) K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (m : ℕ)
    (g : specialFormPreservingMatrixSubgroup F) :
    IsOpen (specialFormPreservingContDiffTranslatedChartNeighborhood
      F hF hdet hchar m g) := by
  exact (Homeomorph.mulLeft g).isOpen_image.mpr
    (isOpen_specialFormPreservingContDiffIdentityChartNeighborhood
      F hF hdet hchar m)

/-- The center belongs to its finite-order smooth translated
special-orthogonal neighborhood. -/
theorem self_mem_specialFormPreservingContDiffTranslatedChartNeighborhood
    (F : Matrix (Fin n) (Fin n) K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (m : ℕ)
    (g : specialFormPreservingMatrixSubgroup F) :
    g ∈ specialFormPreservingContDiffTranslatedChartNeighborhood
      F hF hdet hchar m g := by
  refine ⟨1,
    one_mem_specialFormPreservingContDiffIdentityChartNeighborhood
      F hF hdet hchar m, ?_⟩
  exact mul_one g

/-- The finite-order smooth translated neighborhood in the same skew-adjoint
coordinates as the identity chart. -/
noncomputable def
    specialFormPreservingContDiffTranslatedSkewAdjointHomeomorph
    (F : Matrix (Fin n) (Fin n) K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (m : ℕ)
    (g : specialFormPreservingMatrixSubgroup F) :
    specialFormPreservingContDiffTranslatedChartNeighborhood
        F hF hdet hchar m g ≃ₜ
      Matrix.specialOrthogonalContDiffIdentitySkewAdjointNeighborhood
        F hF hdet hchar m :=
  ((Homeomorph.mulLeft g).image
    (specialFormPreservingContDiffIdentityChartNeighborhood
      F hF hdet hchar m)).symm.trans
        (specialFormPreservingContDiffIdentitySkewAdjointHomeomorph
          F hF hdet hchar m)

@[simp]
theorem specialFormPreservingContDiffTranslatedSkewAdjointHomeomorph_apply
    (F : Matrix (Fin n) (Fin n) K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (m : ℕ)
    (g : specialFormPreservingMatrixSubgroup F)
    (x : specialFormPreservingContDiffTranslatedChartNeighborhood
      F hF hdet hchar m g) :
    ((specialFormPreservingContDiffTranslatedSkewAdjointHomeomorph
      F hF hdet hchar m g x :
        (skewAdjointMatricesLieSubalgebra F).toSubmodule) :
          Matrix (Fin n) (Fin n) K) =
      (Matrix.symmetricFormPreservingContDiffDetOneIdentityChart
        F hF hdet hchar m
          ((g⁻¹ * x.1).1.1.1 : Matrix (Fin n) (Fin n) K)).snd :=
  rfl

/-- The finite-order smooth translated skew-adjoint chart sends its center to
zero. -/
@[simp]
theorem specialFormPreservingContDiffTranslatedSkewAdjointHomeomorph_center
    (F : Matrix (Fin n) (Fin n) K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (m : ℕ)
    (g : specialFormPreservingMatrixSubgroup F) :
    specialFormPreservingContDiffTranslatedSkewAdjointHomeomorph
        F hF hdet hchar m g
        ⟨g, self_mem_specialFormPreservingContDiffTranslatedChartNeighborhood
          F hF hdet hchar m g⟩ =
      ⟨0, Matrix.zero_mem_specialOrthogonalContDiffIdentitySkewAdjointNeighborhood
        F hF hdet hchar m⟩ := by
  apply Subtype.ext
  change (specialFormPreservingContDiffTranslatedSkewAdjointHomeomorph
    F hF hdet hchar m g
      ⟨g, self_mem_specialFormPreservingContDiffTranslatedChartNeighborhood
        F hF hdet hchar m g⟩ :
          (skewAdjointMatricesLieSubalgebra F).toSubmodule) = 0
  apply Subtype.ext
  rw [specialFormPreservingContDiffTranslatedSkewAdjointHomeomorph_apply]
  simp

/-- The finite-order smooth translated chart bundled between the full subgroup
and full skew-adjoint coordinate spaces. -/
noncomputable def
    specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph
    (F : Matrix (Fin n) (Fin n) K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (m : ℕ)
    (g : specialFormPreservingMatrixSubgroup F) :
    OpenPartialHomeomorph (specialFormPreservingMatrixSubgroup F)
      (skewAdjointMatricesLieSubalgebra F).toSubmodule :=
  let U : Opens (specialFormPreservingMatrixSubgroup F) :=
    ⟨specialFormPreservingContDiffTranslatedChartNeighborhood
        F hF hdet hchar m g,
      isOpen_specialFormPreservingContDiffTranslatedChartNeighborhood
        F hF hdet hchar m g⟩
  let V : Opens (skewAdjointMatricesLieSubalgebra F).toSubmodule :=
    ⟨Matrix.specialOrthogonalContDiffIdentitySkewAdjointNeighborhood
        F hF hdet hchar m,
      Matrix.isOpen_specialOrthogonalContDiffIdentitySkewAdjointNeighborhood
        F hF hdet hchar m⟩
  let hU : Nonempty U :=
    ⟨g, self_mem_specialFormPreservingContDiffTranslatedChartNeighborhood
      F hF hdet hchar m g⟩
  let hV : Nonempty V :=
    ⟨0, Matrix.zero_mem_specialOrthogonalContDiffIdentitySkewAdjointNeighborhood
      F hF hdet hchar m⟩
  ((U.openPartialHomeomorphSubtypeCoe hU).symm.trans
    (specialFormPreservingContDiffTranslatedSkewAdjointHomeomorph
      F hF hdet hchar m g).toOpenPartialHomeomorph).trans
      (V.openPartialHomeomorphSubtypeCoe hV)

@[simp]
theorem
    specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph_source
    (F : Matrix (Fin n) (Fin n) K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (m : ℕ)
    (g : specialFormPreservingMatrixSubgroup F) :
    (specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph
      F hF hdet hchar m g).source =
        specialFormPreservingContDiffTranslatedChartNeighborhood
          F hF hdet hchar m g := by
  simp [specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph]

@[simp]
theorem
    specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph_target
    (F : Matrix (Fin n) (Fin n) K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (m : ℕ)
    (g : specialFormPreservingMatrixSubgroup F) :
    (specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph
      F hF hdet hchar m g).target =
        Matrix.specialOrthogonalContDiffIdentitySkewAdjointNeighborhood
          F hF hdet hchar m := by
  simp [specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph]

/-- On its source, the finite-order ambient chart is the existing translated
subtype homeomorphism. -/
theorem
    specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph_apply
    (F : Matrix (Fin n) (Fin n) K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (m : ℕ)
    (g : specialFormPreservingMatrixSubgroup F)
    (x : specialFormPreservingContDiffTranslatedChartNeighborhood
      F hF hdet hchar m g) :
    specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph
        F hF hdet hchar m g x.1 =
      (specialFormPreservingContDiffTranslatedSkewAdjointHomeomorph
        F hF hdet hchar m g x :
          (skewAdjointMatricesLieSubalgebra F).toSubmodule) := by
  let U : Opens (specialFormPreservingMatrixSubgroup F) :=
    ⟨specialFormPreservingContDiffTranslatedChartNeighborhood
        F hF hdet hchar m g,
      isOpen_specialFormPreservingContDiffTranslatedChartNeighborhood
        F hF hdet hchar m g⟩
  let V : Opens (skewAdjointMatricesLieSubalgebra F).toSubmodule :=
    ⟨Matrix.specialOrthogonalContDiffIdentitySkewAdjointNeighborhood
        F hF hdet hchar m,
      Matrix.isOpen_specialOrthogonalContDiffIdentitySkewAdjointNeighborhood
        F hF hdet hchar m⟩
  let hU : Nonempty U :=
    ⟨g, self_mem_specialFormPreservingContDiffTranslatedChartNeighborhood
      F hF hdet hchar m g⟩
  let hV : Nonempty V :=
    ⟨0, Matrix.zero_mem_specialOrthogonalContDiffIdentitySkewAdjointNeighborhood
      F hF hdet hchar m⟩
  change (V.openPartialHomeomorphSubtypeCoe hV) ((
    specialFormPreservingContDiffTranslatedSkewAdjointHomeomorph
      F hF hdet hchar m g)
        ((U.openPartialHomeomorphSubtypeCoe hU).symm x.1)) = _
  have hx : x.1 ∈ (U.openPartialHomeomorphSubtypeCoe hU).target := by
    rw [U.openPartialHomeomorphSubtypeCoe_target]
    exact x.2
  have hinv : (U.openPartialHomeomorphSubtypeCoe hU).symm x.1 = x := by
    apply Subtype.ext
    exact (U.openPartialHomeomorphSubtypeCoe hU).right_inv hx
  rw [hinv]
  rfl

/-- On the finite-order target, the inverse ambient translated chart is left
multiplication by its center composed with the identity-chart inverse. -/
theorem
    coe_specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph_symm_apply
    (F : Matrix (Fin n) (Fin n) K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (m : ℕ)
    (g : specialFormPreservingMatrixSubgroup F)
    (y : Matrix.specialOrthogonalContDiffIdentitySkewAdjointNeighborhood
      F hF hdet hchar m) :
    ((specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph
      F hF hdet hchar m g).symm y.1).1.1.1 =
      (g.1.1.1 : Matrix (Fin n) (Fin n) K) *
        (Matrix.symmetricFormPreservingContDiffDetOneIdentityChart
          F hF hdet hchar m).symm
            (0, (Matrix.symmetricSkewAdjointOperatorKerContinuousLinearEquiv
              F hF).symm y) := by
  let A :=
    specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph
      F hF hdet hchar m g
  let H := specialFormPreservingContDiffTranslatedSkewAdjointHomeomorph
    F hF hdet hchar m g
  let x := H.symm y
  have hxsource : x.1 ∈ A.source := by
    rw [specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph_source]
    exact x.2
  have happly : A x.1 = y.1 := by
    rw [show A x.1 = (H x :
        (skewAdjointMatricesLieSubalgebra F).toSubmodule) by
      exact
        specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph_apply
          F hF hdet hchar m g x]
    exact congrArg Subtype.val (H.apply_symm_apply y)
  have hinv : A.symm y.1 = x.1 := by
    rw [← happly]
    exact A.left_inv hxsource
  rw [hinv]
  rfl

/-- Every subgroup point lies in the source of its centered finite-order
ambient chart. -/
theorem
    self_mem_specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph_source
    (F : Matrix (Fin n) (Fin n) K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (m : ℕ)
    (g : specialFormPreservingMatrixSubgroup F) :
    g ∈ (specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph
      F hF hdet hchar m g).source := by
  rw [specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph_source]
  exact self_mem_specialFormPreservingContDiffTranslatedChartNeighborhood
    F hF hdet hchar m g

/-- The finite-order ambient chart sends its center to zero. -/
@[simp]
theorem
    specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph_center
    (F : Matrix (Fin n) (Fin n) K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (m : ℕ)
    (g : specialFormPreservingMatrixSubgroup F) :
    specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph
      F hF hdet hchar m g g = 0 := by
  rw [show g = (⟨g,
    self_mem_specialFormPreservingContDiffTranslatedChartNeighborhood
      F hF hdet hchar m g⟩ :
        specialFormPreservingContDiffTranslatedChartNeighborhood
          F hF hdet hchar m g).1 by rfl,
    specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph_apply]
  exact congrArg Subtype.val
    (specialFormPreservingContDiffTranslatedSkewAdjointHomeomorph_center
      F hF hdet hchar m g)

/-- The sources of the centered finite-order ambient charts cover the
special-orthogonal subgroup. -/
theorem
    iUnion_specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph_source
    (F : Matrix (Fin n) (Fin n) K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (m : ℕ) :
    (⋃ g : specialFormPreservingMatrixSubgroup F,
      (specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph
        F hF hdet hchar m g).source) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro g
  rw [Set.mem_iUnion]
  exact ⟨g,
    self_mem_specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph_source
      F hF hdet hchar m g⟩

/-- The finite-order smooth special-orthogonal charts collected as an explicit
parameterized charted space, not a global instance. -/
@[implicit_reducible]
noncomputable def specialFormPreservingContDiffChartedSpace
    (F : Matrix (Fin n) (Fin n) K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (m : ℕ) :
    ChartedSpace (skewAdjointMatricesLieSubalgebra F).toSubmodule
      (specialFormPreservingMatrixSubgroup F) where
  atlas := Set.range fun g =>
    specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph
      F hF hdet hchar m g
  chartAt g :=
    specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph
      F hF hdet hchar m g
  mem_chart_source g :=
    self_mem_specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph_source
      F hF hdet hchar m g
  chart_mem_atlas g := ⟨g, rfl⟩

@[simp]
theorem specialFormPreservingContDiffChartedSpace_chartAt
    (F : Matrix (Fin n) (Fin n) K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (m : ℕ)
    (g : specialFormPreservingMatrixSubgroup F) :
    @chartAt (skewAdjointMatricesLieSubalgebra F).toSubmodule _
      (specialFormPreservingMatrixSubgroup F) _
      (specialFormPreservingContDiffChartedSpace F hF hdet hchar m) g =
        specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph
          F hF hdet hchar m g :=
  rfl

@[simp]
theorem specialFormPreservingContDiffChartedSpace_atlas
    (F : Matrix (Fin n) (Fin n) K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (m : ℕ) :
    @atlas (skewAdjointMatricesLieSubalgebra F).toSubmodule _
      (specialFormPreservingMatrixSubgroup F) _
      (specialFormPreservingContDiffChartedSpace F hF hdet hchar m) =
        Set.range fun g =>
          specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph
            F hF hdet hchar m g :=
  rfl

/-- A finite-order translated chart is the finite-order identity chart after
translating its argument back to the identity. -/
theorem
    specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph_apply_eq_identity
    (F : Matrix (Fin n) (Fin n) K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (m : ℕ)
    (g x : specialFormPreservingMatrixSubgroup F)
    (hx : x ∈
      (specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph
        F hF hdet hchar m g).source) :
    specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph
        F hF hdet hchar m g x =
      specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph
        F hF hdet hchar m 1 (g⁻¹ * x) := by
  rw [specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph_source]
    at hx
  rcases hx with ⟨z, hz, hzx⟩
  have hzx' : g * z = x := hzx
  have hshift : g⁻¹ * x = z := by
    rw [← hzx']
    simp
  have hshift_mem : g⁻¹ * x ∈
      specialFormPreservingContDiffIdentityChartNeighborhood
        F hF hdet hchar m := by
    rwa [hshift]
  have hshift_mem_one : g⁻¹ * x ∈
      specialFormPreservingContDiffTranslatedChartNeighborhood
        F hF hdet hchar m 1 := by
    exact ⟨g⁻¹ * x, hshift_mem, one_mul _⟩
  let xs : specialFormPreservingContDiffTranslatedChartNeighborhood
      F hF hdet hchar m g :=
    ⟨x, ⟨z, hz, hzx⟩⟩
  let ys : specialFormPreservingContDiffTranslatedChartNeighborhood
      F hF hdet hchar m 1 :=
    ⟨g⁻¹ * x, hshift_mem_one⟩
  rw [show
    specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph
        F hF hdet hchar m g x =
      specialFormPreservingContDiffTranslatedSkewAdjointHomeomorph
        F hF hdet hchar m g xs by
    exact
      specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph_apply
        F hF hdet hchar m g xs]
  rw [show
    specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph
        F hF hdet hchar m 1 (g⁻¹ * x) =
      specialFormPreservingContDiffTranslatedSkewAdjointHomeomorph
        F hF hdet hchar m 1 ys by
    exact
      specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph_apply
        F hF hdet hchar m 1 ys]
  apply Subtype.ext
  rw [specialFormPreservingContDiffTranslatedSkewAdjointHomeomorph_apply,
    specialFormPreservingContDiffTranslatedSkewAdjointHomeomorph_apply]
  simp [xs, ys]

/-- The finite-order coordinate transition from the chart centered at `g` to
the chart centered at `h`. -/
noncomputable def specialFormPreservingContDiffSkewAdjointTransition
    (F : Matrix (Fin n) (Fin n) K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (m : ℕ)
    (g h : specialFormPreservingMatrixSubgroup F) :
    OpenPartialHomeomorph (skewAdjointMatricesLieSubalgebra F).toSubmodule
      (skewAdjointMatricesLieSubalgebra F).toSubmodule :=
  (specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph
    F hF hdet hchar m g).symm.trans
      (specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph
        F hF hdet hchar m h)

@[simp]
theorem specialFormPreservingContDiffSkewAdjointTransition_source
    (F : Matrix (Fin n) (Fin n) K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (m : ℕ)
    (g h : specialFormPreservingMatrixSubgroup F) :
    (specialFormPreservingContDiffSkewAdjointTransition
      F hF hdet hchar m g h).source =
      Matrix.specialOrthogonalContDiffIdentitySkewAdjointNeighborhood
          F hF hdet hchar m ∩
        (specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph
          F hF hdet hchar m g).symm ⁻¹'
            specialFormPreservingContDiffTranslatedChartNeighborhood
              F hF hdet hchar m h := by
  simp [specialFormPreservingContDiffSkewAdjointTransition]

/-- On its overlap, a finite-order transition is the finite-order identity
chart applied after left translation of the represented point. -/
theorem specialFormPreservingContDiffSkewAdjointTransition_apply
    (F : Matrix (Fin n) (Fin n) K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (m : ℕ)
    (g h : specialFormPreservingMatrixSubgroup F)
    (y : (skewAdjointMatricesLieSubalgebra F).toSubmodule)
    (hy : y ∈ (specialFormPreservingContDiffSkewAdjointTransition
      F hF hdet hchar m g h).source) :
    specialFormPreservingContDiffSkewAdjointTransition
        F hF hdet hchar m g h y =
      specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph
        F hF hdet hchar m 1
          (h⁻¹ *
            (specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph
              F hF hdet hchar m g).symm y) := by
  rw [specialFormPreservingContDiffSkewAdjointTransition,
    OpenPartialHomeomorph.trans_source] at hy
  rw [specialFormPreservingContDiffSkewAdjointTransition,
    OpenPartialHomeomorph.trans_apply]
  exact
    specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph_apply_eq_identity
      F hF hdet hchar m h _ hy.2

/-- Every finite-order coordinate transition is smooth to the selected order
on its overlap source. -/
theorem contDiffOn_specialFormPreservingContDiffSkewAdjointTransition
    (F : Matrix (Fin n) (Fin n) K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (m : ℕ)
    (g h : specialFormPreservingMatrixSubgroup F) :
    ContDiffOn K m
      (specialFormPreservingContDiffSkewAdjointTransition
        F hF hdet hchar m g h)
      (specialFormPreservingContDiffSkewAdjointTransition
        F hF hdet hchar m g h).source := by
  let e := Matrix.symmetricSkewAdjointOperatorKerContinuousLinearEquiv F hF
  let c : Matrix (Fin n) (Fin n) K :=
    (h⁻¹).1.1.1 * g.1.1.1
  let invCoord : (skewAdjointMatricesLieSubalgebra F).toSubmodule →
      Matrix (Fin n) (Fin n) K := fun y ↦
    (Matrix.symmetricFormPreservingContDiffDetOneIdentityChart
      F hF hdet hchar m).symm (0, e.symm y)
  let forwardCoord : Matrix (Fin n) (Fin n) K →
      (skewAdjointMatricesLieSubalgebra F).toSubmodule := fun x ↦
    e (Matrix.symmetricFormPreservingContDiffDetOneIdentityChart
      F hF hdet hchar m x).snd
  let s := (specialFormPreservingContDiffSkewAdjointTransition
    F hF hdet hchar m g h).source
  have hsV : s ⊆
      Matrix.specialOrthogonalContDiffIdentitySkewAdjointNeighborhood
        F hF hdet hchar m := by
    intro y hy
    change y ∈ (specialFormPreservingContDiffSkewAdjointTransition
      F hF hdet hchar m g h).source at hy
    rw [specialFormPreservingContDiffSkewAdjointTransition_source] at hy
    exact hy.1
  have hinv : ContDiffOn K m invCoord s := by
    exact
      (Matrix.contDiffOn_specialOrthogonalContDiffIdentityZeroFiberCoordinate_symm
        F hF hdet hchar m).mono hsV
  have hshift : ContDiffOn K m (fun y ↦ c * invCoord y) s :=
    contDiff_const.contDiffOn.mul hinv
  have hchart : ContDiff K m
      (Matrix.symmetricFormPreservingContDiffDetOneIdentityChart
        F hF hdet hchar m) := by
    simpa [Matrix.symmetricFormPreservingContDiffDetOneIdentityChart,
      Matrix.symmetricFormPreservingContDiffIdentityChart] using
        (Matrix.contDiff_symmetricFormPreservingIdentityChart
          F hF hdet hchar).of_le
            (show (m : WithTop ℕ∞) ≤ ⊤ by simp)
  have hfwd : ContDiff K m forwardCoord := by
    exact e.contDiff.comp (contDiff_snd.comp hchart)
  have hcomp : ContDiffOn K m (fun y ↦ forwardCoord (c * invCoord y)) s := by
    simpa only [Function.comp_apply] using hfwd.comp_contDiffOn hshift
  apply hcomp.congr
  intro y hy
  change y ∈ (specialFormPreservingContDiffSkewAdjointTransition
    F hF hdet hchar m g h).source at hy
  rw [specialFormPreservingContDiffSkewAdjointTransition_apply
    F hF hdet hchar m g h y hy]
  rw [specialFormPreservingContDiffSkewAdjointTransition_source] at hy
  let ys : Matrix.specialOrthogonalContDiffIdentitySkewAdjointNeighborhood
      F hF hdet hchar m := ⟨y, hy.1⟩
  have hsymm :=
    coe_specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph_symm_apply
      F hF hdet hchar m g ys
  let x :=
    (specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph
      F hF hdet hchar m g).symm y
  have hx_h : x ∈
      specialFormPreservingContDiffTranslatedChartNeighborhood
        F hF hdet hchar m h := hy.2
  rcases hx_h with ⟨z, hz, hzx⟩
  have hshift_eq : h⁻¹ * x = z := by
    rw [← hzx]
    simp
  have hq_identity : h⁻¹ * x ∈
      specialFormPreservingContDiffIdentityChartNeighborhood
        F hF hdet hchar m := by
    rwa [hshift_eq]
  have hq : h⁻¹ * x ∈
      specialFormPreservingContDiffTranslatedChartNeighborhood
        F hF hdet hchar m 1 :=
    ⟨h⁻¹ * x, hq_identity, one_mul _⟩
  let q : specialFormPreservingContDiffTranslatedChartNeighborhood
      F hF hdet hchar m 1 := ⟨h⁻¹ * x, hq⟩
  rw [show
    specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph
        F hF hdet hchar m 1 (h⁻¹ * x) =
      (specialFormPreservingContDiffTranslatedSkewAdjointHomeomorph
        F hF hdet hchar m 1 q :
          (skewAdjointMatricesLieSubalgebra F).toSubmodule) by
    exact
      specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph_apply
        F hF hdet hchar m 1 q]
  apply Subtype.ext
  rw [specialFormPreservingContDiffTranslatedSkewAdjointHomeomorph_apply]
  simp only [forwardCoord, e,
    Matrix.coe_symmetricSkewAdjointOperatorKerContinuousLinearEquiv_apply]
  apply congrArg
  apply congrArg
  apply congrArg
  simp only [inv_one, one_mul]
  change ((h⁻¹ * x).1.1.1 : Matrix (Fin n) (Fin n) K) = c * invCoord y
  change (h⁻¹).1.1.1 * x.1.1.1 = c * invCoord y
  rw [hsymm]
  simp only [c, invCoord, e, ys, mul_assoc]

/-- Every finite-order coordinate transition belongs to the corresponding
smooth structure groupoid. -/
theorem specialFormPreservingContDiffSkewAdjointTransition_mem_contDiffGroupoid
    (F : Matrix (Fin n) (Fin n) K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (m : ℕ)
    (g h : specialFormPreservingMatrixSubgroup F) :
    specialFormPreservingContDiffSkewAdjointTransition
        F hF hdet hchar m g h ∈
      contDiffGroupoid m
        (modelWithCornersSelf K
          (skewAdjointMatricesLieSubalgebra F).toSubmodule) := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  constructor
  · simpa [contDiffPregroupoid] using
      contDiffOn_specialFormPreservingContDiffSkewAdjointTransition
        F hF hdet hchar m g h
  · simpa [contDiffPregroupoid,
      specialFormPreservingContDiffSkewAdjointTransition] using
      contDiffOn_specialFormPreservingContDiffSkewAdjointTransition
        F hF hdet hchar m h g

/-- Every pair of charts in the explicit finite-order atlas is compatible in
the corresponding smooth structure groupoid. This theorem does not install a
charted-space or groupoid instance. -/
theorem specialFormPreservingContDiffChartedSpace_compatible
    (F : Matrix (Fin n) (Fin n) K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (m : ℕ)
    {e e' : OpenPartialHomeomorph
      (specialFormPreservingMatrixSubgroup F)
      (skewAdjointMatricesLieSubalgebra F).toSubmodule}
    (he : e ∈ @atlas (skewAdjointMatricesLieSubalgebra F).toSubmodule _
      (specialFormPreservingMatrixSubgroup F) _
      (specialFormPreservingContDiffChartedSpace F hF hdet hchar m))
    (he' : e' ∈ @atlas (skewAdjointMatricesLieSubalgebra F).toSubmodule _
      (specialFormPreservingMatrixSubgroup F) _
      (specialFormPreservingContDiffChartedSpace F hF hdet hchar m)) :
    e.symm.trans e' ∈
      contDiffGroupoid m
        (modelWithCornersSelf K
          (skewAdjointMatricesLieSubalgebra F).toSubmodule) := by
  rw [specialFormPreservingContDiffChartedSpace_atlas] at he he'
  rcases he with ⟨g, rfl⟩
  rcases he' with ⟨h, rfl⟩
  exact
    specialFormPreservingContDiffSkewAdjointTransition_mem_contDiffGroupoid
      F hF hdet hchar m g h

/-- The explicit finite-order charted space carries the corresponding smooth
structure groupoid. This is a parameterized value, not a registered instance. -/
@[implicit_reducible]
noncomputable def specialFormPreservingContDiffHasGroupoid
    (F : Matrix (Fin n) (Fin n) K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (m : ℕ) :
    @HasGroupoid
      (skewAdjointMatricesLieSubalgebra F).toSubmodule _
      (specialFormPreservingMatrixSubgroup F) _
      (specialFormPreservingContDiffChartedSpace F hF hdet hchar m)
      (contDiffGroupoid m
        (modelWithCornersSelf K
          (skewAdjointMatricesLieSubalgebra F).toSubmodule)) := by
  letI : ChartedSpace (skewAdjointMatricesLieSubalgebra F).toSubmodule
      (specialFormPreservingMatrixSubgroup F) :=
    specialFormPreservingContDiffChartedSpace F hF hdet hchar m
  refine { compatible := ?_ }
  intro e e' he he'
  exact specialFormPreservingContDiffChartedSpace_compatible
    F hF hdet hchar m he he'

/-- The explicit finite-order chart and groupoid values define a finite-order
real/complex manifold value. This is not a registered instance. -/
@[implicit_reducible]
noncomputable def specialFormPreservingContDiffIsManifold
    (F : Matrix (Fin n) (Fin n) K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (m : ℕ) :
    @IsManifold K _
      (skewAdjointMatricesLieSubalgebra F).toSubmodule _ _
      (skewAdjointMatricesLieSubalgebra F).toSubmodule _
      (modelWithCornersSelf K
        (skewAdjointMatricesLieSubalgebra F).toSubmodule)
      m (specialFormPreservingMatrixSubgroup F) _
      (specialFormPreservingContDiffChartedSpace F hF hdet hchar m) := by
  letI : ChartedSpace (skewAdjointMatricesLieSubalgebra F).toSubmodule
      (specialFormPreservingMatrixSubgroup F) :=
    specialFormPreservingContDiffChartedSpace F hF hdet hchar m
  let gr := specialFormPreservingContDiffHasGroupoid F hF hdet hchar m
  exact { gr with }

/-- At first order, the identity tangent model of the explicit manifold is
continuously linearly equivalent to the skew-adjoint matrix submodule. -/
noncomputable def specialFormPreservingContDiffIdentityTangentEquiv
    (F : Matrix (Fin n) (Fin n) K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) :
    @TangentSpace K _
        (skewAdjointMatricesLieSubalgebra F).toSubmodule _ _
        (skewAdjointMatricesLieSubalgebra F).toSubmodule _
        (modelWithCornersSelf K
          (skewAdjointMatricesLieSubalgebra F).toSubmodule)
        (specialFormPreservingMatrixSubgroup F) _
        (specialFormPreservingContDiffChartedSpace F hF hdet hchar 1)
        (1 : specialFormPreservingMatrixSubgroup F) ≃L[K]
      (skewAdjointMatricesLieSubalgebra F).toSubmodule := by
  letI : ChartedSpace (skewAdjointMatricesLieSubalgebra F).toSubmodule
      (specialFormPreservingMatrixSubgroup F) :=
    specialFormPreservingContDiffChartedSpace F hF hdet hchar 1
  letI : IsManifold
      (modelWithCornersSelf K
        (skewAdjointMatricesLieSubalgebra F).toSubmodule) 1
      (specialFormPreservingMatrixSubgroup F) :=
    specialFormPreservingContDiffIsManifold F hF hdet hchar 1
  change (skewAdjointMatricesLieSubalgebra F).toSubmodule ≃L[K]
    (skewAdjointMatricesLieSubalgebra F).toSubmodule
  exact ContinuousLinearEquiv.refl K _

/-- Passing a skew-adjoint matrix into the identity tangent model and back
preserves its ambient matrix. -/
@[simp]
theorem coe_specialFormPreservingContDiffIdentityTangentEquiv_apply_symm
    (F : Matrix (Fin n) (Fin n) K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2)
    (X : (skewAdjointMatricesLieSubalgebra F).toSubmodule) :
    (((specialFormPreservingContDiffIdentityTangentEquiv F hF hdet hchar)
      ((specialFormPreservingContDiffIdentityTangentEquiv
        F hF hdet hchar).symm X) :
        (skewAdjointMatricesLieSubalgebra F).toSubmodule) :
      Matrix (Fin n) (Fin n) K) = X := by
  simp

/-- The tangent space at any point of the common smooth manifold is the shared
skew-adjoint model, exposed as a continuous linear equivalence. -/
noncomputable def specialFormPreservingSmoothTangentModelEquiv
    (F : Matrix (Fin n) (Fin n) K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2)
    (x : specialFormPreservingMatrixSubgroup F) :
    letI : ChartedSpace (skewAdjointMatricesLieSubalgebra F).toSubmodule
        (specialFormPreservingMatrixSubgroup F) :=
      specialFormPreservingSmoothChartedSpace F hF hdet hchar
    letI : IsManifold
        (modelWithCornersSelf K
          (skewAdjointMatricesLieSubalgebra F).toSubmodule)
        (∞ : WithTop ℕ∞) (specialFormPreservingMatrixSubgroup F) :=
      specialFormPreservingSmoothIsManifold F hF hdet hchar
    TangentSpace
        (modelWithCornersSelf K
          (skewAdjointMatricesLieSubalgebra F).toSubmodule) x ≃L[K]
      (skewAdjointMatricesLieSubalgebra F).toSubmodule := by
  letI : ChartedSpace (skewAdjointMatricesLieSubalgebra F).toSubmodule
      (specialFormPreservingMatrixSubgroup F) :=
    specialFormPreservingSmoothChartedSpace F hF hdet hchar
  letI : IsManifold
      (modelWithCornersSelf K
        (skewAdjointMatricesLieSubalgebra F).toSubmodule)
      (∞ : WithTop ℕ∞) (specialFormPreservingMatrixSubgroup F) :=
    specialFormPreservingSmoothIsManifold F hF hdet hchar
  change (skewAdjointMatricesLieSubalgebra F).toSubmodule ≃L[K]
    (skewAdjointMatricesLieSubalgebra F).toSubmodule
  exact ContinuousLinearEquiv.refl K _

/-- In the shared skew-adjoint tangent model, common smooth fixed-left tangent
transport is the identity continuous linear map. -/
theorem specialFormPreservingSmoothLeftMulTangentEquiv_model
    (F : Matrix (Fin n) (Fin n) K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2)
    (a x : specialFormPreservingMatrixSubgroup F) :
    letI : ChartedSpace (skewAdjointMatricesLieSubalgebra F).toSubmodule
        (specialFormPreservingMatrixSubgroup F) :=
      specialFormPreservingSmoothChartedSpace F hF hdet hchar
    letI : IsManifold
        (modelWithCornersSelf K
          (skewAdjointMatricesLieSubalgebra F).toSubmodule)
        (∞ : WithTop ℕ∞) (specialFormPreservingMatrixSubgroup F) :=
      specialFormPreservingSmoothIsManifold F hF hdet hchar
    (specialFormPreservingSmoothTangentModelEquiv
        F hF hdet hchar (a * x)).toContinuousLinearMap.comp
      ((specialFormPreservingSmoothLeftMulTangentEquiv
          F hF hdet hchar a x).toContinuousLinearMap.comp
        (specialFormPreservingSmoothTangentModelEquiv
          F hF hdet hchar x).symm.toContinuousLinearMap) =
      ContinuousLinearMap.id K
        (skewAdjointMatricesLieSubalgebra F).toSubmodule := by
  letI : ChartedSpace (skewAdjointMatricesLieSubalgebra F).toSubmodule
      (specialFormPreservingMatrixSubgroup F) :=
    specialFormPreservingSmoothChartedSpace F hF hdet hchar
  letI : IsManifold
      (modelWithCornersSelf K
        (skewAdjointMatricesLieSubalgebra F).toSubmodule)
      (∞ : WithTop ℕ∞) (specialFormPreservingMatrixSubgroup F) :=
    specialFormPreservingSmoothIsManifold F hF hdet hchar
  change mfderiv
    (modelWithCornersSelf K
      (skewAdjointMatricesLieSubalgebra F).toSubmodule)
    (modelWithCornersSelf K
      (skewAdjointMatricesLieSubalgebra F).toSubmodule)
    (fun y ↦ a * y) x =
      ContinuousLinearMap.id K
        (skewAdjointMatricesLieSubalgebra F).toSubmodule
  apply HasMFDerivAt.mfderiv
  rw [HasMFDerivAt]
  constructor
  · fun_prop
  · let A :=
      specialFormPreservingSmoothTranslatedSkewAdjointOpenPartialHomeomorph
        F hF hdet hchar
    have hsource_x : x ∈ (A x).source :=
      self_mem_specialFormPreservingSmoothTranslatedSkewAdjointOpenPartialHomeomorph_source
        F hF hdet hchar x
    rw [writtenInExtChartAt, extChartAt_coe, extChartAt_coe_symm]
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Set.range_id]
    simp only [specialFormPreservingSmoothChartedSpace_chartAt]
    apply (hasFDerivAt_id _).hasFDerivWithinAt.congr_of_eventuallyEq
    · rw [nhdsWithin_univ]
      filter_upwards [(A x).open_target.mem_nhds ((A x).map_source hsource_x)]
        with y hy
      simp only [Function.comp_apply, id_eq]
      exact specialFormPreservingSmooth_left_mul_coordinate
        F hF hdet hchar a x y hy
    · simp only [Function.comp_apply, id_eq, extChartAt_coe,
        modelWithCornersSelf_coe,
        specialFormPreservingSmoothChartedSpace_chartAt]
      exact specialFormPreservingSmooth_left_mul_coordinate
        F hF hdet hchar a x ((A x) x) ((A x).map_source hsource_x)

/-- In centered finite-order charts, left multiplication has the identity
coordinate map at every source point. -/
theorem specialFormPreservingContDiff_left_mul_coordinate_at
    (F : Matrix (Fin n) (Fin n) K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (m : ℕ)
    (a x : specialFormPreservingMatrixSubgroup F)
    (y : (skewAdjointMatricesLieSubalgebra F).toSubmodule)
    (hy : y ∈
      (specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph
        F hF hdet hchar m x).target) :
    specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph
        F hF hdet hchar m (a * x)
        (a *
          (specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph
            F hF hdet hchar m x).symm y) = y := by
  let A := specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph
    F hF hdet hchar m
  have hx_source : (A x).symm y ∈ (A x).source :=
    (A x).symm.map_source hy
  have hax_source : a * (A x).symm y ∈ (A (a * x)).source := by
    rw [specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph_source]
    rw [specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph_source]
      at hx_source
    rcases hx_source with ⟨z, hz, hzx⟩
    refine ⟨z, hz, ?_⟩
    rw [← hzx]
    change (a * x) * z = a * (x * z)
    exact mul_assoc a x z
  rw [specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph_apply_eq_identity
    F hF hdet hchar m (a * x) _ hax_source]
  rw [show (a * x)⁻¹ * (a * (A x).symm y) = x⁻¹ * (A x).symm y by
    simp [mul_assoc]]
  rw [← specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph_apply_eq_identity
    F hF hdet hchar m x _ hx_source]
  exact (A x).right_inv hy

/-- With the explicit order-one manifold values installed locally, left
multiplication is continuously differentiable at every source point. -/
theorem contMDiffAt_specialFormPreservingContDiff_left_mul
    (F : Matrix (Fin n) (Fin n) K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2)
    (a x : specialFormPreservingMatrixSubgroup F) :
    letI : ChartedSpace (skewAdjointMatricesLieSubalgebra F).toSubmodule
        (specialFormPreservingMatrixSubgroup F) :=
      specialFormPreservingContDiffChartedSpace F hF hdet hchar 1
    letI : IsManifold
        (modelWithCornersSelf K
          (skewAdjointMatricesLieSubalgebra F).toSubmodule) 1
        (specialFormPreservingMatrixSubgroup F) :=
      specialFormPreservingContDiffIsManifold F hF hdet hchar 1
    ContMDiffAt
      (modelWithCornersSelf K
        (skewAdjointMatricesLieSubalgebra F).toSubmodule)
      (modelWithCornersSelf K
        (skewAdjointMatricesLieSubalgebra F).toSubmodule)
      1 (fun y ↦ a * y) x := by
  letI : ChartedSpace (skewAdjointMatricesLieSubalgebra F).toSubmodule
      (specialFormPreservingMatrixSubgroup F) :=
    specialFormPreservingContDiffChartedSpace F hF hdet hchar 1
  letI : IsManifold
      (modelWithCornersSelf K
        (skewAdjointMatricesLieSubalgebra F).toSubmodule) 1
      (specialFormPreservingMatrixSubgroup F) :=
    specialFormPreservingContDiffIsManifold F hF hdet hchar 1
  change ContMDiffAt
    (modelWithCornersSelf K
      (skewAdjointMatricesLieSubalgebra F).toSubmodule)
    (modelWithCornersSelf K
      (skewAdjointMatricesLieSubalgebra F).toSubmodule)
    1 (fun y ↦ a * y) x
  let A := specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph
    F hF hdet hchar 1
  have hsource_x : x ∈ (A x).source :=
    self_mem_specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph_source
      F hF hdet hchar 1 x
  have hsource_ax : a * x ∈ (A (a * x)).source :=
    self_mem_specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph_source
      F hF hdet hchar 1 (a * x)
  rw [contMDiffAt_iff_of_mem_source hsource_x hsource_ax]
  constructor
  · fun_prop
  · rw [extChartAt_coe, extChartAt_coe_symm]
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Set.range_id]
    simp only [specialFormPreservingContDiffChartedSpace_chartAt]
    apply contDiffAt_id.contDiffWithinAt.congr_of_eventuallyEq
    · rw [nhdsWithin_univ]
      filter_upwards [(A x).open_target.mem_nhds ((A x).map_source hsource_x)]
        with y hy
      exact specialFormPreservingContDiff_left_mul_coordinate_at
        F hF hdet hchar 1 a x y hy
    · exact specialFormPreservingContDiff_left_mul_coordinate_at
        F hF hdet hchar 1 a x ((A x) x) ((A x).map_source hsource_x)

/-- In centered order-one charts, the derivative of left multiplication at
every source point is the identity continuous linear map. -/
theorem hasMFDerivAt_specialFormPreservingContDiff_left_mul
    (F : Matrix (Fin n) (Fin n) K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2)
    (a x : specialFormPreservingMatrixSubgroup F) :
    letI : ChartedSpace (skewAdjointMatricesLieSubalgebra F).toSubmodule
        (specialFormPreservingMatrixSubgroup F) :=
      specialFormPreservingContDiffChartedSpace F hF hdet hchar 1
    letI : IsManifold
        (modelWithCornersSelf K
          (skewAdjointMatricesLieSubalgebra F).toSubmodule) 1
        (specialFormPreservingMatrixSubgroup F) :=
      specialFormPreservingContDiffIsManifold F hF hdet hchar 1
    HasMFDerivAt
      (modelWithCornersSelf K
        (skewAdjointMatricesLieSubalgebra F).toSubmodule)
      (modelWithCornersSelf K
        (skewAdjointMatricesLieSubalgebra F).toSubmodule)
      (fun y ↦ a * y) x
      (ContinuousLinearMap.id K
        (skewAdjointMatricesLieSubalgebra F).toSubmodule) := by
  letI : ChartedSpace (skewAdjointMatricesLieSubalgebra F).toSubmodule
      (specialFormPreservingMatrixSubgroup F) :=
    specialFormPreservingContDiffChartedSpace F hF hdet hchar 1
  letI : IsManifold
      (modelWithCornersSelf K
        (skewAdjointMatricesLieSubalgebra F).toSubmodule) 1
      (specialFormPreservingMatrixSubgroup F) :=
    specialFormPreservingContDiffIsManifold F hF hdet hchar 1
  change HasMFDerivAt
    (modelWithCornersSelf K
      (skewAdjointMatricesLieSubalgebra F).toSubmodule)
    (modelWithCornersSelf K
      (skewAdjointMatricesLieSubalgebra F).toSubmodule)
    (fun y ↦ a * y) x
    (ContinuousLinearMap.id K
      (skewAdjointMatricesLieSubalgebra F).toSubmodule)
  let A := specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph
    F hF hdet hchar 1
  have hsource_x : x ∈ (A x).source :=
    self_mem_specialFormPreservingContDiffTranslatedSkewAdjointOpenPartialHomeomorph_source
      F hF hdet hchar 1 x
  rw [HasMFDerivAt]
  constructor
  · fun_prop
  · rw [writtenInExtChartAt, extChartAt_coe, extChartAt_coe_symm]
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Set.range_id]
    simp only [specialFormPreservingContDiffChartedSpace_chartAt]
    apply (hasFDerivAt_id _).hasFDerivWithinAt.congr_of_eventuallyEq
    · rw [nhdsWithin_univ]
      filter_upwards [(A x).open_target.mem_nhds ((A x).map_source hsource_x)]
        with y hy
      simp only [Function.comp_apply, id_eq]
      exact specialFormPreservingContDiff_left_mul_coordinate_at
        F hF hdet hchar 1 a x y hy
    · simp only [Function.comp_apply, id_eq, extChartAt_coe,
        modelWithCornersSelf_coe,
        specialFormPreservingContDiffChartedSpace_chartAt]
      exact specialFormPreservingContDiff_left_mul_coordinate_at
        F hF hdet hchar 1 a x ((A x) x) ((A x).map_source hsource_x)

/-- The explicit order-one manifold derivative of left multiplication at
every source point is the identity model map. -/
theorem mfderiv_specialFormPreservingContDiff_left_mul
    (F : Matrix (Fin n) (Fin n) K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2)
    (a x : specialFormPreservingMatrixSubgroup F) :
    letI : ChartedSpace (skewAdjointMatricesLieSubalgebra F).toSubmodule
        (specialFormPreservingMatrixSubgroup F) :=
      specialFormPreservingContDiffChartedSpace F hF hdet hchar 1
    letI : IsManifold
        (modelWithCornersSelf K
          (skewAdjointMatricesLieSubalgebra F).toSubmodule) 1
        (specialFormPreservingMatrixSubgroup F) :=
      specialFormPreservingContDiffIsManifold F hF hdet hchar 1
    mfderiv
      (modelWithCornersSelf K
        (skewAdjointMatricesLieSubalgebra F).toSubmodule)
      (modelWithCornersSelf K
        (skewAdjointMatricesLieSubalgebra F).toSubmodule)
      (fun y ↦ a * y) x =
        ContinuousLinearMap.id K
          (skewAdjointMatricesLieSubalgebra F).toSubmodule := by
  letI : ChartedSpace (skewAdjointMatricesLieSubalgebra F).toSubmodule
      (specialFormPreservingMatrixSubgroup F) :=
    specialFormPreservingContDiffChartedSpace F hF hdet hchar 1
  letI : IsManifold
      (modelWithCornersSelf K
        (skewAdjointMatricesLieSubalgebra F).toSubmodule) 1
      (specialFormPreservingMatrixSubgroup F) :=
    specialFormPreservingContDiffIsManifold F hF hdet hchar 1
  change mfderiv
    (modelWithCornersSelf K
      (skewAdjointMatricesLieSubalgebra F).toSubmodule)
    (modelWithCornersSelf K
      (skewAdjointMatricesLieSubalgebra F).toSubmodule)
    (fun y ↦ a * y) x =
      ContinuousLinearMap.id K
        (skewAdjointMatricesLieSubalgebra F).toSubmodule
  exact (hasMFDerivAt_specialFormPreservingContDiff_left_mul
    F hF hdet hchar a x).mfderiv

/-- With the explicit order-one manifold values installed locally, fixed left
multiplication is continuously differentiable on the full subgroup. -/
theorem contMDiff_specialFormPreservingContDiff_left_mul
    (F : Matrix (Fin n) (Fin n) K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2)
    (a : specialFormPreservingMatrixSubgroup F) :
    letI : ChartedSpace (skewAdjointMatricesLieSubalgebra F).toSubmodule
        (specialFormPreservingMatrixSubgroup F) :=
      specialFormPreservingContDiffChartedSpace F hF hdet hchar 1
    letI : IsManifold
        (modelWithCornersSelf K
          (skewAdjointMatricesLieSubalgebra F).toSubmodule) 1
        (specialFormPreservingMatrixSubgroup F) :=
      specialFormPreservingContDiffIsManifold F hF hdet hchar 1
    ContMDiff
      (modelWithCornersSelf K
        (skewAdjointMatricesLieSubalgebra F).toSubmodule)
      (modelWithCornersSelf K
        (skewAdjointMatricesLieSubalgebra F).toSubmodule)
      1 (fun y ↦ a * y) := by
  letI : ChartedSpace (skewAdjointMatricesLieSubalgebra F).toSubmodule
      (specialFormPreservingMatrixSubgroup F) :=
    specialFormPreservingContDiffChartedSpace F hF hdet hchar 1
  letI : IsManifold
      (modelWithCornersSelf K
        (skewAdjointMatricesLieSubalgebra F).toSubmodule) 1
      (specialFormPreservingMatrixSubgroup F) :=
    specialFormPreservingContDiffIsManifold F hF hdet hchar 1
  intro x
  exact contMDiffAt_specialFormPreservingContDiff_left_mul
    F hF hdet hchar a x

/-- Fixed left multiplication is an explicit order-one diffeomorphism under
the locally installed real/complex special-orthogonal manifold values. -/
noncomputable def specialFormPreservingContDiffLeftMulDiffeomorph
    (F : Matrix (Fin n) (Fin n) K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2)
    (a : specialFormPreservingMatrixSubgroup F) :
    letI : ChartedSpace (skewAdjointMatricesLieSubalgebra F).toSubmodule
        (specialFormPreservingMatrixSubgroup F) :=
      specialFormPreservingContDiffChartedSpace F hF hdet hchar 1
    letI : IsManifold
        (modelWithCornersSelf K
          (skewAdjointMatricesLieSubalgebra F).toSubmodule) 1
        (specialFormPreservingMatrixSubgroup F) :=
      specialFormPreservingContDiffIsManifold F hF hdet hchar 1
    Diffeomorph
      (modelWithCornersSelf K
        (skewAdjointMatricesLieSubalgebra F).toSubmodule)
      (modelWithCornersSelf K
        (skewAdjointMatricesLieSubalgebra F).toSubmodule)
      (specialFormPreservingMatrixSubgroup F)
      (specialFormPreservingMatrixSubgroup F) 1 := by
  letI : ChartedSpace (skewAdjointMatricesLieSubalgebra F).toSubmodule
      (specialFormPreservingMatrixSubgroup F) :=
    specialFormPreservingContDiffChartedSpace F hF hdet hchar 1
  letI : IsManifold
      (modelWithCornersSelf K
        (skewAdjointMatricesLieSubalgebra F).toSubmodule) 1
      (specialFormPreservingMatrixSubgroup F) :=
    specialFormPreservingContDiffIsManifold F hF hdet hchar 1
  exact
    { toEquiv := Equiv.mulLeft a
      contMDiff_toFun :=
        contMDiff_specialFormPreservingContDiff_left_mul F hF hdet hchar a
      contMDiff_invFun := by
        simpa only [Equiv.mulLeft_symm_apply] using
          contMDiff_specialFormPreservingContDiff_left_mul
            F hF hdet hchar a⁻¹ }

/-- The tangent space at any point of the explicit order-one manifold is the
common skew-adjoint model, exposed as a continuous linear equivalence. -/
noncomputable def specialFormPreservingContDiffTangentModelEquiv
    (F : Matrix (Fin n) (Fin n) K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2)
    (x : specialFormPreservingMatrixSubgroup F) :
    letI : ChartedSpace (skewAdjointMatricesLieSubalgebra F).toSubmodule
        (specialFormPreservingMatrixSubgroup F) :=
      specialFormPreservingContDiffChartedSpace F hF hdet hchar 1
    letI : IsManifold
        (modelWithCornersSelf K
          (skewAdjointMatricesLieSubalgebra F).toSubmodule) 1
        (specialFormPreservingMatrixSubgroup F) :=
      specialFormPreservingContDiffIsManifold F hF hdet hchar 1
    TangentSpace
        (modelWithCornersSelf K
          (skewAdjointMatricesLieSubalgebra F).toSubmodule) x ≃L[K]
      (skewAdjointMatricesLieSubalgebra F).toSubmodule := by
  letI : ChartedSpace (skewAdjointMatricesLieSubalgebra F).toSubmodule
      (specialFormPreservingMatrixSubgroup F) :=
    specialFormPreservingContDiffChartedSpace F hF hdet hchar 1
  letI : IsManifold
      (modelWithCornersSelf K
        (skewAdjointMatricesLieSubalgebra F).toSubmodule) 1
      (specialFormPreservingMatrixSubgroup F) :=
    specialFormPreservingContDiffIsManifold F hF hdet hchar 1
  change (skewAdjointMatricesLieSubalgebra F).toSubmodule ≃L[K]
    (skewAdjointMatricesLieSubalgebra F).toSubmodule
  exact ContinuousLinearEquiv.refl K _

/-- The fixed-left diffeomorphism induces a continuous linear equivalence
from the tangent space at `x` to the tangent space at `a * x`. -/
noncomputable def specialFormPreservingContDiffLeftMulTangentEquiv
    (F : Matrix (Fin n) (Fin n) K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2)
    (a x : specialFormPreservingMatrixSubgroup F) :
    letI : ChartedSpace (skewAdjointMatricesLieSubalgebra F).toSubmodule
        (specialFormPreservingMatrixSubgroup F) :=
      specialFormPreservingContDiffChartedSpace F hF hdet hchar 1
    letI : IsManifold
        (modelWithCornersSelf K
          (skewAdjointMatricesLieSubalgebra F).toSubmodule) 1
        (specialFormPreservingMatrixSubgroup F) :=
      specialFormPreservingContDiffIsManifold F hF hdet hchar 1
    TangentSpace
        (modelWithCornersSelf K
          (skewAdjointMatricesLieSubalgebra F).toSubmodule) x ≃L[K]
      TangentSpace
        (modelWithCornersSelf K
          (skewAdjointMatricesLieSubalgebra F).toSubmodule) (a * x) := by
  letI : ChartedSpace (skewAdjointMatricesLieSubalgebra F).toSubmodule
      (specialFormPreservingMatrixSubgroup F) :=
    specialFormPreservingContDiffChartedSpace F hF hdet hchar 1
  letI : IsManifold
      (modelWithCornersSelf K
        (skewAdjointMatricesLieSubalgebra F).toSubmodule) 1
      (specialFormPreservingMatrixSubgroup F) :=
    specialFormPreservingContDiffIsManifold F hF hdet hchar 1
  exact (specialFormPreservingContDiffLeftMulDiffeomorph
    F hF hdet hchar a).mfderivToContinuousLinearEquiv one_ne_zero x

/-- In the common skew-adjoint tangent model, fixed-left tangent transport is
the identity continuous linear map. -/
theorem specialFormPreservingContDiffLeftMulTangentEquiv_model
    (F : Matrix (Fin n) (Fin n) K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2)
    (a x : specialFormPreservingMatrixSubgroup F) :
    letI : ChartedSpace (skewAdjointMatricesLieSubalgebra F).toSubmodule
        (specialFormPreservingMatrixSubgroup F) :=
      specialFormPreservingContDiffChartedSpace F hF hdet hchar 1
    letI : IsManifold
        (modelWithCornersSelf K
          (skewAdjointMatricesLieSubalgebra F).toSubmodule) 1
        (specialFormPreservingMatrixSubgroup F) :=
      specialFormPreservingContDiffIsManifold F hF hdet hchar 1
    (specialFormPreservingContDiffTangentModelEquiv
        F hF hdet hchar (a * x)).toContinuousLinearMap.comp
      ((specialFormPreservingContDiffLeftMulTangentEquiv
          F hF hdet hchar a x).toContinuousLinearMap.comp
        (specialFormPreservingContDiffTangentModelEquiv
          F hF hdet hchar x).symm.toContinuousLinearMap) =
      ContinuousLinearMap.id K
        (skewAdjointMatricesLieSubalgebra F).toSubmodule := by
  letI : ChartedSpace (skewAdjointMatricesLieSubalgebra F).toSubmodule
      (specialFormPreservingMatrixSubgroup F) :=
    specialFormPreservingContDiffChartedSpace F hF hdet hchar 1
  letI : IsManifold
      (modelWithCornersSelf K
        (skewAdjointMatricesLieSubalgebra F).toSubmodule) 1
      (specialFormPreservingMatrixSubgroup F) :=
    specialFormPreservingContDiffIsManifold F hF hdet hchar 1
  change mfderiv
    (modelWithCornersSelf K
      (skewAdjointMatricesLieSubalgebra F).toSubmodule)
    (modelWithCornersSelf K
      (skewAdjointMatricesLieSubalgebra F).toSubmodule)
    (fun y ↦ a * y) x =
      ContinuousLinearMap.id K
        (skewAdjointMatricesLieSubalgebra F).toSubmodule
  exact mfderiv_specialFormPreservingContDiff_left_mul
    F hF hdet hchar a x

private theorem isSymm_map_algebraMap
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) :
    (F.map (algebraMap ℚ K)).IsSymm :=
  hF.map _

private theorem det_map_algebraMap_ne_zero
    (F : Matrix (Fin n) (Fin n) ℚ) (hdet : F.det ≠ 0) :
    (F.map (algebraMap ℚ K)).det ≠ 0 := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact (map_ne_zero _).2 hdet

private theorem rclike_ringChar_ne_two : ringChar K ≠ 2 := by
  norm_num [ringChar.eq K]

/-- The rationally normalized skew-adjoint determinant form pulled back to the
tangent space at a supplied point of the explicit order-one manifold. -/
noncomputable def specialFormPreservingContDiffDetFormAt
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (x : specialFormPreservingMatrixSubgroup (F.map (algebraMap ℚ K))) :
    @TangentSpace K _
        (skewAdjointMatricesLieSubalgebra
          (F.map (algebraMap ℚ K))).toSubmodule _ _
        (skewAdjointMatricesLieSubalgebra
          (F.map (algebraMap ℚ K))).toSubmodule _
        (modelWithCornersSelf K
          (skewAdjointMatricesLieSubalgebra
            (F.map (algebraMap ℚ K))).toSubmodule)
        (specialFormPreservingMatrixSubgroup
          (F.map (algebraMap ℚ K))) _
        (specialFormPreservingContDiffChartedSpace
          (F.map (algebraMap ℚ K)) (isSymm_map_algebraMap F hF)
          (det_map_algebraMap_ne_zero F hdet) rclike_ringChar_ne_two 1)
        x [⋀^Fin (Module.finrank ℚ
          (skewAdjointMatricesLieSubalgebra F))]→ₗ[K] K := by
  exact (Matrix.skewAdjointScalarExtensionDetForm (K := K) F).compLinearMap
    (specialFormPreservingContDiffTangentModelEquiv
      (F.map (algebraMap ℚ K)) (isSymm_map_algebraMap F hF)
      (det_map_algebraMap_ne_zero F hdet) rclike_ringChar_ne_two
      x).toContinuousLinearMap.toLinearMap

/-- The rationally normalized determinant form as a continuous alternating
form on the tangent model at a supplied point. -/
noncomputable def specialFormPreservingContDiffContinuousDetFormAt
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (x : specialFormPreservingMatrixSubgroup (F.map (algebraMap ℚ K))) :
    @TangentSpace K _
        (skewAdjointMatricesLieSubalgebra
          (F.map (algebraMap ℚ K))).toSubmodule _ _
        (skewAdjointMatricesLieSubalgebra
          (F.map (algebraMap ℚ K))).toSubmodule _
        (modelWithCornersSelf K
          (skewAdjointMatricesLieSubalgebra
            (F.map (algebraMap ℚ K))).toSubmodule)
        (specialFormPreservingMatrixSubgroup
          (F.map (algebraMap ℚ K))) _
        (specialFormPreservingContDiffChartedSpace
          (F.map (algebraMap ℚ K)) (isSymm_map_algebraMap F hF)
          (det_map_algebraMap_ne_zero F hdet) rclike_ringChar_ne_two 1)
        x [⋀^Fin (Module.finrank ℚ
          (skewAdjointMatricesLieSubalgebra F))]→L[K] K := by
  exact
    (Matrix.skewAdjointScalarExtensionContinuousDetForm (K := K) F).compContinuousLinearMap
      (specialFormPreservingContDiffTangentModelEquiv
        (F.map (algebraMap ℚ K)) (isSymm_map_algebraMap F hF)
        (det_map_algebraMap_ne_zero F hdet) rclike_ringChar_ne_two
        x).toContinuousLinearMap

/-- The rationally normalized determinant form as a continuous alternating
form on the common smooth tangent model at a supplied point. -/
noncomputable def specialFormPreservingSmoothContinuousDetFormAt
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (x : specialFormPreservingMatrixSubgroup (F.map (algebraMap ℚ K))) :
    @TangentSpace K _
        (skewAdjointMatricesLieSubalgebra
          (F.map (algebraMap ℚ K))).toSubmodule _ _
        (skewAdjointMatricesLieSubalgebra
          (F.map (algebraMap ℚ K))).toSubmodule _
        (modelWithCornersSelf K
          (skewAdjointMatricesLieSubalgebra
            (F.map (algebraMap ℚ K))).toSubmodule)
        (specialFormPreservingMatrixSubgroup
          (F.map (algebraMap ℚ K))) _
        (specialFormPreservingSmoothChartedSpace
          (F.map (algebraMap ℚ K)) (isSymm_map_algebraMap F hF)
          (det_map_algebraMap_ne_zero F hdet) rclike_ringChar_ne_two)
        x [⋀^Fin (Module.finrank ℚ
          (skewAdjointMatricesLieSubalgebra F))]→L[K] K := by
  exact
    (Matrix.skewAdjointScalarExtensionContinuousDetForm (K := K) F).compContinuousLinearMap
      (specialFormPreservingSmoothTangentModelEquiv
        (F.map (algebraMap ℚ K)) (isSymm_map_algebraMap F hF)
        (det_map_algebraMap_ne_zero F hdet) rclike_ringChar_ne_two
        x).toContinuousLinearMap

/-- The common smooth continuous pointwise determinant forms are invariant
under fixed-left tangent transport. -/
theorem specialFormPreservingSmoothContinuousDetFormAt_left_invariant
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (a x : specialFormPreservingMatrixSubgroup
      (F.map (algebraMap ℚ K))) :
    letI : ChartedSpace
        (skewAdjointMatricesLieSubalgebra
          (F.map (algebraMap ℚ K))).toSubmodule
        (specialFormPreservingMatrixSubgroup
          (F.map (algebraMap ℚ K))) :=
      specialFormPreservingSmoothChartedSpace
        (F.map (algebraMap ℚ K)) (isSymm_map_algebraMap F hF)
        (det_map_algebraMap_ne_zero F hdet) rclike_ringChar_ne_two
    letI : IsManifold
        (modelWithCornersSelf K
          (skewAdjointMatricesLieSubalgebra
            (F.map (algebraMap ℚ K))).toSubmodule)
        (∞ : WithTop ℕ∞)
        (specialFormPreservingMatrixSubgroup
          (F.map (algebraMap ℚ K))) :=
      specialFormPreservingSmoothIsManifold
        (F.map (algebraMap ℚ K)) (isSymm_map_algebraMap F hF)
        (det_map_algebraMap_ne_zero F hdet) rclike_ringChar_ne_two
    (specialFormPreservingSmoothContinuousDetFormAt
        F hF hdet (a * x)).compContinuousLinearMap
      (specialFormPreservingSmoothLeftMulTangentEquiv
        (F.map (algebraMap ℚ K)) (isSymm_map_algebraMap F hF)
        (det_map_algebraMap_ne_zero F hdet) rclike_ringChar_ne_two
        a x).toContinuousLinearMap =
      specialFormPreservingSmoothContinuousDetFormAt F hF hdet x := by
  let FK := F.map (algebraMap ℚ K)
  let hFK : FK.IsSymm := isSymm_map_algebraMap (K := K) F hF
  let hdetK : FK.det ≠ 0 := det_map_algebraMap_ne_zero (K := K) F hdet
  let hchar := rclike_ringChar_ne_two (K := K)
  letI : ChartedSpace (skewAdjointMatricesLieSubalgebra FK).toSubmodule
      (specialFormPreservingMatrixSubgroup FK) :=
    specialFormPreservingSmoothChartedSpace FK hFK hdetK hchar
  letI : IsManifold
      (modelWithCornersSelf K
        (skewAdjointMatricesLieSubalgebra FK).toSubmodule)
      (∞ : WithTop ℕ∞) (specialFormPreservingMatrixSubgroup FK) :=
    specialFormPreservingSmoothIsManifold FK hFK hdetK hchar
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  change
    ((Matrix.skewAdjointScalarExtensionDetForm (K := K) F).compLinearMap
      (specialFormPreservingSmoothTangentModelEquiv
        FK hFK hdetK hchar (a * x)).toContinuousLinearMap.toLinearMap).compLinearMap
          (specialFormPreservingSmoothLeftMulTangentEquiv
            FK hFK hdetK hchar a x).toContinuousLinearMap.toLinearMap =
      (Matrix.skewAdjointScalarExtensionDetForm (K := K) F).compLinearMap
        (specialFormPreservingSmoothTangentModelEquiv
          FK hFK hdetK hchar x).toContinuousLinearMap.toLinearMap
  rw [AlternatingMap.compLinearMap_assoc]
  apply congrArg (fun L ↦
    (Matrix.skewAdjointScalarExtensionDetForm (K := K) F).compLinearMap L)
  apply LinearMap.ext
  intro v
  let ex := specialFormPreservingSmoothTangentModelEquiv
    FK hFK hdetK hchar x
  have hmodel := congrArg
    (fun L : (skewAdjointMatricesLieSubalgebra FK).toSubmodule →L[K]
        (skewAdjointMatricesLieSubalgebra FK).toSubmodule ↦ L (ex v))
    (specialFormPreservingSmoothLeftMulTangentEquiv_model
      FK hFK hdetK hchar a x)
  simpa [ContinuousLinearMap.comp_apply, ex] using hmodel

/-- The scalar-extended skew-adjoint finite basis transported to the common
smooth tangent model at a supplied point. -/
noncomputable def specialFormPreservingSmoothTangentFinBasis
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (x : specialFormPreservingMatrixSubgroup (F.map (algebraMap ℚ K))) :
    Module.Basis
      (Fin (Module.finrank ℚ (skewAdjointMatricesLieSubalgebra F))) K
      (@TangentSpace K _
        (skewAdjointMatricesLieSubalgebra
          (F.map (algebraMap ℚ K))).toSubmodule _ _
        (skewAdjointMatricesLieSubalgebra
          (F.map (algebraMap ℚ K))).toSubmodule _
        (modelWithCornersSelf K
          (skewAdjointMatricesLieSubalgebra
            (F.map (algebraMap ℚ K))).toSubmodule)
        (specialFormPreservingMatrixSubgroup
          (F.map (algebraMap ℚ K))) _
        (specialFormPreservingSmoothChartedSpace
          (F.map (algebraMap ℚ K)) (isSymm_map_algebraMap F hF)
          (det_map_algebraMap_ne_zero F hdet) rclike_ringChar_ne_two)
        x) :=
  (Matrix.skewAdjointScalarExtensionFinBasis (K := K) F).map
    (specialFormPreservingSmoothTangentModelEquiv
      (F.map (algebraMap ℚ K)) (isSymm_map_algebraMap F hF)
      (det_map_algebraMap_ne_zero F hdet) rclike_ringChar_ne_two
      x).symm.toLinearEquiv

/-- The common smooth continuous tangent form has volume one on its
transported scalar-extended finite basis. -/
theorem specialFormPreservingSmoothContinuousDetFormAt_apply_tangent_finBasis
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (x : specialFormPreservingMatrixSubgroup (F.map (algebraMap ℚ K))) :
    specialFormPreservingSmoothContinuousDetFormAt F hF hdet x
        (specialFormPreservingSmoothTangentFinBasis F hF hdet x) = 1 := by
  change Matrix.skewAdjointScalarExtensionContinuousDetForm (K := K) F
      (fun j ↦ (specialFormPreservingSmoothTangentModelEquiv
        (F.map (algebraMap ℚ K)) (isSymm_map_algebraMap F hF)
        (det_map_algebraMap_ne_zero F hdet) rclike_ringChar_ne_two x)
          ((specialFormPreservingSmoothTangentModelEquiv
            (F.map (algebraMap ℚ K)) (isSymm_map_algebraMap F hF)
            (det_map_algebraMap_ne_zero F hdet) rclike_ringChar_ne_two x).symm
              (Matrix.skewAdjointScalarExtensionFinBasis (K := K) F j))) = 1
  simpa [specialFormPreservingSmoothTangentFinBasis] using
    Matrix.skewAdjointScalarExtensionCoordinateDetForm_apply_finBasis
      (K := K) F 0

/-- The common smooth continuous tangent form is the pullback of the fixed
coordinate differential-form value at every coordinate point. -/
theorem specialFormPreservingSmoothContinuousDetFormAt_eq_coordinate_pullback
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (x : specialFormPreservingMatrixSubgroup (F.map (algebraMap ℚ K)))
    (y : (skewAdjointMatricesLieSubalgebra
      (F.map (algebraMap ℚ K))).toSubmodule) :
    (Matrix.skewAdjointScalarExtensionCoordinateDetForm (K := K) F y).compContinuousLinearMap
        (specialFormPreservingSmoothTangentModelEquiv
          (F.map (algebraMap ℚ K)) (isSymm_map_algebraMap F hF)
          (det_map_algebraMap_ne_zero F hdet) rclike_ringChar_ne_two
          x).toContinuousLinearMap =
      specialFormPreservingSmoothContinuousDetFormAt F hF hdet x :=
  rfl

/-- Common smooth fixed-left tangent transport carries the normalized tangent
basis at `x` to the normalized tangent basis at `a * x`. -/
theorem specialFormPreservingSmoothTangentFinBasis_left_invariant
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (a x : specialFormPreservingMatrixSubgroup
      (F.map (algebraMap ℚ K))) :
    letI : ChartedSpace
        (skewAdjointMatricesLieSubalgebra
          (F.map (algebraMap ℚ K))).toSubmodule
        (specialFormPreservingMatrixSubgroup
          (F.map (algebraMap ℚ K))) :=
      specialFormPreservingSmoothChartedSpace
        (F.map (algebraMap ℚ K)) (isSymm_map_algebraMap F hF)
        (det_map_algebraMap_ne_zero F hdet) rclike_ringChar_ne_two
    letI : IsManifold
        (modelWithCornersSelf K
          (skewAdjointMatricesLieSubalgebra
            (F.map (algebraMap ℚ K))).toSubmodule)
        (∞ : WithTop ℕ∞)
        (specialFormPreservingMatrixSubgroup
          (F.map (algebraMap ℚ K))) :=
      specialFormPreservingSmoothIsManifold
        (F.map (algebraMap ℚ K)) (isSymm_map_algebraMap F hF)
        (det_map_algebraMap_ne_zero F hdet) rclike_ringChar_ne_two
    (specialFormPreservingSmoothTangentFinBasis F hF hdet x).map
        (specialFormPreservingSmoothLeftMulTangentEquiv
          (F.map (algebraMap ℚ K)) (isSymm_map_algebraMap F hF)
          (det_map_algebraMap_ne_zero F hdet) rclike_ringChar_ne_two
          a x).toLinearEquiv =
      specialFormPreservingSmoothTangentFinBasis F hF hdet (a * x) := by
  let FK := F.map (algebraMap ℚ K)
  let hFK : FK.IsSymm := isSymm_map_algebraMap (K := K) F hF
  let hdetK : FK.det ≠ 0 := det_map_algebraMap_ne_zero (K := K) F hdet
  let hchar := rclike_ringChar_ne_two (K := K)
  letI : ChartedSpace (skewAdjointMatricesLieSubalgebra FK).toSubmodule
      (specialFormPreservingMatrixSubgroup FK) :=
    specialFormPreservingSmoothChartedSpace FK hFK hdetK hchar
  letI : IsManifold
      (modelWithCornersSelf K
        (skewAdjointMatricesLieSubalgebra FK).toSubmodule)
      (∞ : WithTop ℕ∞) (specialFormPreservingMatrixSubgroup FK) :=
    specialFormPreservingSmoothIsManifold FK hFK hdetK hchar
  ext j
  apply (specialFormPreservingSmoothTangentModelEquiv
    FK hFK hdetK hchar (a * x)).injective
  have hmodel := congrArg
    (fun L : (skewAdjointMatricesLieSubalgebra FK).toSubmodule →L[K]
        (skewAdjointMatricesLieSubalgebra FK).toSubmodule ↦
      L (Matrix.skewAdjointScalarExtensionFinBasis (K := K) F j))
    (specialFormPreservingSmoothLeftMulTangentEquiv_model
      FK hFK hdetK hchar a x)
  simpa [specialFormPreservingSmoothTangentFinBasis,
    Module.Basis.map_apply, ContinuousLinearMap.comp_apply,
    FK, hFK, hdetK, hchar] using hmodel

set_option maxRecDepth 2048 in
/-- The matrix of common smooth fixed-left tangent transport in the normalized
pointwise tangent bases is the identity. -/
theorem specialFormPreservingSmoothLeftMulTangentEquiv_toMatrix_eq_one
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (a x : specialFormPreservingMatrixSubgroup
      (F.map (algebraMap ℚ K))) :
    letI : ChartedSpace
        (skewAdjointMatricesLieSubalgebra
          (F.map (algebraMap ℚ K))).toSubmodule
        (specialFormPreservingMatrixSubgroup
          (F.map (algebraMap ℚ K))) :=
      specialFormPreservingSmoothChartedSpace
        (F.map (algebraMap ℚ K)) (isSymm_map_algebraMap F hF)
        (det_map_algebraMap_ne_zero F hdet) rclike_ringChar_ne_two
    letI : IsManifold
        (modelWithCornersSelf K
          (skewAdjointMatricesLieSubalgebra
            (F.map (algebraMap ℚ K))).toSubmodule)
        (∞ : WithTop ℕ∞)
        (specialFormPreservingMatrixSubgroup
          (F.map (algebraMap ℚ K))) :=
      specialFormPreservingSmoothIsManifold
        (F.map (algebraMap ℚ K)) (isSymm_map_algebraMap F hF)
        (det_map_algebraMap_ne_zero F hdet) rclike_ringChar_ne_two
    LinearMap.toMatrix
        (specialFormPreservingSmoothTangentFinBasis F hF hdet x)
        (specialFormPreservingSmoothTangentFinBasis F hF hdet (a * x))
        (specialFormPreservingSmoothLeftMulTangentEquiv
          (F.map (algebraMap ℚ K)) (isSymm_map_algebraMap F hF)
          (det_map_algebraMap_ne_zero F hdet) rclike_ringChar_ne_two
          a x).toLinearMap = 1 := by
  let FK := F.map (algebraMap ℚ K)
  let hFK : FK.IsSymm := isSymm_map_algebraMap (K := K) F hF
  let hdetK : FK.det ≠ 0 := det_map_algebraMap_ne_zero (K := K) F hdet
  let hchar := rclike_ringChar_ne_two (K := K)
  letI : ChartedSpace (skewAdjointMatricesLieSubalgebra FK).toSubmodule
      (specialFormPreservingMatrixSubgroup FK) :=
    specialFormPreservingSmoothChartedSpace FK hFK hdetK hchar
  letI : IsManifold
      (modelWithCornersSelf K
        (skewAdjointMatricesLieSubalgebra FK).toSubmodule)
      (∞ : WithTop ℕ∞) (specialFormPreservingMatrixSubgroup FK) :=
    specialFormPreservingSmoothIsManifold FK hFK hdetK hchar
  have hbasis := specialFormPreservingSmoothTangentFinBasis_left_invariant
    (K := K) F hF hdet a x
  ext i j
  rw [LinearMap.toMatrix_apply]
  have hj := congrArg (fun b ↦ b j) hbasis
  have hj' :
      (specialFormPreservingSmoothLeftMulTangentEquiv
          (F.map (algebraMap ℚ K)) (isSymm_map_algebraMap F hF)
          (det_map_algebraMap_ne_zero F hdet) rclike_ringChar_ne_two
          a x).toLinearEquiv
          (specialFormPreservingSmoothTangentFinBasis F hF hdet x j) =
        specialFormPreservingSmoothTangentFinBasis F hF hdet (a * x) j := by
    simpa only [Module.Basis.map_apply] using hj
  have hjcoord := congrArg
    (fun v ↦ (specialFormPreservingSmoothTangentFinBasis
      F hF hdet (a * x)).repr v i) hj'
  exact hjcoord.trans (by
    simp [Matrix.one_apply, Finsupp.single_apply, eq_comm])

/-- Common smooth fixed-left tangent transport has determinant one in the
normalized pointwise tangent bases. -/
theorem specialFormPreservingSmoothLeftMulTangentEquiv_toMatrix_det
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (a x : specialFormPreservingMatrixSubgroup
      (F.map (algebraMap ℚ K))) :
    letI : ChartedSpace
        (skewAdjointMatricesLieSubalgebra
          (F.map (algebraMap ℚ K))).toSubmodule
        (specialFormPreservingMatrixSubgroup
          (F.map (algebraMap ℚ K))) :=
      specialFormPreservingSmoothChartedSpace
        (F.map (algebraMap ℚ K)) (isSymm_map_algebraMap F hF)
        (det_map_algebraMap_ne_zero F hdet) rclike_ringChar_ne_two
    letI : IsManifold
        (modelWithCornersSelf K
          (skewAdjointMatricesLieSubalgebra
            (F.map (algebraMap ℚ K))).toSubmodule)
        (∞ : WithTop ℕ∞)
        (specialFormPreservingMatrixSubgroup
          (F.map (algebraMap ℚ K))) :=
      specialFormPreservingSmoothIsManifold
        (F.map (algebraMap ℚ K)) (isSymm_map_algebraMap F hF)
        (det_map_algebraMap_ne_zero F hdet) rclike_ringChar_ne_two
    (LinearMap.toMatrix
        (specialFormPreservingSmoothTangentFinBasis F hF hdet x)
        (specialFormPreservingSmoothTangentFinBasis F hF hdet (a * x))
        (specialFormPreservingSmoothLeftMulTangentEquiv
          (F.map (algebraMap ℚ K)) (isSymm_map_algebraMap F hF)
          (det_map_algebraMap_ne_zero F hdet) rclike_ringChar_ne_two
          a x).toLinearMap).det = 1 := by
  rw [specialFormPreservingSmoothLeftMulTangentEquiv_toMatrix_eq_one
    (K := K) F hF hdet a x, Matrix.det_one]

/-- Fixed-left tangent transport identifies arbitrary target and source
coordinate-form pullbacks on the common smooth tangent models. -/
theorem specialFormPreservingSmoothCoordinateDetFormPullback_left_invariant
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (a x : specialFormPreservingMatrixSubgroup
      (F.map (algebraMap ℚ K)))
    (y z : (skewAdjointMatricesLieSubalgebra
      (F.map (algebraMap ℚ K))).toSubmodule) :
    letI : ChartedSpace
        (skewAdjointMatricesLieSubalgebra
          (F.map (algebraMap ℚ K))).toSubmodule
        (specialFormPreservingMatrixSubgroup
          (F.map (algebraMap ℚ K))) :=
      specialFormPreservingSmoothChartedSpace
        (F.map (algebraMap ℚ K)) (isSymm_map_algebraMap F hF)
        (det_map_algebraMap_ne_zero F hdet) rclike_ringChar_ne_two
    letI : IsManifold
        (modelWithCornersSelf K
          (skewAdjointMatricesLieSubalgebra
            (F.map (algebraMap ℚ K))).toSubmodule)
        (∞ : WithTop ℕ∞)
        (specialFormPreservingMatrixSubgroup
          (F.map (algebraMap ℚ K))) :=
      specialFormPreservingSmoothIsManifold
        (F.map (algebraMap ℚ K)) (isSymm_map_algebraMap F hF)
        (det_map_algebraMap_ne_zero F hdet) rclike_ringChar_ne_two
    ((Matrix.skewAdjointScalarExtensionCoordinateDetForm (K := K) F y).compContinuousLinearMap
        (specialFormPreservingSmoothTangentModelEquiv
          (F.map (algebraMap ℚ K)) (isSymm_map_algebraMap F hF)
          (det_map_algebraMap_ne_zero F hdet) rclike_ringChar_ne_two
          (a * x)).toContinuousLinearMap).compContinuousLinearMap
      (specialFormPreservingSmoothLeftMulTangentEquiv
        (F.map (algebraMap ℚ K)) (isSymm_map_algebraMap F hF)
        (det_map_algebraMap_ne_zero F hdet) rclike_ringChar_ne_two
        a x).toContinuousLinearMap =
      (Matrix.skewAdjointScalarExtensionCoordinateDetForm (K := K) F z).compContinuousLinearMap
        (specialFormPreservingSmoothTangentModelEquiv
          (F.map (algebraMap ℚ K)) (isSymm_map_algebraMap F hF)
          (det_map_algebraMap_ne_zero F hdet) rclike_ringChar_ne_two
          x).toContinuousLinearMap := by
  rw [specialFormPreservingSmoothContinuousDetFormAt_eq_coordinate_pullback,
    specialFormPreservingSmoothContinuousDetFormAt_eq_coordinate_pullback]
  exact specialFormPreservingSmoothContinuousDetFormAt_left_invariant
    (K := K) F hF hdet a x

@[simp]
theorem specialFormPreservingContDiffContinuousDetFormAt_toAlternatingMap
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (x : specialFormPreservingMatrixSubgroup (F.map (algebraMap ℚ K))) :
    (specialFormPreservingContDiffContinuousDetFormAt F hF hdet x).toAlternatingMap =
      specialFormPreservingContDiffDetFormAt F hF hdet x :=
  rfl

/-- The pointwise determinant forms are invariant under the tangent transport
induced by fixed left multiplication. -/
theorem specialFormPreservingContDiffDetFormAt_left_invariant
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (a x : specialFormPreservingMatrixSubgroup
      (F.map (algebraMap ℚ K))) :
    letI : ChartedSpace
        (skewAdjointMatricesLieSubalgebra
          (F.map (algebraMap ℚ K))).toSubmodule
        (specialFormPreservingMatrixSubgroup
          (F.map (algebraMap ℚ K))) :=
      specialFormPreservingContDiffChartedSpace
        (F.map (algebraMap ℚ K)) (isSymm_map_algebraMap F hF)
        (det_map_algebraMap_ne_zero F hdet) rclike_ringChar_ne_two 1
    letI : IsManifold
        (modelWithCornersSelf K
          (skewAdjointMatricesLieSubalgebra
            (F.map (algebraMap ℚ K))).toSubmodule) 1
        (specialFormPreservingMatrixSubgroup
          (F.map (algebraMap ℚ K))) :=
      specialFormPreservingContDiffIsManifold
        (F.map (algebraMap ℚ K)) (isSymm_map_algebraMap F hF)
        (det_map_algebraMap_ne_zero F hdet) rclike_ringChar_ne_two 1
    (specialFormPreservingContDiffDetFormAt F hF hdet (a * x)).compLinearMap
        (specialFormPreservingContDiffLeftMulTangentEquiv
          (F.map (algebraMap ℚ K)) (isSymm_map_algebraMap F hF)
          (det_map_algebraMap_ne_zero F hdet) rclike_ringChar_ne_two
          a x).toContinuousLinearMap.toLinearMap =
      specialFormPreservingContDiffDetFormAt F hF hdet x := by
  let FK := F.map (algebraMap ℚ K)
  let hFK : FK.IsSymm := isSymm_map_algebraMap (K := K) F hF
  let hdetK : FK.det ≠ 0 := det_map_algebraMap_ne_zero (K := K) F hdet
  let hchar := rclike_ringChar_ne_two (K := K)
  letI : ChartedSpace (skewAdjointMatricesLieSubalgebra FK).toSubmodule
      (specialFormPreservingMatrixSubgroup FK) :=
    specialFormPreservingContDiffChartedSpace FK hFK hdetK hchar 1
  letI : IsManifold
      (modelWithCornersSelf K
        (skewAdjointMatricesLieSubalgebra FK).toSubmodule) 1
      (specialFormPreservingMatrixSubgroup FK) :=
    specialFormPreservingContDiffIsManifold FK hFK hdetK hchar 1
  rw [specialFormPreservingContDiffDetFormAt,
    specialFormPreservingContDiffDetFormAt,
    AlternatingMap.compLinearMap_assoc]
  apply congrArg (fun L =>
    (Matrix.skewAdjointScalarExtensionDetForm (K := K) F).compLinearMap L)
  apply LinearMap.ext
  intro v
  let ex := specialFormPreservingContDiffTangentModelEquiv
    FK hFK hdetK hchar x
  have hmodel := congrArg
    (fun L : (skewAdjointMatricesLieSubalgebra FK).toSubmodule →L[K]
        (skewAdjointMatricesLieSubalgebra FK).toSubmodule ↦ L (ex v))
    (specialFormPreservingContDiffLeftMulTangentEquiv_model
      FK hFK hdetK hchar a x)
  simpa [ContinuousLinearMap.comp_apply, FK, hFK, hdetK, hchar, ex] using hmodel

/-- The continuous pointwise determinant forms are invariant under fixed-left
tangent transport. -/
theorem specialFormPreservingContDiffContinuousDetFormAt_left_invariant
    (F : Matrix (Fin n) (Fin n) ℚ) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (a x : specialFormPreservingMatrixSubgroup
      (F.map (algebraMap ℚ K))) :
    letI : ChartedSpace
        (skewAdjointMatricesLieSubalgebra
          (F.map (algebraMap ℚ K))).toSubmodule
        (specialFormPreservingMatrixSubgroup
          (F.map (algebraMap ℚ K))) :=
      specialFormPreservingContDiffChartedSpace
        (F.map (algebraMap ℚ K)) (isSymm_map_algebraMap F hF)
        (det_map_algebraMap_ne_zero F hdet) rclike_ringChar_ne_two 1
    letI : IsManifold
        (modelWithCornersSelf K
          (skewAdjointMatricesLieSubalgebra
            (F.map (algebraMap ℚ K))).toSubmodule) 1
        (specialFormPreservingMatrixSubgroup
          (F.map (algebraMap ℚ K))) :=
      specialFormPreservingContDiffIsManifold
        (F.map (algebraMap ℚ K)) (isSymm_map_algebraMap F hF)
        (det_map_algebraMap_ne_zero F hdet) rclike_ringChar_ne_two 1
    (specialFormPreservingContDiffContinuousDetFormAt
        F hF hdet (a * x)).compContinuousLinearMap
      (specialFormPreservingContDiffLeftMulTangentEquiv
        (F.map (algebraMap ℚ K)) (isSymm_map_algebraMap F hF)
        (det_map_algebraMap_ne_zero F hdet) rclike_ringChar_ne_two
        a x).toContinuousLinearMap =
      specialFormPreservingContDiffContinuousDetFormAt F hF hdet x := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  exact specialFormPreservingContDiffDetFormAt_left_invariant
    F hF hdet a x

end RCLikeIdentityChartBridge

/-! ## Proper compact-open topology and Haar normalization -/

/-! ## Proper compact-open measurable selectors -/

/-! ## Proper rational left quotient measure -/

/-! ## Orientation-normalized attached lattices -/

/-! ## Injectivity -/

/-! ## Surjectivity -/

/-! ## Proper arithmetic stabilizers -/

/-! ## Proper local right stabilizers -/

/-! ## Proper finite-stabilizer selectors -/

/-! ## Proper finite-transversal fundamental domain -/

end PositiveDefiniteIntegralLattice

end
