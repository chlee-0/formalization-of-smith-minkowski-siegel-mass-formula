import SMSFormula.SpecialOrthogonalLinearization

/-!
# Finite-order smooth identity charts of the special orthogonal group (optional)

The finite-order (`ContDiff`) versions of the identity zero-fiber charts of
`SMSFormula.SpecialOrthogonalLinearization`. Only the optional smooth-structure module
`SMSFormula.AdelicProperFinitePresentationContDiff` uses them. The declarations were moved
here unchanged, with the namespaces, sections, `variable`s, `open`s and options of
`SMSFormula.SpecialOrthogonalLinearization`.
-/

open scoped Matrix

namespace Matrix

variable {R ι : Type*} [Fintype ι] [DecidableEq ι]

section Analytic

open scoped Matrix.Norms.Operator Topology

open Filter

variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K]

end Analytic

section RCLikeRegularity

open scoped Matrix.Norms.Operator Topology ContDiff

variable {K : Type*} [RCLike K]

/-- A selected finite-order smooth target neighborhood for the real or
complex form-preserving identity chart. -/
noncomputable def symmetricFormPreservingIdentityChartContDiffTarget
    (F : Matrix ι ι K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (n : ℕ) :
    Set (symmetricMatricesSubmodule (R := K) (ι := ι) ×
      (symmetricSkewAdjointOperatorContinuousLinearMap F hF).ker) :=
  Classical.choose
    (exists_isOpen_contDiffOn_symmetricFormPreservingIdentityChart_symm_zero
      F hF hdet hchar n)

/-- The selected finite-order smooth target neighborhood is open. -/
theorem isOpen_symmetricFormPreservingIdentityChartContDiffTarget
    (F : Matrix ι ι K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (n : ℕ) :
    IsOpen (symmetricFormPreservingIdentityChartContDiffTarget
      F hF hdet hchar n) :=
  (Classical.choose_spec
    (exists_isOpen_contDiffOn_symmetricFormPreservingIdentityChart_symm_zero
      F hF hdet hchar n)).1

/-- The central zero coordinate belongs to the selected target neighborhood. -/
theorem zero_mem_symmetricFormPreservingIdentityChartContDiffTarget
    (F : Matrix ι ι K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (n : ℕ) :
    (0, 0) ∈ symmetricFormPreservingIdentityChartContDiffTarget
      F hF hdet hchar n :=
  (Classical.choose_spec
    (exists_isOpen_contDiffOn_symmetricFormPreservingIdentityChart_symm_zero
      F hF hdet hchar n)).2.1

/-- The selected neighborhood lies inside the original identity-chart target. -/
theorem symmetricFormPreservingIdentityChartContDiffTarget_subset
    (F : Matrix ι ι K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (n : ℕ) :
    symmetricFormPreservingIdentityChartContDiffTarget F hF hdet hchar n ⊆
      (symmetricFormPreservingIdentityChart F hF hdet hchar).target :=
  (Classical.choose_spec
    (exists_isOpen_contDiffOn_symmetricFormPreservingIdentityChart_symm_zero
      F hF hdet hchar n)).2.2.1

/-- The original inverse chart is smooth to the supplied finite order on the
selected target neighborhood. -/
theorem contDiffOn_symmetricFormPreservingIdentityChart_symm_contDiffTarget
    (F : Matrix ι ι K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (n : ℕ) :
    ContDiffOn K n (symmetricFormPreservingIdentityChart F hF hdet hchar).symm
      (symmetricFormPreservingIdentityChartContDiffTarget
        F hF hdet hchar n) :=
  (Classical.choose_spec
    (exists_isOpen_contDiffOn_symmetricFormPreservingIdentityChart_symm_zero
      F hF hdet hchar n)).2.2.2

/-- The identity chart restricted to a target neighborhood on which its
inverse is smooth to the supplied finite order. -/
noncomputable def symmetricFormPreservingContDiffIdentityChart
    (F : Matrix ι ι K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (n : ℕ) :
    OpenPartialHomeomorph (Matrix ι ι K)
      (symmetricMatricesSubmodule (R := K) (ι := ι) ×
        (symmetricSkewAdjointOperatorContinuousLinearMap F hF).ker) :=
  ((symmetricFormPreservingIdentityChart F hF hdet hchar).symm.restrOpen
    (symmetricFormPreservingIdentityChartContDiffTarget F hF hdet hchar n)
    (isOpen_symmetricFormPreservingIdentityChartContDiffTarget
      F hF hdet hchar n)).symm

/-- The restricted chart has exactly the selected smooth target. -/
@[simp]
theorem symmetricFormPreservingContDiffIdentityChart_target
    (F : Matrix ι ι K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (n : ℕ) :
    (symmetricFormPreservingContDiffIdentityChart F hF hdet hchar n).target =
      symmetricFormPreservingIdentityChartContDiffTarget F hF hdet hchar n := by
  rw [symmetricFormPreservingContDiffIdentityChart,
    OpenPartialHomeomorph.symm_target, OpenPartialHomeomorph.restrOpen_source]
  exact Set.inter_eq_right.mpr
    (symmetricFormPreservingIdentityChartContDiffTarget_subset
      F hF hdet hchar n)

/-- The matrix identity belongs to the source of the restricted chart. -/
theorem one_mem_symmetricFormPreservingContDiffIdentityChart_source
    (F : Matrix ι ι K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (n : ℕ) :
    (1 : Matrix ι ι K) ∈
      (symmetricFormPreservingContDiffIdentityChart F hF hdet hchar n).source := by
  let e := symmetricFormPreservingIdentityChart F hF hdet hchar
  let er := e.symm.restrOpen
    (symmetricFormPreservingIdentityChartContDiffTarget F hF hdet hchar n)
    (isOpen_symmetricFormPreservingIdentityChartContDiffTarget
      F hF hdet hchar n)
  have hz : (0, 0) ∈ er.source := by
    change (0, 0) ∈ e.target ∩
      symmetricFormPreservingIdentityChartContDiffTarget F hF hdet hchar n
    exact ⟨zero_mem_symmetricFormPreservingIdentityChart_target F hF hdet hchar,
      zero_mem_symmetricFormPreservingIdentityChartContDiffTarget
        F hF hdet hchar n⟩
  have hinv : e.symm (0, 0) = 1 := by
    rw [← symmetricFormPreservingIdentityChart_one F hF hdet hchar]
    exact e.left_inv
      (one_mem_symmetricFormPreservingIdentityChart_source F hF hdet hchar)
  have hm := er.map_source hz
  simpa [symmetricFormPreservingContDiffIdentityChart, er, e, hinv] using hm

/-- The inverse restricted chart is smooth to the supplied finite order on
its target. -/
theorem contDiffOn_symmetricFormPreservingContDiffIdentityChart_symm
    (F : Matrix ι ι K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (n : ℕ) :
    ContDiffOn K n (symmetricFormPreservingContDiffIdentityChart
      F hF hdet hchar n).symm
      (symmetricFormPreservingContDiffIdentityChart
        F hF hdet hchar n).target := by
  rw [symmetricFormPreservingContDiffIdentityChart_target]
  simpa [symmetricFormPreservingContDiffIdentityChart] using
    contDiffOn_symmetricFormPreservingIdentityChart_symm_contDiffTarget
      F hF hdet hchar n

/-- The finite-order smooth identity chart restricted to the determinant
identity neighborhood that selects the positive branch on its zero fiber. -/
noncomputable def symmetricFormPreservingContDiffDetOneIdentityChart
    (F : Matrix ι ι K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (n : ℕ) :
    OpenPartialHomeomorph (Matrix ι ι K)
      (symmetricMatricesSubmodule (R := K) (ι := ι) ×
        (symmetricSkewAdjointOperatorContinuousLinearMap F hF).ker) :=
  (symmetricFormPreservingContDiffIdentityChart F hF hdet hchar n).restrOpen
    determinantOneIdentityNeighborhood isOpen_determinantOneIdentityNeighborhood

@[simp]
theorem symmetricFormPreservingContDiffDetOneIdentityChart_source
    (F : Matrix ι ι K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (n : ℕ) :
    (symmetricFormPreservingContDiffDetOneIdentityChart F hF hdet hchar n).source =
      (symmetricFormPreservingContDiffIdentityChart F hF hdet hchar n).source ∩
        determinantOneIdentityNeighborhood :=
  rfl

/-- The finite-order determinant-component chart source contains the matrix
identity. -/
theorem one_mem_symmetricFormPreservingContDiffDetOneIdentityChart_source
    (F : Matrix ι ι K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (n : ℕ) :
    (1 : Matrix ι ι K) ∈
      (symmetricFormPreservingContDiffDetOneIdentityChart
        F hF hdet hchar n).source := by
  rw [symmetricFormPreservingContDiffDetOneIdentityChart_source]
  exact ⟨one_mem_symmetricFormPreservingContDiffIdentityChart_source
      F hF hdet hchar n,
    one_mem_determinantOneIdentityNeighborhood hchar⟩

@[simp]
theorem symmetricFormPreservingContDiffDetOneIdentityChart_one
    (F : Matrix ι ι K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (n : ℕ) :
    symmetricFormPreservingContDiffDetOneIdentityChart F hF hdet hchar n 1 =
      (0, 0) := by
  simp [symmetricFormPreservingContDiffDetOneIdentityChart,
    symmetricFormPreservingContDiffIdentityChart]

/-- The finite-order determinant-component chart target contains zero. -/
theorem zero_mem_symmetricFormPreservingContDiffDetOneIdentityChart_target
    (F : Matrix ι ι K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (n : ℕ) :
    (0, 0) ∈ (symmetricFormPreservingContDiffDetOneIdentityChart
      F hF hdet hchar n).target := by
  have h := (symmetricFormPreservingContDiffDetOneIdentityChart
    F hF hdet hchar n).map_source
      (one_mem_symmetricFormPreservingContDiffDetOneIdentityChart_source
        F hF hdet hchar n)
  simpa using h

/-- The inverse determinant-component chart remains smooth to the selected
finite order on its target. -/
theorem contDiffOn_symmetricFormPreservingContDiffDetOneIdentityChart_symm
    (F : Matrix ι ι K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (n : ℕ) :
    ContDiffOn K n (symmetricFormPreservingContDiffDetOneIdentityChart
      F hF hdet hchar n).symm
      (symmetricFormPreservingContDiffDetOneIdentityChart
        F hF hdet hchar n).target := by
  apply (contDiffOn_symmetricFormPreservingContDiffIdentityChart_symm
    F hF hdet hchar n).mono
  intro y hy
  change y ∈ ((symmetricFormPreservingContDiffIdentityChart
    F hF hdet hchar n).toPartialEquiv.restr
      determinantOneIdentityNeighborhood).target at hy
  rw [PartialEquiv.restr_target] at hy
  exact hy.1

@[simp]
theorem symmetricFormPreservingContDiffDetOneIdentityChart_fst
    (F : Matrix ι ι K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (n : ℕ) (g : Matrix ι ι K) :
    (symmetricFormPreservingContDiffDetOneIdentityChart
      F hF hdet hchar n g).fst = symmetricFormPreservingConstraint F hF g := by
  simp [symmetricFormPreservingContDiffDetOneIdentityChart,
    symmetricFormPreservingContDiffIdentityChart]

/-- The zero-constraint fiber in the finite-order smooth determinant-component
chart. -/
def specialOrthogonalContDiffIdentityZeroFiber
    (F : Matrix ι ι K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (n : ℕ) : Set (Matrix ι ι K) :=
  {g | g ∈ (symmetricFormPreservingContDiffDetOneIdentityChart
      F hF hdet hchar n).source ∧
    (symmetricFormPreservingContDiffDetOneIdentityChart
      F hF hdet hchar n g).fst = 0}

/-- Kernel coordinates whose zero-constraint pair lies in the finite-order
smooth determinant-component chart target. -/
def specialOrthogonalContDiffIdentityKernelNeighborhood
    (F : Matrix ι ι K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (n : ℕ) :
    Set (symmetricSkewAdjointOperatorContinuousLinearMap F hF).ker :=
  {y | (0, y) ∈ (symmetricFormPreservingContDiffDetOneIdentityChart
    F hF hdet hchar n).target}

/-- The finite-order smooth kernel-coordinate neighborhood is open. -/
theorem isOpen_specialOrthogonalContDiffIdentityKernelNeighborhood
    (F : Matrix ι ι K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (n : ℕ) :
    IsOpen (specialOrthogonalContDiffIdentityKernelNeighborhood
      F hF hdet hchar n) := by
  exact (symmetricFormPreservingContDiffDetOneIdentityChart
    F hF hdet hchar n).open_target.preimage
      (continuous_const.prodMk continuous_id)

/-- Zero belongs to the finite-order smooth kernel-coordinate neighborhood. -/
theorem zero_mem_specialOrthogonalContDiffIdentityKernelNeighborhood
    (F : Matrix ι ι K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (n : ℕ) :
    (0 : (symmetricSkewAdjointOperatorContinuousLinearMap F hF).ker) ∈
      specialOrthogonalContDiffIdentityKernelNeighborhood
        F hF hdet hchar n :=
  zero_mem_symmetricFormPreservingContDiffDetOneIdentityChart_target
    F hF hdet hchar n

/-- Every matrix in the finite-order smooth zero fiber has determinant one. -/
theorem det_eq_one_of_mem_specialOrthogonalContDiffIdentityZeroFiber
    (F : Matrix ι ι K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (n : ℕ) (g : Matrix ι ι K)
    (hg : g ∈ specialOrthogonalContDiffIdentityZeroFiber
      F hF hdet hchar n) :
    g.det = 1 := by
  apply det_eq_one_of_mem_determinantOneIdentityNeighborhood F g hdet
  · exact (symmetricFormPreservingContDiffDetOneIdentityChart_source
      F hF hdet hchar n ▸ hg.1).2
  · have hz := hg.2
    rw [symmetricFormPreservingContDiffDetOneIdentityChart_fst] at hz
    exact congrArg Subtype.val hz

private def specialOrthogonalContDiffIdentityProductZeroSlice
    (F : Matrix ι ι K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (n : ℕ) :
    Set (symmetricMatricesSubmodule (R := K) (ι := ι) ×
      (symmetricSkewAdjointOperatorContinuousLinearMap F hF).ker) :=
  {p | p ∈ (symmetricFormPreservingContDiffDetOneIdentityChart
      F hF hdet hchar n).target ∧ p.1 = 0}

private theorem image_specialOrthogonalContDiffIdentityZeroFiber
    (F : Matrix ι ι K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (n : ℕ) :
    symmetricFormPreservingContDiffDetOneIdentityChart F hF hdet hchar n ''
        specialOrthogonalContDiffIdentityZeroFiber F hF hdet hchar n =
      specialOrthogonalContDiffIdentityProductZeroSlice
        F hF hdet hchar n := by
  let e := symmetricFormPreservingContDiffDetOneIdentityChart
    F hF hdet hchar n
  ext p
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨e.mapsTo hg.1, hg.2⟩
  · rintro hp
    refine ⟨e.symm p, ?_, e.right_inv hp.1⟩
    exact ⟨e.map_target hp.1, by rw [e.right_inv hp.1]; exact hp.2⟩

private noncomputable def specialOrthogonalContDiffIdentityProductZeroSliceHomeomorph
    (F : Matrix ι ι K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (n : ℕ) :
    specialOrthogonalContDiffIdentityProductZeroSlice F hF hdet hchar n ≃ₜ
      specialOrthogonalContDiffIdentityKernelNeighborhood
        F hF hdet hchar n where
  toFun p := ⟨p.1.2, by
    rw [specialOrthogonalContDiffIdentityKernelNeighborhood, ← p.2.2]
    exact p.2.1⟩
  invFun y := ⟨(0, y.1), y.2, rfl⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · exact p.2.2.symm
    · rfl
  right_inv y := rfl
  continuous_toFun := Continuous.subtype_mk
    (continuous_snd.comp continuous_subtype_val) (fun p => by
      rw [specialOrthogonalContDiffIdentityKernelNeighborhood, ← p.2.2]
      exact p.2.1)
  continuous_invFun := Continuous.subtype_mk
    (continuous_const.prodMk continuous_subtype_val) (fun y => ⟨y.2, rfl⟩)

/-- The finite-order smooth special-orthogonal zero fiber is homeomorphic to
its open derivative-kernel coordinate neighborhood. -/
noncomputable def specialOrthogonalContDiffIdentityZeroFiberHomeomorph
    (F : Matrix ι ι K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (n : ℕ) :
    specialOrthogonalContDiffIdentityZeroFiber F hF hdet hchar n ≃ₜ
      specialOrthogonalContDiffIdentityKernelNeighborhood
        F hF hdet hchar n :=
  ((symmetricFormPreservingContDiffDetOneIdentityChart F hF hdet hchar n)
    |>.homeomorphOfImageSubsetSource (fun _ hg ↦ hg.1)
      (image_specialOrthogonalContDiffIdentityZeroFiber
        F hF hdet hchar n)).trans
    (specialOrthogonalContDiffIdentityProductZeroSliceHomeomorph
      F hF hdet hchar n)

/-- The finite-order smooth skew-adjoint coordinate neighborhood at the
identity. -/
def specialOrthogonalContDiffIdentitySkewAdjointNeighborhood
    (F : Matrix ι ι K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (n : ℕ) :
    Set ((skewAdjointMatricesLieSubalgebra F).toSubmodule) :=
  symmetricSkewAdjointOperatorKerContinuousLinearEquiv F hF ''
    specialOrthogonalContDiffIdentityKernelNeighborhood
      F hF hdet hchar n

/-- The finite-order smooth skew-adjoint coordinate neighborhood is open. -/
theorem isOpen_specialOrthogonalContDiffIdentitySkewAdjointNeighborhood
    (F : Matrix ι ι K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (n : ℕ) :
    IsOpen (specialOrthogonalContDiffIdentitySkewAdjointNeighborhood
      F hF hdet hchar n) := by
  exact (symmetricSkewAdjointOperatorKerContinuousLinearEquiv F hF).toHomeomorph
    |>.isOpen_image.mpr
      (isOpen_specialOrthogonalContDiffIdentityKernelNeighborhood
        F hF hdet hchar n)

/-- Zero belongs to the finite-order smooth skew-adjoint neighborhood. -/
theorem zero_mem_specialOrthogonalContDiffIdentitySkewAdjointNeighborhood
    (F : Matrix ι ι K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (n : ℕ) :
    (0 : (skewAdjointMatricesLieSubalgebra F).toSubmodule) ∈
      specialOrthogonalContDiffIdentitySkewAdjointNeighborhood
        F hF hdet hchar n := by
  refine ⟨0,
    zero_mem_specialOrthogonalContDiffIdentityKernelNeighborhood
      F hF hdet hchar n, ?_⟩
  exact map_zero (symmetricSkewAdjointOperatorKerContinuousLinearEquiv F hF)

/-- The finite-order smooth special-orthogonal zero fiber in skew-adjoint
coordinates. -/
noncomputable def specialOrthogonalContDiffIdentityZeroFiberSkewAdjointHomeomorph
    (F : Matrix ι ι K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (n : ℕ) :
    specialOrthogonalContDiffIdentityZeroFiber F hF hdet hchar n ≃ₜ
      specialOrthogonalContDiffIdentitySkewAdjointNeighborhood
        F hF hdet hchar n :=
  (specialOrthogonalContDiffIdentityZeroFiberHomeomorph
    F hF hdet hchar n).trans
    ((symmetricSkewAdjointOperatorKerContinuousLinearEquiv F hF).toHomeomorph.image
      (specialOrthogonalContDiffIdentityKernelNeighborhood
        F hF hdet hchar n))

@[simp]
theorem specialOrthogonalContDiffIdentityZeroFiberSkewAdjointHomeomorph_apply
    (F : Matrix ι ι K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (n : ℕ)
    (g : specialOrthogonalContDiffIdentityZeroFiber F hF hdet hchar n) :
    (specialOrthogonalContDiffIdentityZeroFiberSkewAdjointHomeomorph
      F hF hdet hchar n g :
        (skewAdjointMatricesLieSubalgebra F).toSubmodule) =
      symmetricSkewAdjointOperatorKerContinuousLinearEquiv F hF
        (symmetricFormPreservingContDiffDetOneIdentityChart
          F hF hdet hchar n g).snd :=
  rfl

@[simp]
theorem coe_specialOrthogonalContDiffIdentityZeroFiberSkewAdjointHomeomorph_symm_apply
    (F : Matrix ι ι K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (n : ℕ)
    (y : specialOrthogonalContDiffIdentitySkewAdjointNeighborhood
      F hF hdet hchar n) :
    ((specialOrthogonalContDiffIdentityZeroFiberSkewAdjointHomeomorph
      F hF hdet hchar n).symm y : Matrix ι ι K) =
        (symmetricFormPreservingContDiffDetOneIdentityChart
          F hF hdet hchar n).symm
            (0, (symmetricSkewAdjointOperatorKerContinuousLinearEquiv
              F hF).symm y) :=
  rfl

/-- The ambient inverse-coordinate formula of the finite-order smooth
zero-fiber chart is `C^n` on the skew-adjoint neighborhood. -/
theorem contDiffOn_specialOrthogonalContDiffIdentityZeroFiberCoordinate_symm
    (F : Matrix ι ι K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (n : ℕ) :
    ContDiffOn K n (fun y ↦
      (symmetricFormPreservingContDiffDetOneIdentityChart
        F hF hdet hchar n).symm
          (0, (symmetricSkewAdjointOperatorKerContinuousLinearEquiv
            F hF).symm y))
      (specialOrthogonalContDiffIdentitySkewAdjointNeighborhood
        F hF hdet hchar n) := by
  apply (contDiffOn_symmetricFormPreservingContDiffDetOneIdentityChart_symm
    F hF hdet hchar n).comp
  · exact (contDiff_const.prodMk
      (symmetricSkewAdjointOperatorKerContinuousLinearEquiv
        F hF).symm.contDiff).contDiffOn
  · rintro y ⟨x, hx, rfl⟩
    simpa using hx

/-- The open identity neighborhood in the matrix-valued special-orthogonal
carrier cut out by the finite-order smooth zero-fiber chart source. -/
def specialOrthogonalContDiffIdentityCarrierNeighborhood
    (F : Matrix ι ι K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (n : ℕ) :
    Set (specialOrthogonalMatrixSet F) :=
  {g | (g : Matrix ι ι K) ∈
    (symmetricFormPreservingContDiffDetOneIdentityChart
      F hF hdet hchar n).source}

/-- The finite-order smooth special-orthogonal carrier neighborhood is open. -/
theorem isOpen_specialOrthogonalContDiffIdentityCarrierNeighborhood
    (F : Matrix ι ι K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (n : ℕ) :
    IsOpen (specialOrthogonalContDiffIdentityCarrierNeighborhood
      F hF hdet hchar n) := by
  exact (symmetricFormPreservingContDiffDetOneIdentityChart
    F hF hdet hchar n).open_source.preimage continuous_subtype_val

/-- The matrix identity belongs to the finite-order smooth carrier
neighborhood. -/
theorem specialOrthogonalMatrixIdentity_mem_contDiffIdentityCarrierNeighborhood
    (F : Matrix ι ι K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (n : ℕ) :
    specialOrthogonalMatrixIdentity F ∈
      specialOrthogonalContDiffIdentityCarrierNeighborhood
        F hF hdet hchar n :=
  one_mem_symmetricFormPreservingContDiffDetOneIdentityChart_source
    F hF hdet hchar n

/-- The finite-order smooth zero fiber and its corresponding open neighborhood
in the matrix-valued special-orthogonal carrier are homeomorphic. -/
noncomputable def specialOrthogonalContDiffIdentityZeroFiberCarrierHomeomorph
    (F : Matrix ι ι K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (n : ℕ) :
    specialOrthogonalContDiffIdentityZeroFiber F hF hdet hchar n ≃ₜ
      specialOrthogonalContDiffIdentityCarrierNeighborhood
        F hF hdet hchar n where
  toFun g := ⟨⟨g, by
    refine ⟨?_,
      det_eq_one_of_mem_specialOrthogonalContDiffIdentityZeroFiber
        F hF hdet hchar n g g.property⟩
    have hg := g.property.2
    rw [symmetricFormPreservingContDiffDetOneIdentityChart_fst] at hg
    exact congrArg Subtype.val hg⟩, g.property.1⟩
  invFun g := ⟨g, g.property, by
    rw [symmetricFormPreservingContDiffDetOneIdentityChart_fst]
    apply Subtype.ext
    exact g.1.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Continuous.subtype_mk
    (Continuous.subtype_mk continuous_subtype_val (fun g => by
      refine ⟨?_,
        det_eq_one_of_mem_specialOrthogonalContDiffIdentityZeroFiber
          F hF hdet hchar n g g.property⟩
      have hg := g.property.2
      rw [symmetricFormPreservingContDiffDetOneIdentityChart_fst] at hg
      exact congrArg Subtype.val hg)) (fun g => g.property.1)
  continuous_invFun := Continuous.subtype_mk
    (continuous_subtype_val.comp continuous_subtype_val) (fun g =>
      ⟨g.property, by
        rw [symmetricFormPreservingContDiffDetOneIdentityChart_fst]
        apply Subtype.ext
        exact g.1.2.1⟩)

@[simp]
theorem coe_specialOrthogonalContDiffIdentityZeroFiberCarrierHomeomorph_apply
    (F : Matrix ι ι K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (n : ℕ)
    (g : specialOrthogonalContDiffIdentityZeroFiber F hF hdet hchar n) :
    ((specialOrthogonalContDiffIdentityZeroFiberCarrierHomeomorph
      F hF hdet hchar n g : specialOrthogonalMatrixSet F) :
        Matrix ι ι K) = g :=
  rfl

@[simp]
theorem coe_specialOrthogonalContDiffIdentityZeroFiberCarrierHomeomorph_symm_apply
    (F : Matrix ι ι K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (n : ℕ)
    (g : specialOrthogonalContDiffIdentityCarrierNeighborhood
      F hF hdet hchar n) :
    ((specialOrthogonalContDiffIdentityZeroFiberCarrierHomeomorph
      F hF hdet hchar n).symm g : Matrix ι ι K) = g :=
  rfl

/-- The finite-order smooth matrix-valued special-orthogonal carrier
neighborhood in skew-adjoint coordinates. -/
noncomputable def specialOrthogonalContDiffIdentityCarrierSkewAdjointHomeomorph
    (F : Matrix ι ι K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (n : ℕ) :
    specialOrthogonalContDiffIdentityCarrierNeighborhood F hF hdet hchar n ≃ₜ
      specialOrthogonalContDiffIdentitySkewAdjointNeighborhood
        F hF hdet hchar n :=
  (specialOrthogonalContDiffIdentityZeroFiberCarrierHomeomorph
    F hF hdet hchar n).symm.trans
      (specialOrthogonalContDiffIdentityZeroFiberSkewAdjointHomeomorph
        F hF hdet hchar n)

@[simp]
theorem specialOrthogonalContDiffIdentityCarrierSkewAdjointHomeomorph_apply
    (F : Matrix ι ι K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (n : ℕ)
    (g : specialOrthogonalContDiffIdentityCarrierNeighborhood
      F hF hdet hchar n) :
    (specialOrthogonalContDiffIdentityCarrierSkewAdjointHomeomorph
      F hF hdet hchar n g :
        (skewAdjointMatricesLieSubalgebra F).toSubmodule) =
      symmetricSkewAdjointOperatorKerContinuousLinearEquiv F hF
        (symmetricFormPreservingContDiffDetOneIdentityChart
          F hF hdet hchar n (g : Matrix ι ι K)).snd :=
  rfl

@[simp]
theorem coe_specialOrthogonalContDiffIdentityCarrierSkewAdjointHomeomorph_symm_apply
    (F : Matrix ι ι K) (hF : F.IsSymm) (hdet : F.det ≠ 0)
    (hchar : ringChar K ≠ 2) (n : ℕ)
    (y : specialOrthogonalContDiffIdentitySkewAdjointNeighborhood
      F hF hdet hchar n) :
    (((specialOrthogonalContDiffIdentityCarrierSkewAdjointHomeomorph
      F hF hdet hchar n).symm y : specialOrthogonalMatrixSet F) :
        Matrix ι ι K) =
      (symmetricFormPreservingContDiffDetOneIdentityChart
        F hF hdet hchar n).symm
          (0, (symmetricSkewAdjointOperatorKerContinuousLinearEquiv
            F hF).symm y) :=
  rfl

end RCLikeRegularity

end Matrix
