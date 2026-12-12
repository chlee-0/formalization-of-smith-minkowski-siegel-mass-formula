import SMSFormula.FinitenessBoundedGramCore

/-!
# Rational coordinate and dual-submodule data for bounded Gram lattices

This file holds the coordinate APIs that the adelic files use with the bounded
Gram finiteness results:

* bases of full-rank coordinate submodules of `ℤ^n`;
* the Schulze--Pillot bilinear-form maps and orthogonal submodules;
* rational embeddings, denominator clearing, rational bilinear forms, dual
  submodules and scaled complement maps.

The declarations moved unchanged from `SMSFormula.FinitenessBoundedGram`.
`SMSFormula.FinitenessBoundedGram` imports this file, so its import path keeps
every Name.
-/

open Matrix

noncomputable section

set_option linter.unusedSimpArgs false

namespace PositiveDefiniteIntegralLattice

variable {n : ℕ}

/-- A full-rank coordinate submodule of `ℤ^n` admits a basis indexed by
`Fin n`.

This is the first algebraic input for turning a coordinate-overmodule
candidate in Schulze--Pillot's fixed-index sandwich into an actual based
quadratic lattice: once the candidate has full rank, Mathlib's Smith normal
form over the PID `ℤ` supplies a square basis. -/
lemma exists_basis_of_full_rank_integral_coordinate_submodule
    (B : Submodule ℤ (Fin n → ℤ))
    (hB : Module.finrank ℤ B = n) :
    Nonempty (Module.Basis (Fin n) ℤ B) := by
  have hB_rank : Module.finrank ℤ B = Module.finrank ℤ (Fin n → ℤ) := by
    simpa using hB
  obtain ⟨_bM, _a, bB, _hdiag⟩ :=
    Submodule.exists_smith_normal_form_of_rank_eq
      (N := B) (Pi.basisFun ℤ (Fin n)) hB_rank
  exact ⟨bB⟩

/-- A chosen square basis of a full-rank coordinate submodule. -/
noncomputable def fullRankCoordinateSubmoduleBasis
    (B : Submodule ℤ (Fin n → ℤ))
    (hB : Module.finrank ℤ B = n) :
    Module.Basis (Fin n) ℤ B :=
  Classical.choice (exists_basis_of_full_rank_integral_coordinate_submodule B hB)

/-- The matrix whose columns are the chosen basis vectors of a full-rank
coordinate submodule, expressed in the ambient standard coordinates. -/
noncomputable def fullRankCoordinateSubmoduleBasisMatrix
    (B : Submodule ℤ (Fin n → ℤ))
    (hB : Module.finrank ℤ B = n) :
    Matrix (Fin n) (Fin n) ℤ :=
  fun i j => ((fullRankCoordinateSubmoduleBasis B hB j : B) : Fin n → ℤ) i

/-- Multiplication by the chosen basis matrix is the same as expanding the
coordinate vector in the chosen basis of the full-rank coordinate submodule,
then forgetting from the submodule to the ambient coordinate lattice. -/
lemma fullRankCoordinateSubmoduleBasisMatrix_mulVec_eq
    (B : Submodule ℤ (Fin n → ℤ))
    (hB : Module.finrank ℤ B = n) (z : Fin n → ℤ) :
    (fullRankCoordinateSubmoduleBasisMatrix B hB).mulVec z =
      ((fullRankCoordinateSubmoduleBasis B hB).equivFun.symm z : B) := by
  ext i
  simp [fullRankCoordinateSubmoduleBasisMatrix, Matrix.mulVec,
    Module.Basis.equivFun_symm_apply, dotProduct, mul_comm]

/-- The chosen basis matrix of a full-rank coordinate submodule is injective
on integral coordinate vectors. -/
lemma fullRankCoordinateSubmoduleBasisMatrix_mulVec_ne_zero
    (B : Submodule ℤ (Fin n → ℤ))
    (hB : Module.finrank ℤ B = n) {z : Fin n → ℤ} (hz : z ≠ 0) :
    (fullRankCoordinateSubmoduleBasisMatrix B hB).mulVec z ≠ 0 := by
  intro hzero
  let b := fullRankCoordinateSubmoduleBasis B hB
  have hb_zero : b.equivFun.symm z = 0 := by
    apply Subtype.ext
    simpa [b, fullRankCoordinateSubmoduleBasisMatrix_mulVec_eq B hB z] using hzero
  apply hz
  have hz_zero := congrArg b.equivFun hb_zero
  rw [b.equivFun.apply_symm_apply, map_zero] at hz_zero
  exact hz_zero

/-- The chosen basis matrix of a full-rank coordinate submodule has nonzero
determinant. -/
lemma fullRankCoordinateSubmoduleBasisMatrix_det_ne_zero
    (B : Submodule ℤ (Fin n → ℤ))
    (hB : Module.finrank ℤ B = n) :
    (fullRankCoordinateSubmoduleBasisMatrix B hB).det ≠ 0 := by
  intro hdet
  obtain ⟨z, hz_ne, hz_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact fullRankCoordinateSubmoduleBasisMatrix_mulVec_ne_zero B hB hz_ne hz_zero

/-- The Schulze--Pillot bilinear form `y ↦ B(x,y)` as a linear map in its
second argument. -/
def bilinearFormLinear (L : PositiveDefiniteIntegralLattice n) (x : Fin n → ℤ) :
    (Fin n → ℤ) →ₗ[ℤ] ℤ :=
  (dotProductBilin ℤ ℤ x).comp (Matrix.toLin' L.pairingMatrix)

@[simp]
lemma bilinearFormLinear_apply (L : PositiveDefiniteIntegralLattice n)
    (x y : Fin n → ℤ) :
    L.bilinearFormLinear x y = L.bilinearFormValue x y := by
  simp [bilinearFormLinear, bilinearFormValue]

/-- The full `B`-orthogonal complement of a vector, as a submodule of the
ambient based lattice. -/
def bilinearOrthogonalSubmodule (L : PositiveDefiniteIntegralLattice n) (x : Fin n → ℤ) :
    Submodule ℤ (Fin n → ℤ) :=
  LinearMap.ker (L.bilinearFormLinear x)

@[simp]
lemma mem_bilinearOrthogonalSubmodule (L : PositiveDefiniteIntegralLattice n)
    (x y : Fin n → ℤ) :
    y ∈ L.bilinearOrthogonalSubmodule x ↔ L.bilinearFormValue x y = 0 := by
  simp [bilinearOrthogonalSubmodule]

/-- Schulze--Pillot's bilinear form is linear in the second argument. -/
lemma bilinearFormValue_smul_right (L : PositiveDefiniteIntegralLattice n)
    (x y : Fin n → ℤ) (r : ℤ) :
    L.bilinearFormValue x (r • y) = r * L.bilinearFormValue x y := by
  simp [bilinearFormValue, dotProduct, Matrix.mulVec, Finset.mul_sum,
    mul_assoc, mul_left_comm, mul_comm]

/-- The natural `ℤ`-linear embedding of the ambient based lattice into its
rational scalar extension. -/
def intVectorToRatLinear (n : ℕ) : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℚ) where
  toFun x := fun i => (x i : ℚ)
  map_add' x y := by
    ext i
    simp
  map_smul' r x := by
    ext i
    simp

@[simp]
lemma intVectorToRatLinear_apply (x : Fin n → ℤ) (i : Fin n) :
    intVectorToRatLinear n x i = (x i : ℚ) := rfl

/-- The rational linear map induced by an integer matrix.  This is used to
transport the rational upper sandwich after changing integral coordinates. -/
def intMatrixRatLinear {m n : ℕ} (P : Matrix (Fin n) (Fin m) ℤ) :
    (Fin m → ℚ) →ₗ[ℚ] (Fin n → ℚ) where
  toFun v := (P.map (Int.cast : ℤ → ℚ)).mulVec v
  map_add' v w := by
    ext i
    simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib, mul_add]
  map_smul' r v := by
    ext i
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, smul_eq_mul, mul_assoc,
      mul_left_comm, mul_comm]

@[simp]
lemma intMatrixRatLinear_apply {m n : ℕ}
    (P : Matrix (Fin n) (Fin m) ℤ) (v : Fin m → ℚ) (i : Fin n) :
    intMatrixRatLinear P v i =
      ((P.map (Int.cast : ℤ → ℚ)).mulVec v) i := rfl

@[simp]
lemma intMatrixRatLinear_intVectorToRatLinear {m n : ℕ}
    (P : Matrix (Fin n) (Fin m) ℤ) (x : Fin m → ℤ) :
    intMatrixRatLinear P (intVectorToRatLinear m x) =
      intVectorToRatLinear n (P.mulVec x) := by
  ext i
  simp [intMatrixRatLinear, Matrix.mulVec, dotProduct]

/-- The rational coordinate overmodule `d⁻¹ ℤ^n` inside `ℚ^n`, regarded as a
`ℤ`-submodule.

This is the elementary finite denominator object used to make the discriminant
group `M# / M` concrete: once a dual lattice is shown to lie in
`det(M)⁻¹ ℤ^n`, its image modulo `ℤ^n` is finite. -/
def invScalarIntegralLatticeSubmodule (d : ℤ) (n : ℕ) :
    Submodule ℤ (Fin n → ℚ) where
  carrier := { v : Fin n → ℚ |
    ∃ z : Fin n → ℤ, v = (d : ℚ)⁻¹ • intVectorToRatLinear n z }
  zero_mem' := by
    refine ⟨0, ?_⟩
    simp
  add_mem' := by
    rintro v w ⟨zv, rfl⟩ ⟨zw, rfl⟩
    refine ⟨zv + zw, ?_⟩
    ext i
    simp [intVectorToRatLinear]
    ring
  smul_mem' := by
    rintro r v ⟨z, rfl⟩
    refine ⟨r • z, ?_⟩
    ext i
    simp [intVectorToRatLinear, smul_eq_mul]
    ring

@[simp]
lemma mem_invScalarIntegralLatticeSubmodule (d : ℤ) (n : ℕ)
    (v : Fin n → ℚ) :
    v ∈ invScalarIntegralLatticeSubmodule d n ↔
      ∃ z : Fin n → ℤ, v = (d : ℚ)⁻¹ • intVectorToRatLinear n z := by
  rfl

/-- Clear a fixed rational denominator in a rational coordinate submodule.

For `Ω ≤ d⁻¹ℤ^n`, this integral submodule records the numerators of elements
of `Ω`.  It is the intended bridge from the finite rational overlattice list
to the existing full-rank integral-submodule basis machinery. -/
def denominatorClearedSubmodule (d : ℤ)
    (Ω : Submodule ℤ (Fin n → ℚ)) : Submodule ℤ (Fin n → ℤ) where
  carrier := { z : Fin n → ℤ |
    (d : ℚ)⁻¹ • intVectorToRatLinear n z ∈ Ω }
  zero_mem' := by
    simp
  add_mem' := by
    intro z w hz hw
    change (d : ℚ)⁻¹ • intVectorToRatLinear n (z + w) ∈ Ω
    rw [map_add]
    change (d : ℚ)⁻¹ •
        (intVectorToRatLinear n z + intVectorToRatLinear n w) ∈ Ω
    rw [smul_add]
    exact add_mem hz hw
  smul_mem' := by
    intro r z hz
    change (d : ℚ)⁻¹ • intVectorToRatLinear n (r • z) ∈ Ω
    rw [map_zsmul]
    change (d : ℚ)⁻¹ • (r • intVectorToRatLinear n z) ∈ Ω
    rw [← smul_comm]
    exact Submodule.smul_mem Ω r hz

@[simp]
lemma mem_denominatorClearedSubmodule (d : ℤ)
    (Ω : Submodule ℤ (Fin n → ℚ)) (z : Fin n → ℤ) :
    z ∈ denominatorClearedSubmodule (n := n) d Ω ↔
      (d : ℚ)⁻¹ • intVectorToRatLinear n z ∈ Ω := by
  rfl

lemma mem_iff_exists_denominatorClearedSubmodule
    (d : ℤ) {Ω : Submodule ℤ (Fin n → ℚ)}
    (hΩden : Ω ≤ invScalarIntegralLatticeSubmodule d n)
    (v : Fin n → ℚ) :
    v ∈ Ω ↔
      ∃ z : Fin n → ℤ,
        z ∈ denominatorClearedSubmodule (n := n) d Ω ∧
          v = (d : ℚ)⁻¹ • intVectorToRatLinear n z := by
  constructor
  · intro hv
    rcases hΩden hv with ⟨z, hz⟩
    refine ⟨z, ?_, hz⟩
    rw [mem_denominatorClearedSubmodule]
    rw [← hz]
    exact hv
  · rintro ⟨z, hz, rfl⟩
    exact hz

/-- The natural coordinate embedding `ℤ^n → ℚ^n` is injective. -/
lemma intVectorToRatLinear_injective (n : ℕ) :
    Function.Injective (intVectorToRatLinear n) := by
  rw [← LinearMap.ker_eq_bot]
  rw [LinearMap.ker_eq_bot']
  intro x hx
  ext i
  have hcoord : ((x i : ℤ) : ℚ) = 0 := by
    simpa [intVectorToRatLinear] using congr_fun hx i
  exact_mod_cast hcoord

/-- The Schulze--Pillot bilinear value after extending scalars from `ℤ` to
`ℚ`.  This is the ambient form used to describe dual overlattices. -/
def bilinearFormValueRat (L : PositiveDefiniteIntegralLattice n) (x y : Fin n → ℚ) : ℚ :=
  dotProduct x ((L.pairingMatrix.map (Int.cast : ℤ → ℚ)).mulVec y)

/-- The scalar-extended Schulze--Pillot bilinear form is symmetric. -/
lemma bilinearFormValueRat_comm (L : PositiveDefiniteIntegralLattice n) (x y : Fin n → ℚ) :
    L.bilinearFormValueRat x y = L.bilinearFormValueRat y x := by
  calc
    L.bilinearFormValueRat x y =
        ∑ i, ∑ j, x i * (L.pairingMatrix i j : ℚ) * y j := by
          simp [bilinearFormValueRat, dotProduct, Matrix.mulVec,
            Finset.mul_sum, mul_assoc]
    _ = ∑ j, ∑ i, x i * (L.pairingMatrix i j : ℚ) * y j := by
          rw [Finset.sum_comm]
    _ = ∑ j, ∑ i, y j * (L.pairingMatrix j i : ℚ) * x i := by
          refine Finset.sum_congr rfl ?_
          intro j _hj
          refine Finset.sum_congr rfl ?_
          intro i _hi
          rw [← L.form_symm.apply i j]
          ring
    _ = L.bilinearFormValueRat y x := by
          simp [bilinearFormValueRat, dotProduct, Matrix.mulVec,
            Finset.mul_sum, mul_assoc]

@[simp]
lemma bilinearFormValueRat_zero_left (L : PositiveDefiniteIntegralLattice n) (y : Fin n → ℚ) :
    L.bilinearFormValueRat 0 y = 0 := by
  simp [bilinearFormValueRat, dotProduct]

lemma bilinearFormValueRat_add_left (L : PositiveDefiniteIntegralLattice n)
    (x₁ x₂ y : Fin n → ℚ) :
    L.bilinearFormValueRat (x₁ + x₂) y =
      L.bilinearFormValueRat x₁ y + L.bilinearFormValueRat x₂ y := by
  simp [bilinearFormValueRat, dotProduct, Finset.sum_add_distrib,
    add_mul]

lemma bilinearFormValueRat_zsmul_left (L : PositiveDefiniteIntegralLattice n)
    (r : ℤ) (x y : Fin n → ℚ) :
    L.bilinearFormValueRat (r • x) y = r * L.bilinearFormValueRat x y := by
  simp [bilinearFormValueRat, dotProduct, Finset.mul_sum, mul_assoc,
    mul_left_comm, mul_comm]

lemma bilinearFormValueRat_add_right (L : PositiveDefiniteIntegralLattice n)
    (x y₁ y₂ : Fin n → ℚ) :
    L.bilinearFormValueRat x (y₁ + y₂) =
      L.bilinearFormValueRat x y₁ + L.bilinearFormValueRat x y₂ := by
  simp [bilinearFormValueRat, dotProduct, Matrix.mulVec,
    Finset.sum_add_distrib, mul_add, Finset.mul_sum]

lemma bilinearFormValueRat_zsmul_right (L : PositiveDefiniteIntegralLattice n)
    (r : ℤ) (x y : Fin n → ℚ) :
    L.bilinearFormValueRat x (r • y) = r * L.bilinearFormValueRat x y := by
  simp [bilinearFormValueRat, dotProduct, Matrix.mulVec, Finset.mul_sum,
    mul_assoc, mul_left_comm, mul_comm]

@[simp]
lemma bilinearFormValueRat_intVectorToRatLinear (L : PositiveDefiniteIntegralLattice n)
    (x y : Fin n → ℤ) :
    L.bilinearFormValueRat (intVectorToRatLinear n x)
      (intVectorToRatLinear n y) = (L.bilinearFormValue x y : ℚ) := by
  simp [bilinearFormValueRat, bilinearFormValue, dotProduct, Matrix.mulVec]

/-- A rational coordinate submodule is integral for an integral lattice form
if all pairings of rational vectors in the submodule are integer-valued. -/
def rationalSubmoduleIntegralOnLattice
    (L : PositiveDefiniteIntegralLattice n) (Ω : Submodule ℤ (Fin n → ℚ)) : Prop :=
  ∀ v : Fin n → ℚ, v ∈ Ω →
    ∀ w : Fin n → ℚ, w ∈ Ω →
      ∃ z : ℤ, L.bilinearFormValueRat v w = z

/-- Turn a rational matrix with entrywise integrality witnesses into an
integer matrix. -/
noncomputable def integerMatrixOfRatMatrix
    {m n : Type*} (G : Matrix m n ℚ)
    (hG : ∀ i j, ∃ z : ℤ, G i j = z) : Matrix m n ℤ :=
  fun i j => Classical.choose (hG i j)

@[simp]
lemma integerMatrixOfRatMatrix_cast
    {m n : Type*} (G : Matrix m n ℚ)
    (hG : ∀ i j, ∃ z : ℤ, G i j = z) :
    (integerMatrixOfRatMatrix G hG).map (Int.cast : ℤ → ℚ) = G := by
  ext i j
  exact (Classical.choose_spec (hG i j)).symm

/-- The rational `B`-orthogonal hyperplane to `x` inside `ℚ^n`.

This is the scalar-extended orthogonal complement.  It is larger than the
embedded integral orthogonal complement, so it is useful for decomposition
bookkeeping but is not by itself the finite upper sandwich. -/
def rationalBilinearOrthogonalSubmodule (L : PositiveDefiniteIntegralLattice n) (x : Fin n → ℤ) :
    Submodule ℤ (Fin n → ℚ) where
  carrier := { v : Fin n → ℚ |
    L.bilinearFormValueRat (intVectorToRatLinear n x) v = 0 }
  zero_mem' := by
    simp [bilinearFormValueRat, dotProduct]
  add_mem' := by
    intro v w hv hw
    change L.bilinearFormValueRat (intVectorToRatLinear n x) v = 0 at hv
    change L.bilinearFormValueRat (intVectorToRatLinear n x) w = 0 at hw
    change L.bilinearFormValueRat (intVectorToRatLinear n x) (v + w) = 0
    rw [bilinearFormValueRat_add_right, hv, hw]
    norm_num
  smul_mem' := by
    intro r v hv
    change L.bilinearFormValueRat (intVectorToRatLinear n x) v = 0 at hv
    change L.bilinearFormValueRat (intVectorToRatLinear n x) (r • v) = 0
    rw [bilinearFormValueRat_zsmul_right, hv]
    norm_num

@[simp]
lemma mem_rationalBilinearOrthogonalSubmodule (L : PositiveDefiniteIntegralLattice n)
    (x : Fin n → ℤ) (v : Fin n → ℚ) :
    v ∈ L.rationalBilinearOrthogonalSubmodule x ↔
      L.bilinearFormValueRat (intVectorToRatLinear n x) v = 0 :=
  Iff.rfl

/-- The dual overmodule of an integral submodule after embedding the ambient
coordinate lattice in `ℚ^n`.

This is the concrete rational-lattice side of the Schulze--Pillot upper
sandwich.  For a lower lattice `A`, it consists of rational vectors pairing
integrally with every vector of `A` under `B(x,y)=xᵀFy`. -/
def dualSubmodule (L : PositiveDefiniteIntegralLattice n) (A : Submodule ℤ (Fin n → ℤ)) :
    Submodule ℤ (Fin n → ℚ) where
  carrier := { v : Fin n → ℚ |
    ∀ y : Fin n → ℤ, y ∈ A →
      ∃ z : ℤ, L.bilinearFormValueRat v (intVectorToRatLinear n y) = z }
  zero_mem' := by
    intro y _hy
    exact ⟨0, by simp⟩
  add_mem' := by
    intro v w hv hw y hy
    obtain ⟨zv, hzv⟩ := hv y hy
    obtain ⟨zw, hzw⟩ := hw y hy
    refine ⟨zv + zw, ?_⟩
    rw [bilinearFormValueRat_add_left, hzv, hzw]
    norm_num
  smul_mem' := by
    intro r v hv y hy
    obtain ⟨z, hz⟩ := hv y hy
    refine ⟨r * z, ?_⟩
    rw [bilinearFormValueRat_zsmul_left, hz]
    norm_num

@[simp]
lemma mem_dualSubmodule (L : PositiveDefiniteIntegralLattice n)
    (A : Submodule ℤ (Fin n → ℤ)) (v : Fin n → ℚ) :
    v ∈ L.dualSubmodule A ↔
      ∀ y : Fin n → ℤ, y ∈ A →
        ∃ z : ℤ, L.bilinearFormValueRat v (intVectorToRatLinear n y) = z :=
  Iff.rfl

/-- The rational embedding of a complement matrix after clearing a fixed
denominator.

For a complement matrix `C`, this is the map
`z ↦ m⁻¹ C z` from the abstract complement coordinates into `ℚ^n`.  It is the
linear map underlying the finite orthogonal-side overmodule used in the
fixed-index Schulze--Pillot sandwich. -/
def scaledComplementMap
    (C : Matrix (Fin n) (Fin (n - 1)) ℤ) (m : ℤ) :
    (Fin (n - 1) → ℤ) →ₗ[ℤ] (Fin n → ℚ) where
  toFun z := (m : ℚ)⁻¹ • intVectorToRatLinear n (C.mulVec z)
  map_add' z w := by
    ext i
    simp [Matrix.mulVec, Finset.sum_add_distrib, mul_add]
  map_smul' r z := by
    ext i
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, smul_eq_mul, mul_assoc,
      mul_left_comm, mul_comm]

@[simp]
lemma intMatrixRatLinear_inv_smul_intVectorToRatLinear
    (P : Matrix (Fin n) (Fin n) ℤ) (μ : ℤ) (x : Fin n → ℤ) :
    intMatrixRatLinear P
        ((μ : ℚ)⁻¹ • intVectorToRatLinear n x) =
      (μ : ℚ)⁻¹ • intVectorToRatLinear n (P.mulVec x) := by
  rw [map_smul, intMatrixRatLinear_intVectorToRatLinear]

@[simp]
lemma intMatrixRatLinear_scaledComplementMap
    (P : Matrix (Fin n) (Fin n) ℤ)
    (C : Matrix (Fin n) (Fin (n - 1)) ℤ) (m : ℤ)
    (z : Fin (n - 1) → ℤ) :
    intMatrixRatLinear P (scaledComplementMap C m z) =
      scaledComplementMap (P * C) m z := by
  ext i
  simp [intMatrixRatLinear, scaledComplementMap, Matrix.mulVec, dotProduct,
    Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, smul_eq_mul, mul_assoc,
    mul_left_comm, mul_comm]
  rw [Finset.sum_comm]

/-- A nonzero scalar multiple of the full coordinate lattice has full rank. -/
lemma smul_top_integral_coordinate_submodule_finrank (e : ℤ) (he : e ≠ 0) :
    Module.finrank ℤ
      (LinearMap.range
        ((e : ℤ) •
          (LinearMap.id : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ)))) = n := by
  rw [LinearMap.finrank_range_of_inj]
  · simp [Module.finrank_fintype_fun_eq_card]
  · intro v w hvw
    ext i
    have hi : e * v i = e * w i := by
      simpa [Pi.smul_apply, smul_eq_mul] using congrFun hvw i
    exact mul_left_cancel₀ he hi

lemma transpose_mul_rat_form_mul_apply_dot {κ : Type*} [Fintype κ]
    (P : Matrix (Fin n) κ ℚ) (F : Matrix (Fin n) (Fin n) ℚ) (i j : κ) :
    (Pᵀ * F * P) i j = dotProduct (P.col i) (F.mulVec (P.col j)) := by
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  ring_nf

end PositiveDefiniteIntegralLattice

end
