import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Real.StarOrdered
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Rank-one Schur complements and reindexing for real matrices

The completed-square identity, positivity, and determinant formula apply to
the real block split used in Hermite's estimate and Gaussian theta recursion.
-/

open Matrix

noncomputable section

set_option linter.unusedSimpArgs false

/-- The rank-one Schur complement of a `Unit ⊕ m` block decomposition,
written entrywise in Siegel's notation.

This identifies Mathlib's `D - C * A⁻¹ * B` convention with the lower block
`S₁ - q s₁⁻¹ qᵀ` used in the inductive proof of Hermite's estimate. -/
lemma _root_.Matrix.schurComplement_sum_inr_apply {m : Type*}
    (S : Matrix (Unit ⊕ m) (Unit ⊕ m) ℝ) (i j : m) :
    let A : Matrix Unit Unit ℝ := S.submatrix Sum.inl Sum.inl
    let B : Matrix Unit m ℝ := S.submatrix Sum.inl Sum.inr
    let C : Matrix m Unit ℝ := S.submatrix Sum.inr Sum.inl
    let D : Matrix m m ℝ := S.submatrix Sum.inr Sum.inr
    (D - C * A⁻¹ * B) i j =
      S (Sum.inr i) (Sum.inr j) -
        S (Sum.inr i) (Sum.inl ()) * (S (Sum.inl ()) (Sum.inl ()))⁻¹ *
          S (Sum.inl ()) (Sum.inr j) := by
  dsimp only
  simp [Matrix.mul_apply, Finset.univ_unique]

/-- Completed-square expansion for the `Unit ⊕ m` block decomposition used in
Siegel's inductive proof of Hermite's estimate.

With `W = S₁ - q s₁⁻¹ qᵀ`, this is the coordinate identity
`S[x] = s₁ (x₁ + s₁⁻¹ qᵀ y)^2 + W[y]`. -/
lemma _root_.Matrix.dotProduct_mulVec_sum_schurComplement_inr {m : Type*}
    [Fintype m] (S : Matrix (Unit ⊕ m) (Unit ⊕ m) ℝ)
    (hS_symm : S.IsSymm) (hs : S (Sum.inl ()) (Sum.inl ()) ≠ 0)
    (x₁ : ℝ) (y : m → ℝ) :
    let A : Matrix Unit Unit ℝ := S.submatrix Sum.inl Sum.inl
    let B : Matrix Unit m ℝ := S.submatrix Sum.inl Sum.inr
    let C : Matrix m Unit ℝ := S.submatrix Sum.inr Sum.inl
    let D : Matrix m m ℝ := S.submatrix Sum.inr Sum.inr
    let W : Matrix m m ℝ := D - C * A⁻¹ * B
    let x : Unit ⊕ m → ℝ := Sum.elim (fun _ : Unit => x₁) y
    x ⬝ᵥ S.mulVec x =
      S (Sum.inl ()) (Sum.inl ()) *
          (x₁ + (S (Sum.inl ()) (Sum.inl ()))⁻¹ *
            (∑ j, S (Sum.inl ()) (Sum.inr j) * y j)) ^ 2 +
        y ⬝ᵥ W.mulVec y := by
  dsimp only
  have hsymm : ∀ i : m, S (Sum.inr i) (Sum.inl ()) = S (Sum.inl ()) (Sum.inr i) := by
    intro i
    simpa using (hS_symm.apply (Sum.inr i) (Sum.inl ())).symm
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.mul_apply,
    Finset.univ_unique, hsymm, hs, Finset.mul_sum, Finset.sum_mul, mul_add, add_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    sub_eq_add_neg, pow_two]
  field_simp [hs]
  simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    mul_assoc, mul_left_comm, mul_comm]
  have htail :
      ((∑ i, ∑ j,
          y i * y j * S (Sum.inl ()) (Sum.inr i) *
            S (Sum.inl ()) (Sum.inr j) *
              (S (Sum.inl ()) (Sum.inl ()))⁻¹) -
        (∑ i, ∑ j,
          (S (Sum.inl ()) (Sum.inl ()))⁻¹ * y i * y j *
            S (Sum.inl ()) (Sum.inr i) *
              S (Sum.inl ()) (Sum.inr j))) = 0 := by
    rw [sub_eq_zero]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  nlinarith [htail]

/-- The Schur-complement lower block in Siegel's Hermite induction is positive
definite.

If `S` is positive definite in the `Unit ⊕ m` block decomposition, then the
rank-one Schur complement `W = D - C * A⁻¹ * B` is positive definite.  This is
the formal version of the source step `W > 0`, needed before applying the
lower-rank Hermite hypothesis to the lower block. -/
theorem _root_.Matrix.PosDef.schurComplement_sum_inr {m : Type*} [Fintype m]
    (S : Matrix (Unit ⊕ m) (Unit ⊕ m) ℝ) (hS : S.PosDef) :
    let A : Matrix Unit Unit ℝ := S.submatrix Sum.inl Sum.inl
    let B : Matrix Unit m ℝ := S.submatrix Sum.inl Sum.inr
    let C : Matrix m Unit ℝ := S.submatrix Sum.inr Sum.inl
    let D : Matrix m m ℝ := S.submatrix Sum.inr Sum.inr
    (D - C * A⁻¹ * B).PosDef := by
  dsimp only
  let A : Matrix Unit Unit ℝ := S.submatrix Sum.inl Sum.inl
  let B : Matrix Unit m ℝ := S.submatrix Sum.inl Sum.inr
  let C : Matrix m Unit ℝ := S.submatrix Sum.inr Sum.inl
  let D : Matrix m m ℝ := S.submatrix Sum.inr Sum.inr
  let W : Matrix m m ℝ := D - C * A⁻¹ * B
  have hS_symm : S.IsSymm := by
    refine Matrix.IsSymm.ext ?_
    intro i j
    simpa using hS.isHermitian.apply i j
  have hs_pos : 0 < S (Sum.inl ()) (Sum.inl ()) := by
    let e : Unit ⊕ m → ℝ := Sum.elim (fun _ : Unit => 1) (fun _ : m => 0)
    have he : e ≠ 0 := by
      intro he
      have h : e (Sum.inl ()) = 0 := congr_fun he (Sum.inl ())
      norm_num [e] at h
    have hpos := hS.dotProduct_mulVec_pos (x := e) he
    simpa [e, dotProduct, Matrix.mulVec, Fintype.sum_sum_type] using hpos
  have hs_ne : S (Sum.inl ()) (Sum.inl ()) ≠ 0 := ne_of_gt hs_pos
  have hW_herm : W.IsHermitian := by
    refine Matrix.IsHermitian.ext ?_
    intro i j
    have hD : S (Sum.inr j) (Sum.inr i) = S (Sum.inr i) (Sum.inr j) :=
      hS_symm.apply (Sum.inr i) (Sum.inr j)
    have hCi : S (Sum.inr i) (Sum.inl ()) = S (Sum.inl ()) (Sum.inr i) :=
      hS_symm.apply (Sum.inl ()) (Sum.inr i)
    have hCj : S (Sum.inr j) (Sum.inl ()) = S (Sum.inl ()) (Sum.inr j) :=
      hS_symm.apply (Sum.inl ()) (Sum.inr j)
    simp [W, A, B, C, D, Matrix.mul_apply, Finset.univ_unique, hD, hCi, hCj,
      mul_comm, mul_left_comm, mul_assoc]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hW_herm ?_
  intro y hy
  let q : ℝ :=
    (S (Sum.inl ()) (Sum.inl ()))⁻¹ *
      (∑ j, S (Sum.inl ()) (Sum.inr j) * y j)
  let x : Unit ⊕ m → ℝ := Sum.elim (fun _ : Unit => -q) y
  have hx_ne : x ≠ 0 := by
    intro hx
    apply hy
    ext i
    exact congr_fun hx (Sum.inr i)
  have hpos : 0 < x ⬝ᵥ S.mulVec x := by
    simpa [x] using hS.dotProduct_mulVec_pos (x := x) hx_ne
  have hidentity :=
    Matrix.dotProduct_mulVec_sum_schurComplement_inr S hS_symm hs_ne (-q) y
  have hx_eq : x ⬝ᵥ S.mulVec x = y ⬝ᵥ W.mulVec y := by
    calc
      x ⬝ᵥ S.mulVec x =
          S (Sum.inl ()) (Sum.inl ()) *
            (-q + (S (Sum.inl ()) (Sum.inl ()))⁻¹ *
              (∑ j, S (Sum.inl ()) (Sum.inr j) * y j)) ^ 2 +
            y ⬝ᵥ W.mulVec y := by
        simpa [A, B, C, D, W, x, q] using hidentity
      _ = y ⬝ᵥ W.mulVec y := by
        simp [q]
  rw [hx_eq] at hpos
  simpa [W, A, B, C, D] using hpos

/-- Schur-complement determinant formula for the `Unit ⊕ m` block split used
in Siegel's induction proof of Hermite's estimate.

If the distinguished diagonal entry `s₁` is nonzero, then
`det S = s₁ * det W`, where `W` is Mathlib's Schur complement of the
distinguished rank-one block. -/
lemma _root_.Matrix.det_sum_schurComplement_inr {m : Type*} [Fintype m] [DecidableEq m]
    (S : Matrix (Unit ⊕ m) (Unit ⊕ m) ℝ)
    (hs : S (Sum.inl ()) (Sum.inl ()) ≠ 0) :
    let A : Matrix Unit Unit ℝ := S.submatrix Sum.inl Sum.inl
    let B : Matrix Unit m ℝ := S.submatrix Sum.inl Sum.inr
    let C : Matrix m Unit ℝ := S.submatrix Sum.inr Sum.inl
    let D : Matrix m m ℝ := S.submatrix Sum.inr Sum.inr
    S.det = S (Sum.inl ()) (Sum.inl ()) * (D - C * A⁻¹ * B).det := by
  dsimp only
  let A : Matrix Unit Unit ℝ := S.submatrix Sum.inl Sum.inl
  let B : Matrix Unit m ℝ := S.submatrix Sum.inl Sum.inr
  let C : Matrix m Unit ℝ := S.submatrix Sum.inr Sum.inl
  let D : Matrix m m ℝ := S.submatrix Sum.inr Sum.inr
  have hdetA : IsUnit A.det := by
    simpa [A, Matrix.det_fin_one] using (isUnit_iff_ne_zero.mpr hs)
  letI : Invertible A := Matrix.invertibleOfIsUnitDet A hdetA
  have hS_blocks : S = Matrix.fromBlocks A B C D := by
    ext i j
    cases i <;> cases j <;> rfl
  calc
    S.det = (Matrix.fromBlocks A B C D).det := by rw [hS_blocks]
    _ = A.det * (D - C * ⅟A * B).det := by
      exact Matrix.det_fromBlocks₁₁ A B C D
    _ = A.det * (D - C * A⁻¹ * B).det := by
      rw [Matrix.invOf_eq_nonsing_inv]
    _ = S (Sum.inl ()) (Sum.inl ()) * (D - C * A⁻¹ * B).det := by
      simp [A]

/-- Quadratic values are unchanged by reindexing both rows and columns by an
equivalence. -/
lemma _root_.Matrix.dotProduct_mulVec_submatrix_equiv
    {α β : Type*} [Fintype α] [Fintype β]
    (S : Matrix α α ℝ) (e : β ≃ α) (x : β → ℝ) :
    x ⬝ᵥ (S.submatrix e e).mulVec x =
      (fun a : α => x (e.symm a)) ⬝ᵥ
        S.mulVec (fun a : α => x (e.symm a)) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.submatrix]
  conv_rhs =>
    rw [← Equiv.sum_comp e
      (fun a : α => x (e.symm a) * ∑ b : α, S a b * x (e.symm b))]
  simp only [Equiv.symm_apply_apply]
  congr
  ext i
  rw [← Equiv.sum_comp e (fun b : α => S (e i) b * x (e.symm b))]
  simp

/-- Positive definiteness is preserved when a square real matrix is reindexed by
an equivalence. -/
lemma _root_.Matrix.PosDef.submatrix_equiv
    {α β : Type*} [Fintype α] [Fintype β]
    (S : Matrix α α ℝ) (e : β ≃ α) (hS : S.PosDef) :
    (S.submatrix e e).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (hS.isHermitian.submatrix e) ?_
  intro x hx
  let y : α → ℝ := fun a => x (e.symm a)
  have hy_ne : y ≠ 0 := by
    intro hy
    apply hx
    ext b
    have hb := congr_fun hy (e b)
    simpa [y] using hb
  have hpos := hS.dotProduct_mulVec_pos (x := y) hy_ne
  change 0 < x ⬝ᵥ (S.submatrix e e).mulVec x
  rw [Matrix.dotProduct_mulVec_submatrix_equiv S e x]
  change 0 < y ⬝ᵥ S.mulVec y
  simpa [y] using hpos

end
